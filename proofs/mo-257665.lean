import OMAStatements.S_mo_257665
import Mathlib

-- Assembled from reduction mo-257665.R2.lean and the proofs of its steps.

section PartR

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_257665_R2

open OMA.S_mo_257665 (Sphere WhiteheadProductsVanish HasSplitPostnikovTower mapLoop)
open scoped Topology Quaternion unitInterval

/-- All Whitehead products on the unit three-sphere vanish. -/
def H1 : Prop := WhiteheadProductsVanish (Sphere 3)

/-- The based cube presentation: the map is onto, with exactly the boundary
identified to one point. Compactness and Hausdorffness give the quotient topology. -/
def H2 : Prop :=
  ∃ (x : Sphere 3) (r : C(I^(Fin 3), Sphere 3)), Function.Surjective r ∧
    (∀ u, r u = x ↔ u ∈ Cube.boundary (Fin 3)) ∧
    (∀ u v, r u = r v → u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)))

/-- The fourth homotopy group is nontrivial, in particular at the collapsed point. -/
def H3 : Prop := ∀ x : Sphere 3, ¬ Subsingleton (HomotopyGroup.Pi 4 (Sphere 3) x)

theorem whitehead_on_three_sphere : H1 := by
  intro p q a b f g hab
  let e := Quaternion.linearIsometryEquivTuple
  let F := fun u => e.symm (f u).val
  let G := fun v => e.symm (g v).val
  let c := F a
  have hF (u) : ‖F u‖ = 1 := by
    exact (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp (f u).property)
  have hG (v) : ‖G v‖ = 1 := by
    exact (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp (g v).property)
  have hc : ‖c‖ = 1 := hF a
  have hc0 : c ≠ 0 := by
    intro h
    simp [h] at hc
  have hcb : G b = c := congrArg (fun z : Sphere 3 => e.symm z.val) hab.symm
  have cF : Continuous F := e.symm.continuous.comp (continuous_subtype_val.comp f.continuous)
  have cG : Continuous G := e.symm.continuous.comp (continuous_subtype_val.comp g.continuous)
  let h : C(Sphere (p + 1) × Sphere (q + 1), Sphere 3) :=
    ⟨fun z => ⟨e (F z.1 * c⁻¹ * G z.2), mem_sphere_zero_iff_norm.mpr (by
      rw [e.norm_map, norm_mul, norm_mul, norm_inv, hF, hG, hc, inv_one, mul_one, mul_one])⟩,
      (e.continuous.comp (((cF.comp continuous_fst).mul continuous_const).mul
        (cG.comp continuous_snd))).subtype_mk _⟩
  refine ⟨h, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    change e (F u * c⁻¹ * G b) = (f u).val
    rw [hcb, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    exact e.apply_symm_apply _
  · intro v
    apply Subtype.ext
    change e (c * c⁻¹ * G v) = (g v).val
    rw [mul_inv_cancel₀ hc0, one_mul]
    exact e.apply_symm_apply _

/-- Nullhomotopies of maps out of the cube descend if they fix the boundary. -/
private theorem null_from_cube {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {x : X} (r : C(I^(Fin 3), X))
    (hr : Function.Surjective r) (hx : ∀ u, r u = x ↔ u ∈ Cube.boundary (Fin 3))
    (hfib : ∀ u v, r u = r v → u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)))
    (g : C(X, Y)) (hs : Subsingleton (HomotopyGroup.Pi 3 Y (g x))) :
    g.HomotopicRel (ContinuousMap.const X (g x)) {x} := by
  let p : GenLoop (Fin 3) Y (g x) := ⟨g.comp r, fun u hu => congrArg g ((hx u).2 hu)⟩
  have he : (Quotient.mk _ p : HomotopyGroup.Pi 3 Y (g x)) = Quotient.mk _ GenLoop.const :=
    hs.elim _ _
  obtain ⟨H⟩ : GenLoop.Homotopic p GenLoop.const := Quotient.exact he
  let R : C(I × I^(Fin 3), I × X) := (ContinuousMap.id I).prodMap r
  have hRsurj : Function.Surjective R := fun ⟨t, y⟩ => by
    obtain ⟨u, hu⟩ := hr y
    exact ⟨(t,u), by change (t, r u) = (t, y); rw [hu]⟩
  have hR : Topology.IsQuotientMap R :=
    Topology.IsQuotientMap.of_surjective_continuous hRsurj R.continuous
  let A : C(I × I^(Fin 3), Y) := ⟨H, H.continuous⟩
  have hA : Function.FactorsThrough A R := by
    intro a b hab
    rcases a with ⟨s,u⟩
    rcases b with ⟨t,v⟩
    change (s, r u) = (t, r v) at hab
    have ht : s = t := congrArg Prod.fst hab
    subst t
    rcases hfib u v (congrArg Prod.snd hab) with huv | ⟨hu, hv⟩
    · subst v
      rfl
    · exact (H.eq_snd s hu).trans (H.eq_snd s hv).symm
  let B := hR.lift A hA
  have hB (t : I) (u : I^(Fin 3)) : B (t, r u) = H (t, u) :=
    DFunLike.congr_fun (hR.lift_comp A hA) (t, u)
  refine ⟨{ toHomotopy := { toContinuousMap := B, map_zero_left := ?_, map_one_left := ?_ },
             prop' := ?_ }⟩
  · intro y
    obtain ⟨u, rfl⟩ := hr y
    exact (hB 0 u).trans (H.apply_zero u)
  · intro y
    obtain ⟨u, rfl⟩ := hr y
    exact (hB 1 u).trans (H.apply_one u)
  · intro t y hy
    have hy' : y = x := hy
    obtain ⟨u, rfl⟩ := hr y
    exact (hB t u).trans (H.eq_fst t ((hx u).1 hy'))

/-- Coordinatewise nullhomotopies combine in the product topology. -/
private theorem product_null {K : ℕ → TopCat.{0}} {y : ∀ i, K i}
    (p : GenLoop (Fin 4) (∀ i, K i) y)
    (hp : ∀ i, GenLoop.Homotopic
      (mapLoop (ContinuousMap.eval i) p) GenLoop.const) :
    GenLoop.Homotopic p GenLoop.const := by
  classical
  let H := fun i => Classical.choice (hp i)
  refine ⟨{ toHomotopy := {
    toContinuousMap := ⟨fun z i => H i z, continuous_pi fun i => (H i).continuous⟩
    map_zero_left := ?_
    map_one_left := ?_ }, prop' := ?_ }⟩
  · intro u
    funext i
    exact (H i).apply_zero u
  · intro u
    funext i
    exact (H i).apply_one u
  · intro t u hu
    funext i
    exact (H i).eq_fst t hu

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_257665.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  rintro ⟨K, hK, f, hf⟩
  obtain ⟨x, r, hr, hx, hfib⟩ := h2
  obtain ⟨e, he⟩ := hf x 4
  have hkill (p : GenLoop (Fin 4) (Sphere 3) x) :
      e (Quotient.mk _ p) = Quotient.mk _ GenLoop.const := by
    rw [he]
    apply Quotient.sound
    apply product_null
    intro i
    let g : C(Sphere 3, K i) := (ContinuousMap.eval i).comp f
    let gp : GenLoop (Fin 4) (K i) (g x) := mapLoop g p
    change GenLoop.Homotopic gp GenLoop.const
    by_cases hi : 3 = i + 1
    · have hq : (Quotient.mk _ gp : HomotopyGroup.Pi 4 (K i) (g x)) =
          Quotient.mk _ GenLoop.const := ((hK i).2 (g x) 4 (by omega)).elim _ _
      exact Quotient.exact hq
    · obtain ⟨H⟩ := null_from_cube r hr hx hfib g ((hK i).2 (g x) 3 hi)
      refine ⟨{ toHomotopy := {
        toContinuousMap := (⟨H, H.continuous⟩ : C(I × Sphere 3, K i)).comp
          ((ContinuousMap.id I).prodMap p.val)
        map_zero_left := fun u => H.apply_zero (p u)
        map_one_left := fun u => H.apply_one (p u) }, prop' := ?_ }⟩
      intro t u hu
      exact H.eq_fst t (Set.mem_singleton_iff.mpr (p.property u hu))
  apply h3 x
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact e.injective ((hkill a).trans (hkill b).symm)

end OMA.R_mo_257665_R2

end PartR

section PartH1

-- Credit: @bigdegenenergy.

theorem OMA.Assembled_mo_257665.sol_H1 : OMA.R_mo_257665_R2.H1 := OMA.R_mo_257665_R2.whitehead_on_three_sphere

end PartH1

section PartH2
-- Credit: @GusEllerm

namespace OMA.R_mo_257665_R2

open OMA.S_mo_257665 (Sphere)
open scoped Topology unitInterval

private def yCoord (u : I^(Fin 3)) (i : Fin 3) : ℝ :=
  2 * (u i : ℝ) - 1

private def tMax (u : I^(Fin 3)) : ℝ :=
  max |yCoord u 0| (max |yCoord u 1| |yCoord u 2|)

private def aVal (u : I^(Fin 3)) : ℝ :=
  1 - tMax u

private def sSq (u : I^(Fin 3)) : ℝ :=
  (yCoord u 0) ^ 2 + (yCoord u 1) ^ 2 + (yCoord u 2) ^ 2

private lemma max_div_pos (x y c : ℝ) (hc : 0 < c) :
    max x y / c = max (x / c) (y / c) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hc))]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hc))]

private lemma abs_yCoord_le_one (u : I^(Fin 3)) (i : Fin 3) : |yCoord u i| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (u i : ℝ) := (u i).2.1
  have h1 : (u i : ℝ) ≤ 1 := (u i).2.2
  rw [yCoord, abs_le]
  constructor <;> linarith

private lemma tMax_le_one (u : I^(Fin 3)) : tMax u ≤ 1 := by
  exact max_le (abs_yCoord_le_one u 0) (max_le (abs_yCoord_le_one u 1) (abs_yCoord_le_one u 2))

private lemma tMax_eq_one_iff (u : I^(Fin 3)) :
    tMax u = 1 ↔ u ∈ Cube.boundary (Fin 3) := by
  have hle : ∀ i : Fin 3, |yCoord u i| ≤ 1 := abs_yCoord_le_one u
  have hmem : u ∈ Cube.boundary (Fin 3) ↔ ∃ i : Fin 3, (u i : ℝ) = 0 ∨ (u i : ℝ) = 1 := by
    change (∃ i : Fin 3, u i = 0 ∨ u i = 1) ↔ _
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact ⟨i, Or.inl (congrArg Subtype.val hi)⟩
      · exact ⟨i, Or.inr (congrArg Subtype.val hi)⟩
    · rintro ⟨i, hi | hi⟩
      · exact ⟨i, Or.inl (Subtype.ext hi)⟩
      · exact ⟨i, Or.inr (Subtype.ext hi)⟩
  rw [hmem]
  have h1 : ∀ i : Fin 3, |yCoord u i| = 1 ↔ (u i : ℝ) = 0 ∨ (u i : ℝ) = 1 := by
    intro i
    have h0 : (0 : ℝ) ≤ (u i : ℝ) := (u i).2.1
    have h1' : (u i : ℝ) ≤ 1 := (u i).2.2
    rw [yCoord, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hmax : tMax u = 1 ↔ |yCoord u 0| = 1 ∨ |yCoord u 1| = 1 ∨ |yCoord u 2| = 1 := by
    unfold tMax
    constructor
    · intro h
      have h0 := hle 0; have h1' := hle 1; have h2 := hle 2
      by_contra hne
      push Not at hne
      have : max |yCoord u 0| (max |yCoord u 1| |yCoord u 2|) < 1 :=
        max_lt (lt_of_le_of_ne h0 hne.1)
          (max_lt (lt_of_le_of_ne h1' hne.2.1) (lt_of_le_of_ne h2 hne.2.2))
      linarith
    · rintro (h | h | h)
      · exact le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2))) (h ▸ le_max_left _ _)
      · exact le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2)))
          (le_trans (h ▸ le_max_left _ _) (le_max_right _ _))
      · exact le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2)))
          (le_trans (h ▸ le_max_right _ _) (le_max_right _ _))
  rw [hmax, h1 0, h1 1, h1 2]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

private lemma denom_pos (u : I^(Fin 3)) : 0 < (aVal u) ^ 2 + sSq u := by
  by_cases ha : aVal u = 0
  · have ht : tMax u = 1 := by unfold aVal at ha; linarith
    have hsq : (tMax u) ^ 2 ≤ sSq u := by
      unfold tMax sSq
      have h0 : |yCoord u 0| ^ 2 = (yCoord u 0) ^ 2 := sq_abs _
      have h1 : |yCoord u 1| ^ 2 = (yCoord u 1) ^ 2 := sq_abs _
      have h2 : |yCoord u 2| ^ 2 = (yCoord u 2) ^ 2 := sq_abs _
      rcases le_total |yCoord u 1| |yCoord u 2| with h12 | h21
      · rw [max_eq_right h12]
        rcases le_total |yCoord u 0| |yCoord u 2| with h02 | h20
        · rw [max_eq_right h02, h2]; nlinarith [sq_nonneg (yCoord u 0), sq_nonneg (yCoord u 1)]
        · rw [max_eq_left h20, h0]; nlinarith [sq_nonneg (yCoord u 1), sq_nonneg (yCoord u 2)]
      · rw [max_eq_left h21]
        rcases le_total |yCoord u 0| |yCoord u 1| with h01 | h10
        · rw [max_eq_right h01, h1]; nlinarith [sq_nonneg (yCoord u 0), sq_nonneg (yCoord u 2)]
        · rw [max_eq_left h10, h0]; nlinarith [sq_nonneg (yCoord u 1), sq_nonneg (yCoord u 2)]
    rw [ht] at hsq
    nlinarith [sq_nonneg (aVal u)]
  · have hs : 0 ≤ sSq u := by
      unfold sSq; positivity
    have ha2 : 0 < (aVal u) ^ 2 := sq_pos_of_ne_zero ha
    linarith

private noncomputable def rVec (u : I^(Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u),
    2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u),
    2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u),
    ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u)
  ]

private lemma norm_rVec (u : I^(Fin 3)) : ‖rVec u‖ = 1 := by
  have hd : (aVal u) ^ 2 + sSq u ≠ 0 := ne_of_gt (denom_pos u)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 4, ‖rVec u i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_four]
    change |2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u)| ^ 2 +
        |2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u)| ^ 2 +
        |2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u)| ^ 2 +
        |((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u)| ^ 2 = 1
    simp only [sq_abs]
    unfold sSq at hd ⊢
    field_simp [hd]
    ring
  rw [hsum, Real.sqrt_one]

private lemma continuous_rVec : Continuous rVec := by
  have hc_y : ∀ i : Fin 3, Continuous (fun u : I^(Fin 3) => yCoord u i) := fun i => by
    unfold yCoord
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  have hc_t : Continuous tMax :=
    (hc_y 0).abs.max ((hc_y 1).abs.max (hc_y 2).abs)
  have hc_a : Continuous aVal := continuous_const.sub hc_t
  have hc_s : Continuous sSq :=
    (((hc_y 0).pow 2).add ((hc_y 1).pow 2)).add ((hc_y 2).pow 2)
  have hc_d : Continuous (fun u : I^(Fin 3) => (aVal u) ^ 2 + sSq u) :=
    (hc_a.pow 2).add hc_s
  have hne : ∀ u : I^(Fin 3), (aVal u) ^ 2 + sSq u ≠ 0 := fun u => ne_of_gt (denom_pos u)
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((continuous_const.mul hc_a).mul (hc_y 0)).div hc_d hne
  · exact ((continuous_const.mul hc_a).mul (hc_y 1)).div hc_d hne
  · exact ((continuous_const.mul hc_a).mul (hc_y 2)).div hc_d hne
  · exact ((hc_a.pow 2).sub hc_s).div hc_d hne

private noncomputable def southPole : Sphere 3 :=
  ⟨WithLp.toLp 2 ![0, 0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    change Real.sqrt (|(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(-1 : ℝ)| ^ 2) = 1
    norm_num⟩

private noncomputable def rMap : C(I^(Fin 3), Sphere 3) :=
  ⟨fun u => ⟨rVec u, mem_sphere_zero_iff_norm.mpr (norm_rVec u)⟩,
    continuous_rVec.subtype_mk _⟩

private lemma rMap_eq_south_iff (u : I^(Fin 3)) :
    rMap u = southPole ↔ u ∈ Cube.boundary (Fin 3) := by
  have hd : 0 < (aVal u) ^ 2 + sSq u := denom_pos u
  have hd0 : (aVal u) ^ 2 + sSq u ≠ 0 := ne_of_gt hd
  constructor
  · intro h
    have h3 : ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = -1 := by
      exact congrArg (fun p : Sphere 3 => p.val 3) h
    have ha0 : aVal u = 0 := by
      have hmul : (aVal u) ^ 2 - sSq u = -((aVal u) ^ 2 + sSq u) := by
        rw [div_eq_iff hd0] at h3; linarith
      have ha2 : (aVal u) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ha2
    have ht1 : tMax u = 1 := by unfold aVal at ha0; linarith
    exact (tMax_eq_one_iff u).mp ht1
  · intro hu
    have ht1 : tMax u = 1 := (tMax_eq_one_iff u).mpr hu
    have ha0 : aVal u = 0 := by unfold aVal; linarith
    apply Subtype.ext
    ext i
    fin_cases i
    · change 2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u) = 0
      simp [ha0]
    · change 2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u) = 0
      simp [ha0]
    · change 2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u) = 0
      simp [ha0]
    · change ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = -1
      have hs0 : sSq u ≠ 0 := by
        have := denom_pos u; rw [ha0] at this; linarith
      rw [ha0]; field_simp [hs0]; ring

private lemma rMap_fib (u v : I^(Fin 3)) (h : rMap u = rMap v) :
    u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)) := by
  by_cases hu : u ∈ Cube.boundary (Fin 3)
  · right
    refine ⟨hu, (rMap_eq_south_iff v).mp ?_⟩
    rw [← h]
    exact (rMap_eq_south_iff u).mpr hu
  · left
    have hv : v ∉ Cube.boundary (Fin 3) := by
      intro hv'
      exact hu ((rMap_eq_south_iff u).mp (h.trans ((rMap_eq_south_iff v).mpr hv')))
    have hau : 0 < aVal u := by
      have hle := tMax_le_one u
      have hne : tMax u ≠ 1 := fun ht => hu ((tMax_eq_one_iff u).mp ht)
      unfold aVal; linarith [lt_of_le_of_ne hle hne]
    have hav : 0 < aVal v := by
      have hle := tMax_le_one v
      have hne : tMax v ≠ 1 := fun ht => hv ((tMax_eq_one_iff v).mp ht)
      unfold aVal; linarith [lt_of_le_of_ne hle hne]
    have hdu : (aVal u) ^ 2 + sSq u ≠ 0 := ne_of_gt (denom_pos u)
    have hdv : (aVal v) ^ 2 + sSq v ≠ 0 := ne_of_gt (denom_pos v)
    have hcoord : ∀ k : Fin 4, (rVec u) k = (rVec v) k := fun k =>
      congrArg (fun p : Sphere 3 => p.val k) h
    have h3 : ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) =
        ((aVal v) ^ 2 - sSq v) / ((aVal v) ^ 2 + sSq v) := hcoord 3
    have h1p_u : 1 + ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) =
        2 * (aVal u) ^ 2 / ((aVal u) ^ 2 + sSq u) := by
      field_simp [hdu]; ring
    have h1p_v : 1 + ((aVal v) ^ 2 - sSq v) / ((aVal v) ^ 2 + sSq v) =
        2 * (aVal v) ^ 2 / ((aVal v) ^ 2 + sSq v) := by
      field_simp [hdv]; ring
    have h1p_eq : 2 * (aVal u) ^ 2 / ((aVal u) ^ 2 + sSq u) =
        2 * (aVal v) ^ 2 / ((aVal v) ^ 2 + sSq v) := by
      rw [← h1p_u, ← h1p_v, h3]
    have hratio : ∀ i : Fin 3, yCoord u i / aVal u = yCoord v i / aVal v := by
      intro i
      have hi : 2 * aVal u * yCoord u i / ((aVal u) ^ 2 + sSq u) =
          2 * aVal v * yCoord v i / ((aVal v) ^ 2 + sSq v) := by
        fin_cases i
        · exact hcoord 0
        · exact hcoord 1
        · exact hcoord 2
      have hdiv := congrArg₂ (· / ·) hi h1p_eq
      have hau0 : aVal u ≠ 0 := ne_of_gt hau
      have hav0 : aVal v ≠ 0 := ne_of_gt hav
      have hleft : (2 * aVal u * yCoord u i / ((aVal u) ^ 2 + sSq u)) /
          (2 * (aVal u) ^ 2 / ((aVal u) ^ 2 + sSq u)) = yCoord u i / aVal u := by
        field_simp [hdu, hau0]
      have hright : (2 * aVal v * yCoord v i / ((aVal v) ^ 2 + sSq v)) /
          (2 * (aVal v) ^ 2 / ((aVal v) ^ 2 + sSq v)) = yCoord v i / aVal v := by
        field_simp [hdv, hav0]
      rw [hleft, hright] at hdiv
      exact hdiv
    have habs : ∀ i : Fin 3, |yCoord u i| / aVal u = |yCoord v i| / aVal v := fun i => by
      have := congrArg abs (hratio i)
      rwa [abs_div, abs_div, abs_of_pos hau, abs_of_pos hav] at this
    have htmax_ratio : tMax u / aVal u = tMax v / aVal v := by
      unfold tMax
      rw [max_div_pos _ _ _ hau, max_div_pos _ _ _ hau,
          max_div_pos _ _ _ hav, max_div_pos _ _ _ hav,
          habs 0, habs 1, habs 2]
    have hteq : tMax u = tMax v := by
      have hau0 : aVal u ≠ 0 := ne_of_gt hau
      have hav0 : aVal v ≠ 0 := ne_of_gt hav
      rw [div_eq_div_iff hau0 hav0] at htmax_ratio
      unfold aVal at htmax_ratio
      linarith
    have haeq : aVal u = aVal v := by unfold aVal; linarith
    funext i
    apply Subtype.ext
    have hy : yCoord u i = yCoord v i := by
      have hi := hratio i
      rw [haeq, div_left_inj' (ne_of_gt hav)] at hi
      exact hi
    unfold yCoord at hy
    linarith

private lemma rMap_surj : Function.Surjective rMap := by
  intro q
  have hnorm : (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 + (q.val 3) ^ 2 = 1 := by
    have hn : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    have hsq := congrArg (fun x : ℝ => x ^ 2) hn
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_four] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  by_cases hq3 : q.val 3 = -1
  · let u0 : I^(Fin 3) := fun _ => ⟨0, by norm_num, by norm_num⟩
    refine ⟨u0, ?_⟩
    have hu0 : u0 ∈ Cube.boundary (Fin 3) := by
      exact ⟨0, Or.inl rfl⟩
    rw [(rMap_eq_south_iff u0).mpr hu0]
    have hq0 : q.val 0 = 0 := by nlinarith
    have hq1 : q.val 1 = 0 := by nlinarith
    have hq2 : q.val 2 = 0 := by nlinarith
    apply Subtype.ext
    ext i
    fin_cases i
    · change (0 : ℝ) = q.val 0; linarith
    · change (0 : ℝ) = q.val 1; linarith
    · change (0 : ℝ) = q.val 2; linarith
    · change (-1 : ℝ) = q.val 3; linarith
  · have hq3_gt : -1 < q.val 3 := by
      have : (q.val 3) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.val 0), sq_nonneg (q.val 1), sq_nonneg (q.val 2)]
      have hge : -1 ≤ q.val 3 := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm hq3)
    have hp : 0 < 1 + q.val 3 := by linarith
    let w : Fin 3 → ℝ := fun i => q.val i.castSucc / (1 + q.val 3)
    let M : ℝ := max |w 0| (max |w 1| |w 2|)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have h1M : 0 < 1 + M := by linarith
    let y : Fin 3 → ℝ := fun i => w i / (1 + M)
    have hy_abs : ∀ i : Fin 3, |y i| ≤ M / (1 + M) := fun i => by
      rw [show y i = w i / (1 + M) from rfl, abs_div, abs_of_pos h1M]
      apply div_le_div_of_nonneg_right _ (le_of_lt h1M)
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hMlt : M / (1 + M) < 1 := by
      rw [div_lt_one h1M]; linarith
    let u : I^(Fin 3) := fun i => ⟨(y i + 1) / 2, by
      have hi := abs_le.mp (le_trans (hy_abs i) (le_of_lt hMlt))
      constructor <;> linarith⟩
    refine ⟨u, ?_⟩
    have hyu : ∀ i : Fin 3, yCoord u i = y i := fun i => by
      simp [yCoord, u]; ring
    have htmax : tMax u = M / (1 + M) := by
      unfold tMax
      rw [hyu 0, hyu 1, hyu 2]
      simp only [y, abs_div, abs_of_pos h1M]
      rw [← max_div_pos _ _ _ h1M, ← max_div_pos _ _ _ h1M]
    have ha : aVal u = 1 / (1 + M) := by
      unfold aVal; rw [htmax]; field_simp [ne_of_gt h1M]; ring
    have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = (1 - q.val 3) / (1 + q.val 3) := by
      simp only [w]
      have h012 : (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 = 1 - (q.val 3) ^ 2 := by linarith
      have hp0 : 1 + q.val 3 ≠ 0 := ne_of_gt hp
      field_simp [hp0]
      change (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 = (1 + q.val 3) * (1 - q.val 3)
      nlinarith
    have hssq : sSq u = ((1 - q.val 3) / (1 + q.val 3)) / (1 + M) ^ 2 := by
      unfold sSq
      rw [hyu 0, hyu 1, hyu 2]
      simp only [y]
      have h1M0 : 1 + M ≠ 0 := ne_of_gt h1M
      rw [← hw_sq]
      field_simp [h1M0]
    have hden : (aVal u) ^ 2 + sSq u = (2 / (1 + q.val 3)) / (1 + M) ^ 2 := by
      rw [ha, hssq]
      have h1M0 : 1 + M ≠ 0 := ne_of_gt h1M
      have hp0 : 1 + q.val 3 ≠ 0 := ne_of_gt hp
      field_simp [h1M0, hp0]
      ring
    have h1M0 : 1 + M ≠ 0 := ne_of_gt h1M
    have hp0 : 1 + q.val 3 ≠ 0 := ne_of_gt hp
    apply Subtype.ext
    ext i
    fin_cases i
    · change 2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u) = q.val 0
      rw [hden, ha, hyu 0]; simp only [y, w]; field_simp [h1M0, hp0]; rfl
    · change 2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u) = q.val 1
      rw [hden, ha, hyu 1]; simp only [y, w]; field_simp [h1M0, hp0]; rfl
    · change 2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u) = q.val 2
      rw [hden, ha, hyu 2]; simp only [y, w]; field_simp [h1M0, hp0]; rfl
    · change ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = q.val 3
      rw [hden, ha, hssq]; field_simp [h1M0, hp0]; ring

end OMA.R_mo_257665_R2

theorem OMA.Assembled_mo_257665.sol_H2 : OMA.R_mo_257665_R2.H2 :=
  ⟨OMA.R_mo_257665_R2.southPole, OMA.R_mo_257665_R2.rMap,
   OMA.R_mo_257665_R2.rMap_surj, OMA.R_mo_257665_R2.rMap_eq_south_iff,
   OMA.R_mo_257665_R2.rMap_fib⟩

end PartH2

section PartH3

-- Credit: @GusEllerm

namespace MO257665H3

open scoped Topology unitInterval BigOperators

/-
  Part 1: Alexander-Spanier cohomology over ZMod 2
-/

abbrev Cochain (n : ℕ) (X : Type) := (Fin (n + 1) → X) → ZMod 2

def d {n : ℕ} {X : Type} (c : Cochain n X) : Cochain (n + 1) X :=
  fun x => ∑ i : Fin (n + 2), c (x ∘ i.succAbove)

lemma d_zero {n : ℕ} {X : Type} : d (0 : Cochain n X) = 0 := by
  ext x; simp [d]

lemma d_add {n : ℕ} {X : Type} (a b : Cochain n X) :
    d (a + b) = d a + d b := by
  ext x; simp [d, Finset.sum_add_distrib]

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma zmod2_neg (a : ZMod 2) : -a = a := by
  revert a; decide

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

lemma cochain_add_self {n : ℕ} {X : Type} (a : Cochain n X) : a + a = 0 := by
  ext x; exact zmod2_add_self (a x)

lemma sum_involution_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    (sw : α → α) (f : α → ZMod 2)
    (hinvol : ∀ a, sw (sw a) = a) (hne : ∀ a, sw a ≠ a) (hf : ∀ a, f (sw a) = f a) :
    ∑ a : α, f a = 0 := by
  classical
  have haux : ∀ (s : Finset α), (∀ a ∈ s, sw a ∈ s) → ∑ a ∈ s, f a = 0 := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hinv
      by_cases hne_s : s.Nonempty
      · obtain ⟨a, ha⟩ := hne_s
        have hswa : sw a ∈ s := hinv a ha
        let s' := (s.erase a).erase (sw a)
        have hss' : s' ⊂ s := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
          intro heq
          have : a ∈ s' := heq ▸ ha
          exact (Finset.notMem_erase a s) (Finset.mem_of_mem_erase this)
        have hinv' : ∀ b ∈ s', sw b ∈ s' := by
          intro b hb
          have hb1 : b ≠ sw a := (Finset.mem_erase.mp hb).1
          have hb2 : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          have hbs : b ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hinv b hbs⟩⟩
          · intro heq; exact hb2 (by rw [← hinvol b, heq, hinvol a])
          · intro heq; exact hb1 (by rw [← hinvol b, heq])
        have hsplit : s = insert (sw a) (insert a s') := by
          ext b
          simp only [s', Finset.mem_insert, Finset.mem_erase]
          by_cases h1 : b = sw a
          · subst h1; simp [hswa]
          · by_cases h2 : b = a
            · subst h2; simp [ha]
            · simp [h1, h2]
        have hmem1 : sw a ∉ insert a s' := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne a, Finset.notMem_erase _ _⟩
        have hmem2 : a ∉ s' := fun h => Finset.notMem_erase a s (Finset.mem_of_mem_erase h)
        rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih s' hss' hinv',
            add_zero, hf a, zmod2_add_self]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_s, Finset.sum_empty]
  exact haux Finset.univ (fun _ _ => Finset.mem_univ _)

lemma d_comp_d {n : ℕ} {X : Type} (c : Cochain n X) : d (d c) = 0 := by
  ext x
  simp only [d, Pi.zero_apply]
  rw [Finset.sum_sigma']
  let sw : (Σ _ : Fin (n + 3), Fin (n + 2)) → (Σ _ : Fin (n + 3), Fin (n + 2)) :=
    fun p =>
      if h : p.2.castSucc < p.1 then
        ⟨p.2.castSucc, p.1.pred (by intro h0; rw [h0] at h; exact Fin.not_lt_zero _ h)⟩
      else
        ⟨p.2.succ, p.1.castPred (by
          intro hlast
          have hle : p.1.val ≤ p.2.val := le_of_not_gt h
          have hlt : p.2.val < n + 2 := p.2.isLt
          have h1 : p.1.val = n + 2 := congrArg Fin.val hlast
          omega)⟩
  have hsw_invol : ∀ p, sw (sw p) = p := by
    intro ⟨i, j⟩
    by_cases h : j.castSucc < i
    · have h1 : ¬ (i.pred (by intro h0; rw [h0] at h; exact Fin.not_lt_zero _ h)).castSucc <
          j.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h ⊢
        omega
      simp only [sw, dif_pos h, dif_neg h1]
      ext
      · simp only [Fin.val_succ, Fin.val_pred]
        have : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) h
        omega
      · simp
    · have h1 : (i.castPred (by
          intro hlast
          have hle : i.val ≤ j.val := le_of_not_gt h
          have hlt : j.val < n + 2 := j.isLt
          have h1 : i.val = n + 2 := congrArg Fin.val hlast
          omega)).castSucc < j.succ := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
        have hle : i.val ≤ j.val := le_of_not_gt h
        omega
      simp only [sw, dif_neg h, dif_pos h1]
      ext <;> simp
  have hsw_ne : ∀ p, sw p ≠ p := by
    intro ⟨i, j⟩ heq
    by_cases h : j.castSucc < i
    · simp only [sw, dif_pos h, Sigma.mk.inj_iff] at heq
      have := congrArg Fin.val heq.1
      simp only [Fin.val_castSucc] at this
      have : j.val < i.val := h
      omega
    · simp only [sw, dif_neg h, Sigma.mk.inj_iff] at heq
      have := congrArg Fin.val heq.1
      simp only [Fin.val_succ] at this
      have : i.val ≤ j.val := le_of_not_gt h
      omega
  have hsw_val : ∀ p : Σ _ : Fin (n + 3), Fin (n + 2),
      c (x ∘ (sw p).1.succAbove ∘ (sw p).2.succAbove) =
      c (x ∘ p.1.succAbove ∘ p.2.succAbove) := by
    intro ⟨i, j⟩
    congr 1; funext k
    simp only [Function.comp_apply]
    congr 1
    by_cases h : j.castSucc < i
    · simp only [sw, dif_pos h]
      apply Fin.ext
      simp only [Fin.succAbove]
      have hjlt : j.val < i.val := h
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at * <;> omega
    · simp only [sw, dif_neg h]
      apply Fin.ext
      simp only [Fin.succAbove]
      have hle : i.val ≤ j.val := le_of_not_gt h
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred] at * <;> omega
  exact sum_involution_eq_zero sw (fun p => c (x ∘ p.1.succAbove ∘ p.2.succAbove))
    hsw_invol hsw_ne hsw_val

def LocallyZero {n : ℕ} {X : Type} [TopologicalSpace X] (c : Cochain n X) : Prop :=
  ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ ∧
    ∀ x : Fin (n + 1) → X, (∃ U ∈ 𝒰, ∀ j, x j ∈ U) → c x = 0

lemma LocallyZero.zero {n : ℕ} {X : Type} [TopologicalSpace X] :
    LocallyZero (0 : Cochain n X) :=
  ⟨{Set.univ}, by simp, by simp, fun _ _ => rfl⟩

lemma LocallyZero.add {n : ℕ} {X : Type} [TopologicalSpace X] {a b : Cochain n X}
    (ha : LocallyZero a) (hb : LocallyZero b) : LocallyZero (a + b) := by
  obtain ⟨𝒰₁, h1o, h1c, h1z⟩ := ha
  obtain ⟨𝒰₂, h2o, h2c, h2z⟩ := hb
  refine ⟨{W | ∃ U ∈ 𝒰₁, ∃ V ∈ 𝒰₂, W = U ∩ V}, ?_, ?_, ?_⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩; exact (h1o U hU).inter (h2o V hV)
  · ext p; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hp1 : p ∈ ⋃₀ 𝒰₁ := by rw [h1c]; trivial
    have hp2 : p ∈ ⋃₀ 𝒰₂ := by rw [h2c]; trivial
    obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hp1
    obtain ⟨V, hV, hpV⟩ := Set.mem_sUnion.mp hp2
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hpU, hpV⟩
  · rintro x ⟨_, ⟨U, hU, V, hV, rfl⟩, hx⟩
    simp only [Pi.add_apply]
    rw [h1z x ⟨U, hU, fun j => (hx j).1⟩, h2z x ⟨V, hV, fun j => (hx j).2⟩, add_zero]

lemma LocallyZero.d {n : ℕ} {X : Type} [TopologicalSpace X] {c : Cochain n X}
    (hc : LocallyZero c) : LocallyZero (d c) := by
  obtain ⟨𝒰, ho, hcov, hz⟩ := hc
  refine ⟨𝒰, ho, hcov, ?_⟩
  rintro x ⟨U, hU, hx⟩
  simp only [MO257665H3.d]
  exact Finset.sum_eq_zero fun i _ => hz _ ⟨U, hU, fun j => hx (i.succAbove j)⟩

def pullbackCochain {n : ℕ} {X Y : Type} (f : X → Y) (c : Cochain n Y) : Cochain n X :=
  fun x => c (f ∘ x)

lemma pullbackCochain_d {n : ℕ} {X Y : Type} (f : X → Y) (c : Cochain n Y) :
    pullbackCochain f (d c) = d (pullbackCochain f c) := by
  ext x; rfl

lemma LocallyZero.pullback {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {c : Cochain n Y} (hc : LocallyZero c) :
    LocallyZero (pullbackCochain f c) := by
  obtain ⟨𝒰, ho, hcov, hz⟩ := hc
  refine ⟨(fun U => f ⁻¹' U) '' 𝒰, ?_, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩; exact (ho U hU).preimage f.continuous
  · ext p; simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hp : f p ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hp
    exact ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, hpU⟩
  · rintro x ⟨_, ⟨U, hU, rfl⟩, hx⟩
    exact hz (f ∘ x) ⟨U, hU, fun j => hx j⟩

def IsCocycle {n : ℕ} {X : Type} [TopologicalSpace X] (c : Cochain n X) : Prop :=
  LocallyZero (d c)

def IsCoboundary : (n : ℕ) → {X : Type} → [TopologicalSpace X] → Cochain n X → Prop
  | 0, _, _, c => LocallyZero c
  | n + 1, _, _, c => ∃ b : Cochain n _, LocallyZero (c + d b)

lemma IsCoboundary.zero {n : ℕ} {X : Type} [TopologicalSpace X] :
    IsCoboundary n (0 : Cochain n X) := by
  cases n with
  | zero => exact LocallyZero.zero
  | succ n => refine ⟨0, ?_⟩; rw [d_zero, add_zero]; exact LocallyZero.zero

lemma IsCoboundary.add {n : ℕ} {X : Type} [TopologicalSpace X] {a b : Cochain n X}
    (ha : IsCoboundary n a) (hb : IsCoboundary n b) : IsCoboundary n (a + b) := by
  cases n with
  | zero => exact LocallyZero.add ha hb
  | succ n =>
    obtain ⟨b1, h1⟩ := ha
    obtain ⟨b2, h2⟩ := hb
    refine ⟨b1 + b2, ?_⟩
    have heq : (a + b) + d (b1 + b2) = (a + d b1) + (b + d b2) := by
      rw [d_add]; abel
    rw [heq]; exact LocallyZero.add h1 h2

lemma IsCoboundary.of_locallyZero {n : ℕ} {X : Type} [TopologicalSpace X] {c : Cochain n X}
    (hc : LocallyZero c) : IsCoboundary n c := by
  cases n with
  | zero => exact hc
  | succ n => refine ⟨0, ?_⟩; rw [d_zero, add_zero]; exact hc

lemma IsCoboundary.isCocycle {n : ℕ} {X : Type} [TopologicalSpace X] {c : Cochain n X}
    (hc : IsCoboundary n c) : IsCocycle c := by
  cases n with
  | zero => exact hc.d
  | succ n =>
    obtain ⟨b, hb⟩ := hc
    have hdb : d (c + d b) = d c := by rw [d_add, d_comp_d, add_zero]
    rw [IsCocycle, ← hdb]
    exact hb.d

lemma IsCoboundary.pullback {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {c : Cochain n Y} (hc : IsCoboundary n c) :
    IsCoboundary n (pullbackCochain f c) := by
  cases n with
  | zero => exact LocallyZero.pullback f hc
  | succ n =>
    obtain ⟨b, hb⟩ := hc
    refine ⟨pullbackCochain f b, ?_⟩
    have heq : pullbackCochain f c + d (pullbackCochain f b) = pullbackCochain f (c + d b) := by
      ext x; rfl
    rw [heq]
    exact LocallyZero.pullback f hb

lemma IsCoboundary.of_cast {n m : ℕ} {X : Type} [TopologicalSpace X] (h : n = m + 1)
    {c : Cochain n X} (b : Cochain m X)
    (hb : LocallyZero (fun x : Fin (n + 1) → X => c x + d b (fun i => x ⟨i.1, by omega⟩))) :
    IsCoboundary n c := by
  subst h
  exact ⟨b, hb⟩

abbrev Cocycle (n : ℕ) (X : Type) [TopologicalSpace X] := {c : Cochain n X // IsCocycle c}

def cohomSetoid (n : ℕ) (X : Type) [TopologicalSpace X] : Setoid (Cocycle n X) where
  r a b := IsCoboundary n (a.1 + b.1)
  iseqv := {
    refl := fun a => by rw [cochain_add_self]; exact IsCoboundary.zero
    symm := fun {a b} h => by rw [add_comm]; exact h
    trans := fun {a b c} h1 h2 => by
      have heq : a.1 + c.1 = (a.1 + b.1) + (b.1 + c.1) := by
        ext x; have := zmod2_add_self (b.1 x)
        calc a.1 x + c.1 x = a.1 x + 0 + c.1 x := by simp
          _ = a.1 x + (b.1 x + b.1 x) + c.1 x := by rw [this]
          _ = (a.1 x + b.1 x) + (b.1 x + c.1 x) := by ring
      rw [heq]; exact IsCoboundary.add h1 h2
  }

abbrev Cohom (n : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  Quotient (cohomSetoid n X)

def mkCohom {n : ℕ} {X : Type} [TopologicalSpace X] (c : Cochain n X) (hc : IsCocycle c) :
    Cohom n X :=
  Quotient.mk (cohomSetoid n X) ⟨c, hc⟩

instance {n : ℕ} {X : Type} [TopologicalSpace X] : Zero (Cohom n X) where
  zero := mkCohom 0 (by rw [IsCocycle, d_zero]; exact LocallyZero.zero)

instance {n : ℕ} {X : Type} [TopologicalSpace X] : Add (Cohom n X) where
  add := Quotient.lift₂
    (fun a b => mkCohom (a.1 + b.1) (by rw [IsCocycle, d_add]; exact LocallyZero.add a.2 b.2))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change IsCoboundary n ((a₁.1 + b₁.1) + (a₂.1 + b₂.1))
      have heq : (a₁.1 + b₁.1) + (a₂.1 + b₂.1) = (a₁.1 + a₂.1) + (b₁.1 + b₂.1) := by abel
      rw [heq]; exact IsCoboundary.add ha hb)

instance {n : ℕ} {X : Type} [TopologicalSpace X] : Neg (Cohom n X) where
  neg := id

instance {n : ℕ} {X : Type} [TopologicalSpace X] : AddCommGroup (Cohom n X) where
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    induction c using Quotient.inductionOn with | _ c =>
    apply Quotient.sound
    change IsCoboundary n ((a.1 + b.1 + c.1) + (a.1 + (b.1 + c.1)))
    have : (a.1 + b.1 + c.1) + (a.1 + (b.1 + c.1)) = 0 := by
      ext x; simp only [Pi.add_apply, Pi.zero_apply]; ring_nf; rw [zmod2_two]; ring
    rw [this]; exact IsCoboundary.zero
  zero_add a := by
    induction a using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    change IsCoboundary n ((0 + a.1) + a.1)
    rw [zero_add, cochain_add_self]; exact IsCoboundary.zero
  add_zero a := by
    induction a using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    change IsCoboundary n ((a.1 + 0) + a.1)
    rw [add_zero, cochain_add_self]; exact IsCoboundary.zero
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    change IsCoboundary n ((a.1 + a.1) + 0)
    rw [cochain_add_self, add_zero]; exact IsCoboundary.zero
  add_comm a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    apply Quotient.sound
    change IsCoboundary n ((a.1 + b.1) + (b.1 + a.1))
    rw [add_comm b.1 a.1, cochain_add_self]; exact IsCoboundary.zero
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma cohom_eq_zero_iff {n : ℕ} {X : Type} [TopologicalSpace X]
    (c : Cochain n X) (hc : IsCocycle c) :
    mkCohom c hc = 0 ↔ IsCoboundary n c := by
  change Quotient.mk (cohomSetoid n X) ⟨c, hc⟩ = Quotient.mk (cohomSetoid n X) ⟨0, _⟩ ↔ _
  rw [Quotient.eq]
  change IsCoboundary n (c + 0) ↔ IsCoboundary n c
  rw [add_zero]

lemma cohom_add_self {n : ℕ} {X : Type} [TopologicalSpace X] (a : Cohom n X) :
    a + a = 0 := neg_add_cancel a

lemma cohom_eq_iff_add_eq_zero {n : ℕ} {X : Type} [TopologicalSpace X] (a b : Cohom n X) :
    a = b ↔ a + b = 0 := by
  constructor
  · rintro rfl; exact cohom_add_self a
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (b + b) := by rw [cohom_add_self]
      _ = (a + b) + b := (add_assoc a b b).symm
      _ = 0 + b := by rw [h]
      _ = b := zero_add b

def pullback {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Cohom n Y →+ Cohom n X where
  toFun := Quotient.lift
    (fun a => mkCohom (pullbackCochain f a.1) (by
      rw [IsCocycle, ← pullbackCochain_d]; exact a.2.pullback f))
    (fun a b hab => by
      apply Quotient.sound
      change IsCoboundary n (pullbackCochain f a.1 + pullbackCochain f b.1)
      have heq : pullbackCochain f a.1 + pullbackCochain f b.1 =
          pullbackCochain f (a.1 + b.1) := rfl
      rw [heq]; exact hab.pullback f)
  map_zero' := by
    apply Quotient.sound
    change IsCoboundary n (pullbackCochain f 0 + 0)
    have : pullbackCochain f (0 : Cochain n Y) + 0 = 0 := by ext x; simp [pullbackCochain]
    rw [this]; exact IsCoboundary.zero
  map_add' a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    apply Quotient.sound
    change IsCoboundary n (pullbackCochain f (a.1 + b.1) +
      (pullbackCochain f a.1 + pullbackCochain f b.1))
    have : pullbackCochain f (a.1 + b.1) = pullbackCochain f a.1 + pullbackCochain f b.1 := rfl
    rw [this, cochain_add_self]; exact IsCoboundary.zero

lemma pullback_id {n : ℕ} {X : Type} [TopologicalSpace X] (a : Cohom n X) :
    pullback (ContinuousMap.id X) a = a := by
  induction a using Quotient.inductionOn with | _ a =>
  rfl

lemma pullback_comp {n : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (a : Cohom n Z) :
    pullback (g.comp f) a = pullback f (pullback g a) := by
  induction a using Quotient.inductionOn with | _ a =>
  rfl

/-
  Part 2: Cup product, cup_1 product, and Steenrod square Sq2 : Cohom 3 X → Cohom 5 X
-/

def cup {p q : ℕ} {X : Type} (a : Cochain p X) (b : Cochain q X) : Cochain (p + q) X :=
  fun x => a (fun i => x ⟨i.1, by omega⟩) * b (fun j => x ⟨p + j.1, by omega⟩)

lemma LocallyZero.cup_left {p q : ℕ} {X : Type} [TopologicalSpace X]
    {a : Cochain p X} (ha : LocallyZero a) (b : Cochain q X) :
    LocallyZero (cup a b) := by
  obtain ⟨𝒰, ho, hcov, hz⟩ := ha
  refine ⟨𝒰, ho, hcov, ?_⟩
  rintro x ⟨U, hU, hx⟩
  simp only [cup, hz _ ⟨U, hU, fun i => hx ⟨i.1, by omega⟩⟩, zero_mul]

lemma LocallyZero.cup_right {p q : ℕ} {X : Type} [TopologicalSpace X]
    (a : Cochain p X) {b : Cochain q X} (hb : LocallyZero b) :
    LocallyZero (cup a b) := by
  obtain ⟨𝒰, ho, hcov, hz⟩ := hb
  refine ⟨𝒰, ho, hcov, ?_⟩
  rintro x ⟨U, hU, hx⟩
  simp only [cup, hz _ ⟨U, hU, fun j => hx ⟨p + j.1, by omega⟩⟩, mul_zero]

lemma d_cup {p q : ℕ} {X : Type} (a : Cochain p X) (b : Cochain q X) :
    d (cup a b) =
      (fun x => cup (d a) b (fun i => x ⟨i.1, by omega⟩) +
                cup a (d b) (fun i => x ⟨i.1, by omega⟩)) := by
  ext x
  simp only [d, cup, Function.comp_apply]
  rw [Finset.sum_mul, Finset.mul_sum]
  have h1 : (∑ i : Fin (p + 2), a (fun k => x ⟨(i.succAbove k).1, by omega⟩) *
        b (fun j => x ⟨p + 1 + j.1, by omega⟩)) =
      (∑ i : Fin (p + 1), a (fun k => x ⟨(i.castSucc.succAbove k).1, by omega⟩) *
        b (fun j => x ⟨p + 1 + j.1, by omega⟩)) +
      a (fun k => x ⟨k.1, by omega⟩) * b (fun j => x ⟨p + 1 + j.1, by omega⟩) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    simp [Fin.succAbove_last]
  have h2 : (∑ i : Fin (q + 2), a (fun k => x ⟨k.1, by omega⟩) *
        b (fun j => x ⟨p + (i.succAbove j).1, by omega⟩)) =
      a (fun k => x ⟨k.1, by omega⟩) * b (fun j => x ⟨p + 1 + j.1, by omega⟩) +
      (∑ i : Fin (q + 1), a (fun k => x ⟨k.1, by omega⟩) *
        b (fun j => x ⟨p + (i.succ.succAbove j).1, by omega⟩)) := by
    rw [Fin.sum_univ_succ]
    congr 1
    congr 1
    apply congrArg b; funext j; congr 1; apply Fin.ext
    simp only [Fin.succAbove_zero, Fin.val_succ]; omega
  have h1' : (∑ i : Fin (p + 2), a ((fun k => x ⟨k.1, by omega⟩) ∘ i.succAbove) *
        b (fun j => x ⟨p + 1 + j.1, by omega⟩)) =
      (∑ i : Fin (p + 2), a (fun k => x ⟨(i.succAbove k).1, by omega⟩) *
        b (fun j => x ⟨p + 1 + j.1, by omega⟩)) := rfl
  have h2' : (∑ i : Fin (q + 2), a (fun k => x ⟨k.1, by omega⟩) *
        b ((fun j => x ⟨p + j.1, by omega⟩) ∘ i.succAbove)) =
      (∑ i : Fin (q + 2), a (fun k => x ⟨k.1, by omega⟩) *
        b (fun j => x ⟨p + (i.succAbove j).1, by omega⟩)) := rfl
  rw [h1', h2', h1, h2]
  have hmid : ∀ u v m : ZMod 2, (u + m) + (m + v) = u + v := by
    intro u v m
    calc (u + m) + (m + v) = u + (m + m) + v := by ring
      _ = u + 0 + v := by rw [zmod2_add_self]
      _ = u + v := by ring
  rw [hmid]
  have hsplit : ∀ f : Fin (p + q + 2) → ZMod 2,
      ∑ i : Fin (p + q + 2), f i =
      (∑ i : Fin (p + 1), f ⟨i.1, by omega⟩) +
      (∑ i : Fin (q + 1), f ⟨p + 1 + i.1, by omega⟩) := by
    intro f
    let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin (p + q + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro i _; apply congrArg f; apply Fin.ext; simp [e]
    · apply Finset.sum_congr rfl; intro i _; apply congrArg f; apply Fin.ext; simp [e]
  rw [hsplit]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    congr 1
    · congr 1; funext k; congr 1; apply Fin.ext
      simp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · congr 1; funext j; congr 1; apply Fin.ext
      simp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · apply Finset.sum_congr rfl; intro i _
    congr 1
    · congr 1; funext k; congr 1; apply Fin.ext
      simp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · congr 1; funext j; congr 1; apply Fin.ext
      simp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma pullbackCochain_cup {p q : ℕ} {X Y : Type} (f : X → Y)
    (a : Cochain p Y) (b : Cochain q Y) :
    pullbackCochain f (cup a b) = cup (pullbackCochain f a) (pullbackCochain f b) := by
  ext x; rfl

def cupCohom {p q : ℕ} {X : Type} [TopologicalSpace X] :
    Cohom p X → Cohom q X → Cohom (p + q) X :=
  Quotient.lift₂
    (fun a b => mkCohom (cup a.1 b.1) (by
      rw [IsCocycle, d_cup]
      have h1 : LocallyZero (fun x : Fin (p + q + 2) → X =>
          cup (d a.1) b.1 (fun i => x ⟨i.1, by omega⟩)) := by
        obtain ⟨𝒰, ho, hc, hz⟩ := a.2.cup_left b.1
        exact ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => hz _ ⟨U, hU, fun j => hx _⟩⟩
      have h2 : LocallyZero (fun x : Fin (p + q + 2) → X =>
          cup a.1 (d b.1) (fun i => x ⟨i.1, by omega⟩)) := by
        obtain ⟨𝒰, ho, hc, hz⟩ := b.2.cup_right a.1
        exact ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => hz _ ⟨U, hU, fun j => hx _⟩⟩
      exact h1.add h2))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change IsCoboundary (p + q) (cup a₁.1 b₁.1 + cup a₂.1 b₂.1)
      have hdecomp : cup a₁.1 b₁.1 + cup a₂.1 b₂.1 =
          cup (a₁.1 + a₂.1) b₁.1 + cup a₂.1 (b₁.1 + b₂.1) := by
        ext x; simp only [cup, Pi.add_apply]
        ring_nf; rw [zmod2_two]; ring
      rw [hdecomp]
      apply IsCoboundary.add
      · cases p with
        | zero => exact IsCoboundary.of_locallyZero (ha.cup_left b₁.1)
        | succ p =>
          obtain ⟨u, hu⟩ := ha
          apply IsCoboundary.of_cast (m := p + q) (by omega) (cup u b₁.1)
          have hgoal : (fun x : Fin (p + 1 + q + 1) → X =>
              cup (a₁.1 + a₂.1) b₁.1 x + d (cup u b₁.1) (fun i => x ⟨i.1, by omega⟩)) =
              (fun x => cup (a₁.1 + a₂.1 + d u) b₁.1 x +
                cup u (d b₁.1) (fun i => x ⟨i.1, by omega⟩)) := by
            ext x
            rw [d_cup]
            simp only [cup, Pi.add_apply]
            ring
          rw [hgoal]
          have h1 : LocallyZero (cup (a₁.1 + a₂.1 + d u) b₁.1) := hu.cup_left b₁.1
          have h2 : LocallyZero (fun x : Fin (p + 1 + q + 1) → X =>
              cup u (d b₁.1) (fun i => x ⟨i.1, by omega⟩)) := by
            obtain ⟨𝒰, ho, hc, hz⟩ := b₁.2.cup_right u
            exact ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => hz _ ⟨U, hU, fun j => hx _⟩⟩
          exact h1.add h2
      · cases q with
        | zero => exact IsCoboundary.of_locallyZero (hb.cup_right a₂.1)
        | succ q =>
          obtain ⟨v, hv⟩ := hb
          apply IsCoboundary.of_cast (m := p + q) (by omega) (cup a₂.1 v)
          have hgoal : (fun x : Fin (p + (q + 1) + 1) → X =>
              cup a₂.1 (b₁.1 + b₂.1) x + d (cup a₂.1 v) (fun i => x ⟨i.1, by omega⟩)) =
              (fun x => cup a₂.1 (b₁.1 + b₂.1 + d v) x +
                cup (d a₂.1) v (fun i => x ⟨i.1, by omega⟩)) := by
            ext x
            rw [d_cup]
            simp only [cup, Pi.add_apply]
            ring
          rw [hgoal]
          have h1 : LocallyZero (cup a₂.1 (b₁.1 + b₂.1 + d v)) := hv.cup_right a₂.1
          have h2 : LocallyZero (fun x : Fin (p + (q + 1) + 1) → X =>
              cup (d a₂.1) v (fun i => x ⟨i.1, by omega⟩)) := by
            obtain ⟨𝒰, ho, hc, hz⟩ := a₂.2.cup_left v
            exact ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => hz _ ⟨U, hU, fun j => hx _⟩⟩
          exact h1.add h2)

lemma pullback_cupCohom {p q : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (a : Cohom p Y) (b : Cohom q Y) :
    pullback f (cupCohom a b) = cupCohom (pullback f a) (pullback f b) := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  rfl

lemma cupCohom_add_left {p q : ℕ} {X : Type} [TopologicalSpace X]
    (a₁ a₂ : Cohom p X) (b : Cohom q X) :
    cupCohom (a₁ + a₂) b = cupCohom a₁ b + cupCohom a₂ b := by
  induction a₁ using Quotient.inductionOn with | _ a₁ =>
  induction a₂ using Quotient.inductionOn with | _ a₂ =>
  induction b using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  change IsCoboundary (p + q) (cup (a₁.1 + a₂.1) b.1 + (cup a₁.1 b.1 + cup a₂.1 b.1))
  have : cup (a₁.1 + a₂.1) b.1 + (cup a₁.1 b.1 + cup a₂.1 b.1) = 0 := by
    ext x; simp only [cup, Pi.add_apply, Pi.zero_apply]; ring_nf; rw [zmod2_two]; ring
  rw [this]; exact IsCoboundary.zero

lemma cupCohom_add_right {p q : ℕ} {X : Type} [TopologicalSpace X]
    (a : Cohom p X) (b₁ b₂ : Cohom q X) :
    cupCohom a (b₁ + b₂) = cupCohom a b₁ + cupCohom a b₂ := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b₁ using Quotient.inductionOn with | _ b₁ =>
  induction b₂ using Quotient.inductionOn with | _ b₂ =>
  apply Quotient.sound
  change IsCoboundary (p + q) (cup a.1 (b₁.1 + b₂.1) + (cup a.1 b₁.1 + cup a.1 b₂.1))
  have : cup a.1 (b₁.1 + b₂.1) + (cup a.1 b₁.1 + cup a.1 b₂.1) = 0 := by
    ext x; simp only [cup, Pi.add_apply, Pi.zero_apply]; ring_nf; rw [zmod2_two]; ring
  rw [this]; exact IsCoboundary.zero

/- Steenrod cup_1 product in the exact degrees needed for Sq2 : H^3 -> H^5 -/

def cup1_33 {X : Type} (a b : Cochain 3 X) : Cochain 5 X := fun x =>
  a (x ∘ ![0, 3, 4, 5]) * b (x ∘ ![0, 1, 2, 3]) +
  a (x ∘ ![0, 1, 4, 5]) * b (x ∘ ![1, 2, 3, 4]) +
  a (x ∘ ![0, 1, 2, 5]) * b (x ∘ ![2, 3, 4, 5])

def cup1_32 {X : Type} (a : Cochain 3 X) (b : Cochain 2 X) : Cochain 4 X := fun x =>
  a (x ∘ ![0, 2, 3, 4]) * b (x ∘ ![0, 1, 2]) +
  a (x ∘ ![0, 1, 3, 4]) * b (x ∘ ![1, 2, 3]) +
  a (x ∘ ![0, 1, 2, 4]) * b (x ∘ ![2, 3, 4])

def cup1_23 {X : Type} (a : Cochain 2 X) (b : Cochain 3 X) : Cochain 4 X := fun x =>
  a (x ∘ ![0, 3, 4]) * b (x ∘ ![0, 1, 2, 3]) +
  a (x ∘ ![0, 1, 4]) * b (x ∘ ![1, 2, 3, 4])

def cup1_43 {X : Type} (a : Cochain 4 X) (b : Cochain 3 X) : Cochain 6 X := fun x =>
  a (x ∘ ![0, 3, 4, 5, 6]) * b (x ∘ ![0, 1, 2, 3]) +
  a (x ∘ ![0, 1, 4, 5, 6]) * b (x ∘ ![1, 2, 3, 4]) +
  a (x ∘ ![0, 1, 2, 5, 6]) * b (x ∘ ![2, 3, 4, 5]) +
  a (x ∘ ![0, 1, 2, 3, 6]) * b (x ∘ ![3, 4, 5, 6])

def cup1_34 {X : Type} (a : Cochain 3 X) (b : Cochain 4 X) : Cochain 6 X := fun x =>
  a (x ∘ ![0, 4, 5, 6]) * b (x ∘ ![0, 1, 2, 3, 4]) +
  a (x ∘ ![0, 1, 5, 6]) * b (x ∘ ![1, 2, 3, 4, 5]) +
  a (x ∘ ![0, 1, 2, 6]) * b (x ∘ ![2, 3, 4, 5, 6])

def cup1_42 {X : Type} (a : Cochain 4 X) (b : Cochain 2 X) : Cochain 5 X := fun x =>
  a (x ∘ ![0, 2, 3, 4, 5]) * b (x ∘ ![0, 1, 2]) +
  a (x ∘ ![0, 1, 3, 4, 5]) * b (x ∘ ![1, 2, 3]) +
  a (x ∘ ![0, 1, 2, 4, 5]) * b (x ∘ ![2, 3, 4]) +
  a (x ∘ ![0, 1, 2, 3, 5]) * b (x ∘ ![3, 4, 5])

def cup1_24 {X : Type} (a : Cochain 2 X) (b : Cochain 4 X) : Cochain 5 X := fun x =>
  a (x ∘ ![0, 4, 5]) * b (x ∘ ![0, 1, 2, 3, 4]) +
  a (x ∘ ![0, 1, 5]) * b (x ∘ ![1, 2, 3, 4, 5])

lemma LocallyZero.cup1_33_left {X : Type} [TopologicalSpace X] {a : Cochain 3 X}
    (ha : LocallyZero a) (b : Cochain 3 X) : LocallyZero (cup1_33 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := ha
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 4 → Fin 6, a (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_33, h0]

lemma LocallyZero.cup1_33_right {X : Type} [TopologicalSpace X] (a : Cochain 3 X)
    {b : Cochain 3 X} (hb : LocallyZero b) : LocallyZero (cup1_33 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := hb
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 4 → Fin 6, b (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_33, h0]

lemma LocallyZero.cup1_43_left {X : Type} [TopologicalSpace X] {a : Cochain 4 X}
    (ha : LocallyZero a) (b : Cochain 3 X) : LocallyZero (cup1_43 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := ha
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 5 → Fin 7, a (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_43, h0]

lemma LocallyZero.cup1_34_right {X : Type} [TopologicalSpace X] (a : Cochain 3 X)
    {b : Cochain 4 X} (hb : LocallyZero b) : LocallyZero (cup1_34 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := hb
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 5 → Fin 7, b (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_34, h0]

lemma LocallyZero.cup1_42_left {X : Type} [TopologicalSpace X] {a : Cochain 4 X}
    (ha : LocallyZero a) (b : Cochain 2 X) : LocallyZero (cup1_42 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := ha
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 5 → Fin 6, a (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_42, h0]

lemma LocallyZero.cup1_24_right {X : Type} [TopologicalSpace X] (a : Cochain 2 X)
    {b : Cochain 4 X} (hb : LocallyZero b) : LocallyZero (cup1_24 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := hb
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 5 → Fin 6, b (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_24, h0]

lemma LocallyZero.cup1_23_right {X : Type} [TopologicalSpace X] (a : Cochain 2 X)
    {b : Cochain 3 X} (hb : LocallyZero b) : LocallyZero (cup1_23 a b) := by
  obtain ⟨𝒰, ho, hc, hz⟩ := hb
  refine ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => ?_⟩
  have h0 : ∀ f : Fin 4 → Fin 5, b (x ∘ f) = 0 := fun f => hz _ ⟨U, hU, fun j => hx (f j)⟩
  simp [cup1_23, h0]

lemma d_cup1_33 {X : Type} (a b : Cochain 3 X) (x : Fin 7 → X) :
    d (cup1_33 a b) x =
      cup a b x + cup b a x + cup1_43 (d a) b x + cup1_34 a (d b) x := by
  let A (i j k l : Fin 7) : ZMod 2 := a (x ∘ ![i, j, k, l])
  let B (i j k l : Fin 7) : ZMod 2 := b (x ∘ ![i, j, k, l])
  have hL : d (cup1_33 a b) x =
      (A 1 4 5 6 * B 1 2 3 4 + A 1 2 5 6 * B 2 3 4 5 + A 1 2 3 6 * B 3 4 5 6) +
      ((A 0 4 5 6 * B 0 2 3 4 + A 0 2 5 6 * B 2 3 4 5 + A 0 2 3 6 * B 3 4 5 6) +
      ((A 0 4 5 6 * B 0 1 3 4 + A 0 1 5 6 * B 1 3 4 5 + A 0 1 3 6 * B 3 4 5 6) +
      ((A 0 4 5 6 * B 0 1 2 4 + A 0 1 5 6 * B 1 2 4 5 + A 0 1 2 6 * B 2 4 5 6) +
      ((A 0 3 5 6 * B 0 1 2 3 + A 0 1 5 6 * B 1 2 3 5 + A 0 1 2 6 * B 2 3 5 6) +
      ((A 0 3 4 6 * B 0 1 2 3 + A 0 1 4 6 * B 1 2 3 4 + A 0 1 2 6 * B 2 3 4 6) +
       (A 0 3 4 5 * B 0 1 2 3 + A 0 1 4 5 * B 1 2 3 4 + A 0 1 2 5 * B 2 3 4 5)))))) := by
    simp only [d, cup1_33, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide)))
  have hC1 : cup a b x = A 0 1 2 3 * B 3 4 5 6 := by
    simp only [cup, A, B]
    apply congrArg₂ (· * ·) <;> (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide))
  have hC2 : cup b a x = B 0 1 2 3 * A 3 4 5 6 := by
    simp only [cup, A, B]
    apply congrArg₂ (· * ·) <;> (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide))
  have hda : cup1_43 (d a) b x =
      (A 3 4 5 6 + (A 0 4 5 6 + (A 0 3 5 6 + (A 0 3 4 6 + A 0 3 4 5)))) * B 0 1 2 3 +
      (A 1 4 5 6 + (A 0 4 5 6 + (A 0 1 5 6 + (A 0 1 4 6 + A 0 1 4 5)))) * B 1 2 3 4 +
      (A 1 2 5 6 + (A 0 2 5 6 + (A 0 1 5 6 + (A 0 1 2 6 + A 0 1 2 5)))) * B 2 3 4 5 +
      (A 1 2 3 6 + (A 0 2 3 6 + (A 0 1 3 6 + (A 0 1 2 6 + A 0 1 2 3)))) * B 3 4 5 6 := by
    simp only [cup1_43, d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | rfl | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (apply congrArg a; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide) |
      (apply congrArg b; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide))
  have hdb : cup1_34 a (d b) x =
      A 0 4 5 6 * (B 1 2 3 4 + (B 0 2 3 4 + (B 0 1 3 4 + (B 0 1 2 4 + B 0 1 2 3)))) +
      A 0 1 5 6 * (B 2 3 4 5 + (B 1 3 4 5 + (B 1 2 4 5 + (B 1 2 3 5 + B 1 2 3 4)))) +
      A 0 1 2 6 * (B 3 4 5 6 + (B 2 4 5 6 + (B 2 3 5 6 + (B 2 3 4 6 + B 2 3 4 5)))) := by
    simp only [cup1_34, d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | rfl | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (apply congrArg a; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide) |
      (apply congrArg b; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide))
  rw [hL, hC1, hC2, hda, hdb]
  ring_nf
  simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add]

lemma d_cup1_32 {X : Type} (a : Cochain 3 X) (b : Cochain 2 X) (x : Fin 6 → X) :
    d (cup1_32 a b) x =
      cup a b x + cup b a (fun i => x ⟨i.1, by omega⟩) +
      cup1_42 (d a) b x + cup1_33 a (d b) x := by
  let A (i j k l : Fin 6) : ZMod 2 := a (x ∘ ![i, j, k, l])
  let B (i j k : Fin 6) : ZMod 2 := b (x ∘ ![i, j, k])
  have hL : d (cup1_32 a b) x =
      (A 1 3 4 5 * B 1 2 3 + A 1 2 4 5 * B 2 3 4 + A 1 2 3 5 * B 3 4 5) +
      ((A 0 3 4 5 * B 0 2 3 + A 0 2 4 5 * B 2 3 4 + A 0 2 3 5 * B 3 4 5) +
      ((A 0 3 4 5 * B 0 1 3 + A 0 1 4 5 * B 1 3 4 + A 0 1 3 5 * B 3 4 5) +
      ((A 0 2 4 5 * B 0 1 2 + A 0 1 4 5 * B 1 2 4 + A 0 1 2 5 * B 2 4 5) +
      ((A 0 2 3 5 * B 0 1 2 + A 0 1 3 5 * B 1 2 3 + A 0 1 2 5 * B 2 3 5) +
       (A 0 2 3 4 * B 0 1 2 + A 0 1 3 4 * B 1 2 3 + A 0 1 2 4 * B 2 3 4))))) := by
    simp only [d, cup1_32, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide)))
  have hC1 : cup a b x = A 0 1 2 3 * B 3 4 5 := by
    simp only [cup, A, B]
    apply congrArg₂ (· * ·) <;> (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide))
  have hC2 : cup b a (fun i => x ⟨i.1, by omega⟩) = B 0 1 2 * A 2 3 4 5 := by
    simp only [cup, A, B]
    apply congrArg₂ (· * ·) <;> (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide))
  have hda : cup1_42 (d a) b x =
      (A 2 3 4 5 + (A 0 3 4 5 + (A 0 2 4 5 + (A 0 2 3 5 + A 0 2 3 4)))) * B 0 1 2 +
      (A 1 3 4 5 + (A 0 3 4 5 + (A 0 1 4 5 + (A 0 1 3 5 + A 0 1 3 4)))) * B 1 2 3 +
      (A 1 2 4 5 + (A 0 2 4 5 + (A 0 1 4 5 + (A 0 1 2 5 + A 0 1 2 4)))) * B 2 3 4 +
      (A 1 2 3 5 + (A 0 2 3 5 + (A 0 1 3 5 + (A 0 1 2 5 + A 0 1 2 3)))) * B 3 4 5 := by
    simp only [cup1_42, d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | rfl | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (apply congrArg a; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide) |
      (apply congrArg b; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide))
  have hdb : cup1_33 a (d b) x =
      A 0 3 4 5 * (B 1 2 3 + (B 0 2 3 + (B 0 1 3 + B 0 1 2))) +
      A 0 1 4 5 * (B 2 3 4 + (B 1 3 4 + (B 1 2 4 + B 1 2 3))) +
      A 0 1 2 5 * (B 3 4 5 + (B 2 4 5 + (B 2 3 5 + B 2 3 4))) := by
    simp only [cup1_33, d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | rfl | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (apply congrArg a; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide) |
      (apply congrArg b; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide))
  rw [hL, hC1, hC2, hda, hdb]
  ring_nf
  simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add]

lemma d_cup1_23 {X : Type} (a : Cochain 2 X) (b : Cochain 3 X) (x : Fin 6 → X) :
    d (cup1_23 a b) x =
      cup a b x + cup b a (fun i => x ⟨i.1, by omega⟩) +
      cup1_33 (d a) b x + cup1_24 a (d b) x := by
  let A (i j k : Fin 6) : ZMod 2 := a (x ∘ ![i, j, k])
  let B (i j k l : Fin 6) : ZMod 2 := b (x ∘ ![i, j, k, l])
  have hL : d (cup1_23 a b) x =
      (A 1 4 5 * B 1 2 3 4 + A 1 2 5 * B 2 3 4 5) +
      ((A 0 4 5 * B 0 2 3 4 + A 0 2 5 * B 2 3 4 5) +
      ((A 0 4 5 * B 0 1 3 4 + A 0 1 5 * B 1 3 4 5) +
      ((A 0 4 5 * B 0 1 2 4 + A 0 1 5 * B 1 2 4 5) +
      ((A 0 3 5 * B 0 1 2 3 + A 0 1 5 * B 1 2 3 5) +
       (A 0 3 4 * B 0 1 2 3 + A 0 1 4 * B 1 2 3 4))))) := by
    simp only [d, cup1_23, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide)))
  have hC1 : cup a b x = A 0 1 2 * B 2 3 4 5 := by
    simp only [cup, A, B]
    apply congrArg₂ (· * ·) <;> (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide))
  have hC2 : cup b a (fun i => x ⟨i.1, by omega⟩) = B 0 1 2 3 * A 3 4 5 := by
    simp only [cup, A, B]
    apply congrArg₂ (· * ·) <;> (congr 1; funext i; exact congrArg x (by fin_cases i <;> decide))
  have hda : cup1_33 (d a) b x =
      (A 3 4 5 + (A 0 4 5 + (A 0 3 5 + A 0 3 4))) * B 0 1 2 3 +
      (A 1 4 5 + (A 0 4 5 + (A 0 1 5 + A 0 1 4))) * B 1 2 3 4 +
      (A 1 2 5 + (A 0 2 5 + (A 0 1 5 + A 0 1 2))) * B 2 3 4 5 := by
    simp only [cup1_33, d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | rfl | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (apply congrArg a; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide) |
      (apply congrArg b; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide))
  have hdb : cup1_24 a (d b) x =
      A 0 4 5 * (B 1 2 3 4 + (B 0 2 3 4 + (B 0 1 3 4 + (B 0 1 2 4 + B 0 1 2 3)))) +
      A 0 1 5 * (B 2 3 4 5 + (B 1 3 4 5 + (B 1 2 4 5 + (B 1 2 3 5 + B 1 2 3 4)))) := by
    simp only [cup1_24, d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A, B]
    repeat (first | rfl | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·) |
      (apply congrArg a; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide) |
      (apply congrArg b; funext i; simp only [Function.comp_apply]; apply congrArg x; fin_cases i <;> decide))
  rw [hL, hC1, hC2, hda, hdb]
  ring_nf
  simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add]

lemma cup1_33_d_self {X : Type} (z : Cochain 2 X) :
    cup1_33 (d z) (d z) = d (cup1_23 z (d z) + cup z z) := by
  ext x
  rw [d_add, Pi.add_apply, d_cup1_23, d_cup, d_comp_d]
  have h0 : cup1_24 z (0 : Cochain 4 X) x = 0 := by simp [cup1_24]
  rw [h0]
  simp only [cup, Pi.add_apply]
  ring_nf
  simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add]

def Sq2 {X : Type} [TopologicalSpace X] : Cohom 3 X → Cohom 5 X :=
  Quotient.lift
    (fun a => mkCohom (cup1_33 a.1 a.1) (by
      rw [IsCocycle]
      have heq : d (cup1_33 a.1 a.1) = cup1_43 (d a.1) a.1 + cup1_34 a.1 (d a.1) := by
        ext x
        rw [d_cup1_33, Pi.add_apply]
        have := zmod2_add_self (cup a.1 a.1 x)
        calc cup a.1 a.1 x + cup a.1 a.1 x + cup1_43 (d a.1) a.1 x + cup1_34 a.1 (d a.1) x
            = 0 + cup1_43 (d a.1) a.1 x + cup1_34 a.1 (d a.1) x := by rw [this]
          _ = cup1_43 (d a.1) a.1 x + cup1_34 a.1 (d a.1) x := by ring
      rw [heq]
      exact (a.2.cup1_43_left a.1).add (a.2.cup1_34_right a.1)))
    (fun a b hab => by
      apply Quotient.sound
      change IsCoboundary 5 (cup1_33 a.1 a.1 + cup1_33 b.1 b.1)
      obtain ⟨z, hz⟩ := hab
      let e : Cochain 3 X := a.1 + b.1 + d z
      have ha_eq : a.1 = b.1 + d z + e := by
        ext x; simp only [e, Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
      refine ⟨cup1_32 b.1 z + cup1_23 z b.1 + cup1_23 z (d z) + cup z z, ?_⟩
      have hgoal : (cup1_33 a.1 a.1 + cup1_33 b.1 b.1) +
          d (cup1_32 b.1 z + cup1_23 z b.1 + cup1_23 z (d z) + cup z z) =
          (cup1_42 (d b.1) z + cup1_24 z (d b.1)) +
          (cup1_33 e b.1 + cup1_33 b.1 e + cup1_33 e (d z) + cup1_33 (d z) e + cup1_33 e e) := by
        ext x
        have h32 := d_cup1_32 b.1 z x
        have h23 := d_cup1_23 z b.1 x
        have hdd := congrFun (cup1_33_d_self z) x
        have hdd' : d (cup1_23 z (d z)) x + d (cup z z) x = cup1_33 (d z) (d z) x := by
          rw [d_add, Pi.add_apply] at hdd; exact hdd.symm
        have hcb : cup b.1 z (fun i : Fin 6 => x ⟨i.1, i.isLt⟩) = cup b.1 z x := rfl
        have hcz : cup z b.1 (fun i : Fin 6 => x ⟨i.1, i.isLt⟩) = cup z b.1 x := rfl
        rw [hcz] at h32
        rw [hcb] at h23
        simp only [d_add, Pi.add_apply]
        have hstep : d (cup1_32 b.1 z) x + d (cup1_23 z b.1) x + d (cup1_23 z (d z)) x + d (cup z z) x =
            d (cup1_32 b.1 z) x + d (cup1_23 z b.1) x + (d (cup1_23 z (d z)) x + d (cup z z) x) := by ring
        rw [hstep, h32, h23, hdd', ha_eq]
        simp only [cup1_33, Pi.add_apply]
        ring_nf
        simp only [zmod2_two, mul_zero, add_zero, zero_add]
      rw [hgoal]
      refine LocallyZero.add ?_ ?_
      · exact (b.2.cup1_42_left z).add (b.2.cup1_24_right z)
      · exact ((((hz.cup1_33_left b.1).add (hz.cup1_33_right b.1)).add
          (hz.cup1_33_left (d z))).add (hz.cup1_33_right (d z))).add (hz.cup1_33_left e))

lemma pullback_Sq2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (a : Cohom 3 Y) :
    pullback f (Sq2 a) = Sq2 (pullback f a) := by
  induction a using Quotient.inductionOn with | _ a =>
  rfl

lemma Sq2_zero {X : Type} [TopologicalSpace X] : Sq2 (0 : Cohom 3 X) = 0 := by
  apply Quotient.sound
  change IsCoboundary 5 (cup1_33 (0 : Cochain 3 X) 0 + 0)
  have : cup1_33 (0 : Cochain 3 X) 0 + 0 = 0 := by ext x; simp [cup1_33]
  rw [this]; exact IsCoboundary.zero

/-
  Part 3: Compact Homotopy Invariance
-/

def prismStep {n : ℕ} {X Y : Type} (H : I × X → Y) (t₀ t₁ : I)
    (c : Cochain (n + 1) Y) : Cochain n X := fun x =>
  ∑ j : Fin (n + 1), c (fun i : Fin (n + 2) =>
    if i.1 ≤ j.1 then H (t₀, x ⟨min i.1 n, by omega⟩)
    else H (t₁, x ⟨i.1 - 1, by omega⟩))

lemma d_prismStep {n : ℕ} {X Y : Type} (H : I × X → Y) (t₀ t₁ : I)
    (c : Cochain (n + 1) Y) :
    d (prismStep H t₀ t₁ c) + prismStep H t₀ t₁ (d c) =
      pullbackCochain (fun x => H (t₀, x)) c + pullbackCochain (fun x => H (t₁, x)) c := by
  ext x
  simp only [Pi.add_apply, d, prismStep, pullbackCochain, Function.comp_apply]
  let P (j : Fin (n + 2)) : Fin (n + 3) → Y := fun i =>
    if i.1 ≤ j.1 then H (t₀, x ⟨min i.1 (n + 1), by omega⟩)
    else H (t₁, x ⟨i.1 - 1, by omega⟩)
  have htele : ∀ f : Fin (n + 3) → ZMod 2,
      ∑ j : Fin (n + 2), (f j.castSucc + f j.succ) = f 0 + f (Fin.last (n + 2)) := by
    intro f
    have h1 : ∑ j : Fin (n + 2), (f j.castSucc + f j.succ) =
        (∑ j : Fin (n + 2), f j.castSucc) + (∑ j : Fin (n + 2), f j.succ) :=
      Finset.sum_add_distrib
    rw [h1]
    have hA : ∑ j : Fin (n + 3), f j = f 0 + ∑ j : Fin (n + 2), f j.succ := Fin.sum_univ_succ f
    have hB : ∑ j : Fin (n + 3), f j = (∑ j : Fin (n + 2), f j.castSucc) + f (Fin.last (n + 2)) :=
      Fin.sum_univ_castSucc f
    have hC : (∑ j : Fin (n + 2), f j.castSucc) + f (Fin.last (n + 2)) =
        f 0 + ∑ j : Fin (n + 2), f j.succ := hB.symm.trans hA
    calc (∑ j : Fin (n + 2), f j.castSucc) + (∑ j : Fin (n + 2), f j.succ)
        = (∑ j : Fin (n + 2), f j.castSucc) + (f (Fin.last (n + 2)) + f (Fin.last (n + 2))) +
          (∑ j : Fin (n + 2), f j.succ) := by rw [zmod2_add_self, add_zero]
      _ = ((∑ j : Fin (n + 2), f j.castSucc) + f (Fin.last (n + 2))) +
          (∑ j : Fin (n + 2), f j.succ) + f (Fin.last (n + 2)) := by ring
      _ = (f 0 + ∑ j : Fin (n + 2), f j.succ) + (∑ j : Fin (n + 2), f j.succ) +
          f (Fin.last (n + 2)) := by rw [hC]
      _ = f 0 + ((∑ j : Fin (n + 2), f j.succ) + (∑ j : Fin (n + 2), f j.succ)) +
          f (Fin.last (n + 2)) := by ring
      _ = f 0 + f (Fin.last (n + 2)) := by rw [zmod2_add_self, add_zero]
  let g (m : Fin (n + 3)) : Fin (n + 2) → Y := fun i =>
    if i.1 < m.1 then H (t₀, x i) else H (t₁, x i)
  have hg0 : g 0 = fun i => H (t₁, x i) := by
    funext i; simp [g]
  have hglast : g (Fin.last (n + 2)) = fun i => H (t₀, x i) := by
    funext i; simp [g, i.isLt]
  have hval_sa : ∀ {k : ℕ} (p : Fin (k + 1)) (q : Fin k),
      (p.succAbove q).val = if q.val < p.val then q.val else q.val + 1 := by
    intro k p q
    by_cases h : q.val < p.val
    · rw [if_pos h, Fin.succAbove_of_castSucc_lt p q (by simpa [Fin.lt_def] using h)]; simp
    · rw [if_neg h, Fin.succAbove_of_le_castSucc p q (by simpa [Fin.le_def] using le_of_not_gt h)]; simp
  have hP_castSucc (j : Fin (n + 2)) : P j ∘ j.castSucc.succAbove = g j.castSucc := by
    funext i
    simp only [Function.comp_apply, P, g, hval_sa, Fin.val_castSucc]
    have hi : i.val < n + 2 := i.isLt
    split_ifs <;> first | omega | (congr 3; try (apply Fin.ext; simp; try omega))
  have hP_succ (j : Fin (n + 2)) : P j ∘ j.succ.succAbove = g j.succ := by
    funext i
    simp only [Function.comp_apply, P, g, hval_sa, Fin.val_succ]
    have hi : i.val < n + 2 := i.isLt
    split_ifs <;> first | omega | (congr 3; try (apply Fin.ext; simp; try omega))
  have hinner (j : Fin (n + 2)) :
      ∑ k : Fin (n + 3), c (P j ∘ k.succAbove) =
      (c (g j.castSucc) + c (g j.succ)) +
      ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ, c (P j ∘ k.succAbove) := by
    have hne : j.succ ≠ j.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j.succ⟩)]
    rw [hP_castSucc, hP_succ]
    exact (add_assoc _ _ _).symm
  have hsum2 : ∑ j : Fin (n + 2), ∑ k : Fin (n + 3), c (P j ∘ k.succAbove) =
      (c (fun i => H (t₀, x i)) + c (fun i => H (t₁, x i))) +
      ∑ j : Fin (n + 2), ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        c (P j ∘ k.succAbove) := by
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, htele (fun m => c (g m)), hg0, hglast, add_comm (c (fun i => H (t₁, x i)))]
  have hmatch :
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
        c (fun k : Fin (n + 2) =>
          if k.1 ≤ j.1 then H (t₀, (x ∘ i.succAbove) ⟨min k.1 n, by omega⟩)
          else H (t₁, (x ∘ i.succAbove) ⟨k.1 - 1, by omega⟩)) =
      ∑ j : Fin (n + 2), ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        c (P j ∘ k.succAbove) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ _ : Fin (n + 2), Fin (n + 1)) _ =>
        if h : p.2.castSucc < p.1 then ⟨p.2.castSucc, p.1.succ⟩
        else ⟨p.2.succ, p.1.castSucc⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ _
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
      by_cases h : j.castSucc < i
      · simp only [dif_pos h]
        have hij : j.val < i.val := h
        exact ⟨by intro heq; have := congrArg Fin.val heq; simp at this; omega,
               by intro heq; have := congrArg Fin.val heq; simp at this; omega, trivial⟩
      · simp only [dif_neg h]
        have hle : i.val ≤ j.val := le_of_not_gt h
        exact ⟨by intro heq; have := congrArg Fin.val heq; simp at this; omega,
               by intro heq; have := congrArg Fin.val heq; simp at this; omega, trivial⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      by_cases h1 : j₁.castSucc < i₁ <;> by_cases h2 : j₂.castSucc < i₂
      · simp only [dif_pos h1, dif_pos h2, Sigma.mk.inj_iff] at heq
        have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val heq.1)
        have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val (eq_of_heq heq.2); simp at this; omega)
        subst hi; subst hj; rfl
      · simp only [dif_pos h1, dif_neg h2, Sigma.mk.inj_iff] at heq
        have h1' : j₁.val < i₁.val := h1
        have h2' : i₂.val ≤ j₂.val := le_of_not_gt h2
        have e1 := congrArg Fin.val heq.1
        have e2 := congrArg Fin.val (eq_of_heq heq.2)
        simp at e1 e2; omega
      · simp only [dif_neg h1, dif_pos h2, Sigma.mk.inj_iff] at heq
        have h1' : i₁.val ≤ j₁.val := le_of_not_gt h1
        have h2' : j₂.val < i₂.val := h2
        have e1 := congrArg Fin.val heq.1
        have e2 := congrArg Fin.val (eq_of_heq heq.2)
        simp at e1 e2; omega
      · simp only [dif_neg h1, dif_neg h2, Sigma.mk.inj_iff] at heq
        have hj : j₁ = j₂ := Fin.ext (by have := congrArg Fin.val heq.1; simp at this; omega)
        have hi : i₁ = i₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq heq.2))
        subst hi; subst hj; rfl
    · rintro ⟨j, k⟩ hjk
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hjk
      have hkne1 : k.val ≠ j.val + 1 := fun h => hjk.1 (Fin.ext (by simp [h]))
      have hkne0 : k.val ≠ j.val := fun h => hjk.2.1 (Fin.ext (by simp [h]))
      have hklt : k.val < n + 3 := k.isLt
      have hjlt : j.val < n + 2 := j.isLt
      by_cases hlt : j.val < k.val
      · have hlt2 : j.val + 1 < k.val := by omega
        let i : Fin (n + 2) := ⟨k.val - 1, by omega⟩
        let j' : Fin (n + 1) := ⟨j.val, by omega⟩
        refine ⟨⟨i, j'⟩, Finset.mem_univ _, ?_⟩
        have hcnd : j'.castSucc < i := by simp only [Fin.lt_def, Fin.val_castSucc, i, j']; omega
        simp only [dif_pos hcnd]
        refine Sigma.ext (Fin.ext (by simp [j'])) (heq_of_eq (Fin.ext (by simp [i]; omega)))
      · have hgt : k.val < j.val := by omega
        let i : Fin (n + 2) := ⟨k.val, by omega⟩
        let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
        refine ⟨⟨i, j'⟩, Finset.mem_univ _, ?_⟩
        have hcnd : ¬ j'.castSucc < i := by simp only [Fin.lt_def, Fin.val_castSucc, i, j']; omega
        simp only [dif_neg hcnd]
        refine Sigma.ext (Fin.ext (by simp [j']; omega)) (heq_of_eq (Fin.ext (by simp [i])))
    · rintro ⟨i, j⟩ _
      congr 1; funext m
      have hm : m.val < n + 2 := m.isLt
      have hj : j.val < n + 1 := j.isLt
      have hi : i.val < n + 2 := i.isLt
      by_cases h : j.castSucc < i
      · simp only [dif_pos h, P, Function.comp_apply, hval_sa, Fin.val_castSucc, Fin.val_succ]
        have hij : j.val < i.val := h
        split_ifs <;> first | omega | (congr 3; apply Fin.ext; simp [hval_sa]; first | omega | (split_ifs <;> omega))
      · simp only [dif_neg h, P, Function.comp_apply, hval_sa, Fin.val_castSucc, Fin.val_succ]
        have hle : i.val ≤ j.val := le_of_not_gt h
        split_ifs <;> first | omega | (congr 3; apply Fin.ext; simp [hval_sa]; first | omega | (split_ifs <;> omega))
  change (∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
        c (fun k : Fin (n + 2) =>
          if k.1 ≤ j.1 then H (t₀, (x ∘ i.succAbove) ⟨min k.1 n, by omega⟩)
          else H (t₁, (x ∘ i.succAbove) ⟨k.1 - 1, by omega⟩))) +
      (∑ j : Fin (n + 2), ∑ k : Fin (n + 3), c (P j ∘ k.succAbove)) =
      c (fun i => H (t₀, x i)) + c (fun i => H (t₁, x i))
  rw [hsum2, hmatch]
  have hz := zmod2_add_self (∑ j : Fin (n + 2),
    ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ, c (P j ∘ k.succAbove))
  calc _ = (c (fun i => H (t₀, x i)) + c (fun i => H (t₁, x i))) +
      ((∑ j : Fin (n + 2), ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ,
          c (P j ∘ k.succAbove)) +
       (∑ j : Fin (n + 2), ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ,
          c (P j ∘ k.succAbove))) := by ring
    _ = c (fun i => H (t₀, x i)) + c (fun i => H (t₁, x i)) := by rw [hz, add_zero]

lemma compact_tube_subdivision {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] (H : C(I × X, Y))
    (𝒱 : Set (Set Y)) (hVo : ∀ V ∈ 𝒱, IsOpen V) (hVcov : ⋃₀ 𝒱 = Set.univ) :
    ∃ (N : ℕ) (_ : 0 < N) (𝒲 : Set (Set X)),
      (∀ W ∈ 𝒲, IsOpen W) ∧ ⋃₀ 𝒲 = Set.univ ∧
      ∀ k : Fin N, ∀ W ∈ 𝒲, ∃ V ∈ 𝒱,
        ∀ (t : I) (x : X),
          (k.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / N →
          x ∈ W → H (t, x) ∈ V := by
  have hpt : ∀ (x : X), ∃ (W : Set X) (N : ℕ), IsOpen W ∧ x ∈ W ∧ 0 < N ∧
      ∀ k : Fin N, ∃ V ∈ 𝒱, ∀ (t : I) (y : X),
        (k.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / N →
        y ∈ W → H (t, y) ∈ V := by
    intro x
    have hcover : ∀ t : I, ∃ (U : Set I) (W : Set X) (V : Set Y),
        IsOpen U ∧ t ∈ U ∧ IsOpen W ∧ x ∈ W ∧ V ∈ 𝒱 ∧
        ∀ t' ∈ U, ∀ y ∈ W, H (t', y) ∈ V := by
      intro t
      have hmem : H (t, x) ∈ ⋃₀ 𝒱 := by rw [hVcov]; trivial
      obtain ⟨V, hV, hHV⟩ := Set.mem_sUnion.mp hmem
      have hopen : IsOpen (H ⁻¹' V) := (hVo V hV).preimage H.continuous
      rw [isOpen_prod_iff] at hopen
      obtain ⟨U, W, hUo, hWo, htU, hxW, hsub⟩ := hopen t x hHV
      exact ⟨U, W, V, hUo, htU, hWo, hxW, hV, fun t' ht' y hy => hsub ⟨ht', hy⟩⟩
    choose U W V hUo htU hWo hxW hVV hsub using hcover
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo (fun t _ => Set.mem_iUnion.mpr ⟨t, htU t⟩)
    let Wx : Set X := ⋂ t ∈ s, W t
    have hWxo : IsOpen Wx := isOpen_biInter_finset fun t _ => hWo t
    have hxWx : x ∈ Wx := Set.mem_iInter₂.mpr fun t _ => hxW t
    have hleb : ∃ δ : ℝ, 0 < δ ∧ ∀ a : I, ∃ t ∈ s, Metric.ball a δ ⊆ U t := by
      obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
        (isCompact_univ (X := I))
        (c := fun t : {t // t ∈ s} => U t.1)
        (fun t => hUo t.1)
        (by
          intro a _
          have ha : a ∈ ⋃ t ∈ s, U t := hs (Set.mem_univ a)
          obtain ⟨t, ht, hat⟩ := Set.mem_iUnion₂.mp ha
          exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hat⟩)
      exact ⟨δ, hδ, fun a => by
        obtain ⟨⟨t, ht⟩, hsub'⟩ := hball a (Set.mem_univ a)
        exact ⟨t, ht, hsub'⟩⟩
    obtain ⟨δ, hδ, hball⟩ := hleb
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : 0 < N := by
      by_contra h
      have h0 : N = 0 := by omega
      subst h0
      have : (0 : ℝ) < 1 / δ := by positivity
      linarith
    refine ⟨Wx, N, hWxo, hxWx, hNpos, fun k => ?_⟩
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let a_val : ℝ := (k.1 : ℝ) / N
    have ha0 : 0 ≤ a_val := by positivity
    have ha1 : a_val ≤ 1 := by
      rw [div_le_one hNreal]
      exact Nat.cast_le.mpr (le_of_lt k.isLt)
    let a : I := ⟨a_val, ha0, ha1⟩
    obtain ⟨t, hts, hsub_ball⟩ := hball a
    refine ⟨V t, hVV t, fun t' y hlo hhi hy => ?_⟩
    apply hsub t t' _ y (Set.mem_iInter₂.mp hy t hts)
    apply hsub_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hstep : ((k.1 + 1 : ℕ) : ℝ) / N - (k.1 : ℝ) / N = 1 / N := by
      push_cast; ring
    have h1N : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNreal]
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    rw [abs_lt]
    constructor <;> linarith
  choose Wx Nx hWxo hxWx hNxpos hNxprop using hpt
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover Wx hWxo (fun x _ => Set.mem_iUnion.mpr ⟨x, hxWx x⟩)
  let N : ℕ := ∏ x ∈ S, Nx x
  have hNpos : 0 < N := Finset.prod_pos fun x _ => hNxpos x
  refine ⟨N, hNpos, (fun x => Wx x) '' (S : Set X), ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact hWxo x
  · ext p; simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe, Set.mem_univ, iff_true]
    have hp : p ∈ ⋃ x ∈ S, Wx x := hS (Set.mem_univ p)
    obtain ⟨x, hxS, hpx⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨Wx x, ⟨x, hxS, rfl⟩, hpx⟩
  · rintro k _ ⟨x, hxS, rfl⟩
    have hdvd : Nx x ∣ N := Finset.dvd_prod_of_mem Nx hxS
    obtain ⟨m, hm⟩ := hdvd
    have hmpos : 0 < m := by
      by_contra h; have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    let k' : Fin (Nx x) := ⟨k.1 / m, by
      rw [Nat.div_lt_iff_lt_mul hmpos, ← hm]
      exact k.isLt⟩
    obtain ⟨V, hVV, hVprop⟩ := hNxprop x k'
    refine ⟨V, hVV, fun t y hlo hhi hy => hVprop t y ?_ ?_ hy⟩
    · have h1 : (k'.1 * m : ℕ) ≤ k.1 := Nat.div_mul_le_self k.1 m
      have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hNxreal : (0 : ℝ) < Nx x := Nat.cast_pos.mpr (hNxpos x)
      have hmreal : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
      have hcast : (N : ℝ) = (Nx x : ℝ) * (m : ℝ) := by exact_mod_cast hm
      have hle : (k'.1 : ℝ) / Nx x ≤ (k.1 : ℝ) / N := by
        rw [hcast, div_le_div_iff₀ hNxreal (mul_pos hNxreal hmreal)]
        have : (k'.1 : ℝ) * (m : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast h1
        nlinarith
      linarith
    · have hk' : k'.1 = k.1 / m := rfl
      have h1 : k.1 + 1 ≤ (k'.1 + 1) * m := by
        have hlt := Nat.lt_div_mul_add (a := k.1) hmpos
        rw [← hk'] at hlt
        have hstep : k'.1 * m + m = (k'.1 + 1) * m := by ring
        omega
      have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hNxreal : (0 : ℝ) < Nx x := Nat.cast_pos.mpr (hNxpos x)
      have hmreal : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
      have hcast : (N : ℝ) = (Nx x : ℝ) * (m : ℝ) := by exact_mod_cast hm
      have hle : ((k.1 + 1 : ℕ) : ℝ) / N ≤ ((k'.1 + 1 : ℕ) : ℝ) / Nx x := by
        rw [hcast, div_le_div_iff₀ (mul_pos hNxreal hmreal) hNxreal]
        have : ((k.1 + 1 : ℕ) : ℝ) ≤ ((k'.1 + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast h1
        nlinarith
      linarith

lemma pullback_eq_of_homotopic {n : ℕ} {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (hfg : ContinuousMap.Homotopic f g) :
    pullback (n := n) f = pullback (n := n) g := by
  ext a
  induction a using Quotient.inductionOn with | _ a =>
  obtain ⟨H⟩ := hfg
  let Hmap : C(I × X, Y) := H.toContinuousMap
  obtain ⟨𝒱, hVo, hVcov, hVz⟩ := a.2
  obtain ⟨N, hNpos, 𝒲, hWo, hWcov, hWprop⟩ := compact_tube_subdivision Hmap 𝒱 hVo hVcov
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let pt (k : ℕ) (hk : k ≤ N) : I :=
    ⟨(k : ℝ) / N, by positivity, by rw [div_le_one hNreal]; exact Nat.cast_le.mpr hk⟩
  have hpt0 : pt 0 (Nat.zero_le N) = 0 := Subtype.ext (by simp [pt])
  have hptN : pt N (le_refl N) = 1 := Subtype.ext (by simp [pt, div_self hNreal.ne'])
  have hstep_eq : ∀ (k : Fin N),
      IsCoboundary n (pullbackCochain (fun x => Hmap (pt k.1 (le_of_lt k.isLt), x)) a.1 +
        pullbackCochain (fun x => Hmap (pt (k.1 + 1) k.isLt, x)) a.1) := by
    intro k
    cases n with
    | zero =>
      refine ⟨𝒲, hWo, hWcov, ?_⟩
      rintro x ⟨W, hW, hx⟩
      obtain ⟨V, hVV, hVsub⟩ := hWprop k W hW
      have h0V : Hmap (pt k.1 (le_of_lt k.isLt), x 0) ∈ V :=
        hVsub (pt k.1 (le_of_lt k.isLt)) (x 0) (le_refl _) (by
          simp only [pt]; gcongr; exact_mod_cast Nat.le_succ k.1) (hx 0)
      have h1V : Hmap (pt (k.1 + 1) k.isLt, x 0) ∈ V :=
        hVsub (pt (k.1 + 1) k.isLt) (x 0) (by
          simp only [pt]; gcongr; exact_mod_cast Nat.le_succ k.1) (le_refl _) (hx 0)
      have hda := hVz ![Hmap (pt k.1 (le_of_lt k.isLt), x 0), Hmap (pt (k.1 + 1) k.isLt, x 0)]
        ⟨V, hVV, fun j => by fin_cases j <;> assumption⟩
      simp only [d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hda
      have e0 : (![Hmap (pt k.1 (le_of_lt k.isLt), x 0), Hmap (pt (k.1 + 1) k.isLt, x 0)] ∘
          (0 : Fin 2).succAbove) = fun _ => Hmap (pt (k.1 + 1) k.isLt, x 0) := by
        funext i; fin_cases i; rfl
      have e1 : (![Hmap (pt k.1 (le_of_lt k.isLt), x 0), Hmap (pt (k.1 + 1) k.isLt, x 0)] ∘
          (Fin.succ (0 : Fin 1)).succAbove) = fun _ => Hmap (pt k.1 (le_of_lt k.isLt), x 0) := by
        funext i; fin_cases i; rfl
      rw [e0, e1] at hda
      have hx0 : (fun _ : Fin 1 => Hmap (pt k.1 (le_of_lt k.isLt), x 0)) =
          (fun j : Fin 1 => Hmap (pt k.1 (le_of_lt k.isLt), x j)) := by
        funext j; fin_cases j; rfl
      have hx1 : (fun _ : Fin 1 => Hmap (pt (k.1 + 1) k.isLt, x 0)) =
          (fun j : Fin 1 => Hmap (pt (k.1 + 1) k.isLt, x j)) := by
        funext j; fin_cases j; rfl
      change a.1 (fun j => Hmap (pt k.1 (le_of_lt k.isLt), x j)) +
        a.1 (fun j => Hmap (pt (k.1 + 1) k.isLt, x j)) = 0
      rw [← hx0, ← hx1, add_comm]
      exact hda
    | succ m =>
      let t₀ := pt k.1 (le_of_lt k.isLt)
      let t₁ := pt (k.1 + 1) k.isLt
      refine ⟨prismStep Hmap t₀ t₁ a.1, ?_⟩
      have hid := d_prismStep Hmap t₀ t₁ a.1
      have hrearr : (pullbackCochain (fun x => Hmap (t₀, x)) a.1 +
          pullbackCochain (fun x => Hmap (t₁, x)) a.1) + d (prismStep Hmap t₀ t₁ a.1) =
          prismStep Hmap t₀ t₁ (d a.1) := by
        ext x
        have hx := congrFun hid x
        simp only [Pi.add_apply] at hx ⊢
        rw [← hx]
        have := zmod2_add_self (d (prismStep Hmap t₀ t₁ a.1) x)
        calc d (prismStep Hmap t₀ t₁ a.1) x + prismStep Hmap t₀ t₁ (d a.1) x +
              d (prismStep Hmap t₀ t₁ a.1) x
            = (d (prismStep Hmap t₀ t₁ a.1) x + d (prismStep Hmap t₀ t₁ a.1) x) +
              prismStep Hmap t₀ t₁ (d a.1) x := by ring
          _ = prismStep Hmap t₀ t₁ (d a.1) x := by rw [this, zero_add]
      rw [hrearr]
      refine ⟨𝒲, hWo, hWcov, ?_⟩
      rintro x ⟨W, hW, hx⟩
      obtain ⟨V, hVV, hVsub⟩ := hWprop k W hW
      simp only [prismStep]
      apply Finset.sum_eq_zero
      intro j _
      apply hVz
      refine ⟨V, hVV, fun i => ?_⟩
      split_ifs with hi
      · exact hVsub t₀ (x ⟨min i.1 (m + 1), by omega⟩) (le_refl _) (by
          simp only [t₀, pt]; gcongr; exact_mod_cast Nat.le_succ k.1) (hx _)
      · exact hVsub t₁ (x ⟨i.1 - 1, by omega⟩) (by
          simp only [t₁, pt]; gcongr; exact_mod_cast Nat.le_succ k.1) (le_refl _) (hx _)
  have htele : ∀ (m : ℕ) (hm : m ≤ N),
      IsCoboundary n (pullbackCochain (fun x => Hmap (pt 0 (Nat.zero_le N), x)) a.1 +
        pullbackCochain (fun x => Hmap (pt m hm, x)) a.1) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [cochain_add_self]; exact IsCoboundary.zero
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hstep_eq ⟨m, hm⟩
      have heq : pullbackCochain (fun x => Hmap (pt 0 (Nat.zero_le N), x)) a.1 +
          pullbackCochain (fun x => Hmap (pt (m + 1) hm, x)) a.1 =
          (pullbackCochain (fun x => Hmap (pt 0 (Nat.zero_le N), x)) a.1 +
            pullbackCochain (fun x => Hmap (pt m (Nat.le_of_succ_le hm), x)) a.1) +
          (pullbackCochain (fun x => Hmap (pt m (Nat.le_of_succ_le hm), x)) a.1 +
            pullbackCochain (fun x => Hmap (pt (m + 1) hm, x)) a.1) := by
        ext x; simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
      rw [heq]
      exact IsCoboundary.add h1 h2
  apply Quotient.sound
  change IsCoboundary n (pullbackCochain f a.1 + pullbackCochain g a.1)
  have hf : pullbackCochain f a.1 = pullbackCochain (fun x => Hmap (pt 0 (Nat.zero_le N), x)) a.1 := by
    ext x; simp only [pullbackCochain]; apply congrArg a.1; funext i
    simp only [Function.comp_apply, hpt0]; exact (H.apply_zero (x i)).symm
  have hg : pullbackCochain g a.1 = pullbackCochain (fun x => Hmap (pt N (le_refl N), x)) a.1 := by
    ext x; simp only [pullbackCochain]; apply congrArg a.1; funext i
    simp only [Function.comp_apply, hptN]; exact (H.apply_one (x i)).symm
  rw [hf, hg]
  exact htele N (le_refl N)

lemma cohom_eq_zero_of_punit {n : ℕ} : ∀ a : Cohom (n + 1) PUnit, a = 0 := by
  intro a
  induction a using Quotient.inductionOn with | _ a =>
  change mkCohom a.1 a.2 = 0
  rw [cohom_eq_zero_iff]
  obtain ⟨𝒰, ho, hcov, hz⟩ := a.2
  have hmem : PUnit.unit ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
  obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hmem
  refine ⟨fun _ => a.1 (fun _ => PUnit.unit), ?_⟩
  refine ⟨{Set.univ}, by simp, by simp, fun x _ => ?_⟩
  have hda : d a.1 (fun _ => PUnit.unit) = 0 := hz _ ⟨U, hU, fun _ => hpU⟩
  simp only [d, Pi.add_apply] at hda ⊢
  have hx : x = fun _ => PUnit.unit := by funext i; rfl
  rw [hx]
  have hv : ∀ y : Fin (n + 2) → PUnit, a.1 y = a.1 (fun _ => PUnit.unit) := fun y => by
    congr 1
  simp_rw [hv] at hda
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hda ⊢
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, add_nsmul, one_nsmul, add_comm] at hda
  exact hda

lemma cohom_eq_zero_of_contractible {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    (x₀ : X) (hH : ContinuousMap.Homotopic (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (a : Cohom (n + 1) X) : a = 0 := by
  have h1 := congrFun (congrArg DFunLike.coe (pullback_eq_of_homotopic (n := n + 1) hH)) a
  rw [pullback_id] at h1
  rw [h1]
  let c₁ : C(X, PUnit) := ContinuousMap.const X PUnit.unit
  let c₂ : C(PUnit, X) := ContinuousMap.const PUnit x₀
  have hcomp : ContinuousMap.const X x₀ = c₂.comp c₁ := by ext; rfl
  rw [hcomp, pullback_comp, cohom_eq_zero_of_punit (pullback c₂ a), map_zero]

lemma cohom_iso_of_homotopyEquiv {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : ContinuousMap.Homotopic (f.comp g) (ContinuousMap.id Y))
    (hgf : ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id X)) :
    Function.Bijective (pullback (n := n) f) := by
  have h1 : ∀ a : Cohom n Y, pullback g (pullback f a) = a := fun a => by
    rw [← pullback_comp, pullback_eq_of_homotopic hfg, pullback_id]
  have h2 : ∀ b : Cohom n X, pullback f (pullback g b) = b := fun b => by
    rw [← pullback_comp, pullback_eq_of_homotopic hgf, pullback_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-
  Part 4: Exact Mayer-Vietoris for closed covers with covering interiors
-/

section MayerVietoris

variable {X : Type} [TopologicalSpace X]

def inclSub (K : Set X) : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩

def interToLeft (K₁ K₂ : Set X) : C(↥(K₁ ∩ K₂), K₁) :=
  ⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩

def interToRight (K₁ K₂ : Set X) : C(↥(K₁ ∩ K₂), K₂) :=
  ⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk _⟩

open Classical in
noncomputable def extCochain₁ {n : ℕ} (K₁ : Set X) (a : Cochain n K₁) : Cochain n X :=
  fun x => if h : ∀ i, x i ∈ K₁ then a (fun i => ⟨x i, h i⟩) else 0

open Classical in
noncomputable def extCochain₁₂ {n : ℕ} (K₁ K₂ : Set X) (h : Cochain n ↥(K₁ ∩ K₂)) : Cochain n K₁ :=
  fun x => if hx : ∀ i, (x i).1 ∈ K₂ then h (fun i => ⟨(x i).1, (x i).2, hx i⟩) else 0

open Classical in
noncomputable def patchCochain {n : ℕ} (K₁ K₂ : Set X)
    (a₁ : Cochain n K₁) (a₂ : Cochain n K₂) : Cochain n X :=
  fun x =>
    if h₁ : ∀ i, x i ∈ K₁ then a₁ (fun i => ⟨x i, h₁ i⟩)
    else if h₂ : ∀ i, x i ∈ K₂ then a₂ (fun i => ⟨x i, h₂ i⟩)
    else 0

lemma pullback_extCochain₁ {n : ℕ} (K₁ : Set X) (a : Cochain n K₁) :
    pullbackCochain (inclSub K₁) (extCochain₁ K₁ a) = a := by
  ext x
  simp [pullbackCochain, extCochain₁, inclSub]

lemma pullback_extCochain₁₂ {n : ℕ} (K₁ K₂ : Set X) (h : Cochain n ↥(K₁ ∩ K₂)) :
    pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ h) = h := by
  ext x
  simp [pullbackCochain, extCochain₁₂, interToLeft, fun i => (x i).2.2]

lemma pullback_patchCochain_left {n : ℕ} (K₁ K₂ : Set X)
    (a₁ : Cochain n K₁) (a₂ : Cochain n K₂) :
    pullbackCochain (inclSub K₁) (patchCochain K₁ K₂ a₁ a₂) = a₁ := by
  ext x
  simp [pullbackCochain, patchCochain, inclSub]

lemma locallyZero_of_closed_cover {n : ℕ} {K₁ K₂ : Set X}
    (hcov : interior K₁ ∪ interior K₂ = Set.univ)
    {c : Cochain n X}
    (h1 : LocallyZero (pullbackCochain (inclSub K₁) c))
    (h2 : LocallyZero (pullbackCochain (inclSub K₂) c)) :
    LocallyZero c := by
  obtain ⟨𝒰₁, h1o, h1c, h1z⟩ := h1
  obtain ⟨𝒰₂, h2o, h2c, h2z⟩ := h2
  let 𝒲 : Set (Set X) :=
    {W | IsOpen W ∧ ((W ⊆ K₁ ∧ ∃ U ∈ 𝒰₁, ∀ x : K₁, x.1 ∈ W → x ∈ U) ∨
                     (W ⊆ K₂ ∧ ∃ V ∈ 𝒰₂, ∀ x : K₂, x.1 ∈ W → x ∈ V))}
  refine ⟨𝒲, fun W hW => hW.1, ?_, ?_⟩
  · ext p; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hp : p ∈ interior K₁ ∪ interior K₂ := by rw [hcov]; trivial
    rcases hp with hp1 | hp2
    · have hpK1 : p ∈ K₁ := interior_subset hp1
      have hmem : (⟨p, hpK1⟩ : K₁) ∈ ⋃₀ 𝒰₁ := by rw [h1c]; trivial
      obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hmem
      obtain ⟨U', hU'o, hU'eq⟩ := isOpen_induced_iff.mp (h1o U hU)
      refine ⟨U' ∩ interior K₁, ⟨hU'o.inter isOpen_interior, Or.inl ⟨Set.inter_subset_right.trans interior_subset,
        U, hU, fun x hx => by rw [← hU'eq]; exact hx.1⟩⟩, ?_, hp1⟩
      have : (⟨p, hpK1⟩ : K₁) ∈ Subtype.val ⁻¹' U' := by rw [hU'eq]; exact hpU
      exact this
    · have hpK2 : p ∈ K₂ := interior_subset hp2
      have hmem : (⟨p, hpK2⟩ : K₂) ∈ ⋃₀ 𝒰₂ := by rw [h2c]; trivial
      obtain ⟨V, hV, hpV⟩ := Set.mem_sUnion.mp hmem
      obtain ⟨V', hV'o, hV'eq⟩ := isOpen_induced_iff.mp (h2o V hV)
      refine ⟨V' ∩ interior K₂, ⟨hV'o.inter isOpen_interior, Or.inr ⟨Set.inter_subset_right.trans interior_subset,
        V, hV, fun x hx => by rw [← hV'eq]; exact hx.1⟩⟩, ?_, hp2⟩
      have : (⟨p, hpK2⟩ : K₂) ∈ Subtype.val ⁻¹' V' := by rw [hV'eq]; exact hpV
      exact this
  · rintro x ⟨W, ⟨_, hW⟩, hx⟩
    rcases hW with ⟨hWK1, U, hU, hWU⟩ | ⟨hWK2, V, hV, hWV⟩
    · exact h1z (fun i => ⟨x i, hWK1 (hx i)⟩) ⟨U, hU, fun i => hWU ⟨x i, hWK1 (hx i)⟩ (hx i)⟩
    · exact h2z (fun i => ⟨x i, hWK2 (hx i)⟩) ⟨V, hV, fun i => hWV ⟨x i, hWK2 (hx i)⟩ (hx i)⟩

lemma locallyZero_extCochain₁_right {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁)
    {a : Cochain n K₁}
    (hinter : LocallyZero (pullbackCochain (interToLeft K₁ K₂) a)) :
    LocallyZero (pullbackCochain (inclSub K₂) (extCochain₁ K₁ a)) := by
  obtain ⟨𝒲, hWo, hWc, hWz⟩ := hinter
  let 𝒪 : Set (Set K₂) :=
    {((Subtype.val : K₂ → X) ⁻¹' K₁ᶜ)} ∪
    {O | ∃ W ∈ 𝒲, ∃ U : Set X, IsOpen U ∧ (Subtype.val : ↥(K₁ ∩ K₂) → X) ⁻¹' U = W ∧
      O = (Subtype.val : K₂ → X) ⁻¹' U}
  refine ⟨𝒪, ?_, ?_, ?_⟩
  · rintro O (rfl | ⟨W, _, U, hUo, _, rfl⟩)
    · exact hK₁.isOpen_compl.preimage continuous_subtype_val
    · exact hUo.preimage continuous_subtype_val
  · ext p; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hp : p.1 ∈ K₁
    · have hmem : (⟨p.1, hp, p.2⟩ : ↥(K₁ ∩ K₂)) ∈ ⋃₀ 𝒲 := by rw [hWc]; trivial
      obtain ⟨W, hW, hpW⟩ := Set.mem_sUnion.mp hmem
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (hWo W hW)
      refine ⟨(Subtype.val : K₂ → X) ⁻¹' U, Or.inr ⟨W, hW, U, hUo, hUeq, rfl⟩, ?_⟩
      change (⟨p.1, hp, p.2⟩ : ↥(K₁ ∩ K₂)) ∈ (Subtype.val : ↥(K₁ ∩ K₂) → X) ⁻¹' U
      rw [hUeq]; exact hpW
    · exact ⟨(Subtype.val : K₂ → X) ⁻¹' K₁ᶜ, Or.inl rfl, hp⟩
  · rintro x ⟨O, hO, hx⟩
    by_cases hall : ∀ i, (x i).1 ∈ K₁
    · simp [pullbackCochain, extCochain₁, inclSub, hall]
      rcases hO with rfl | ⟨W, hW, U, _, hUeq, rfl⟩
      · exact absurd (hall 0) (hx 0)
      · exact hWz (fun i => ⟨(x i).1, hall i, (x i).2⟩)
          ⟨W, hW, fun i => by rw [← hUeq]; exact hx i⟩
    · simp [pullbackCochain, extCochain₁, inclSub, hall]

lemma locallyZero_patchCochain_right {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁)
    {a₁ : Cochain n K₁} {a₂ : Cochain n K₂}
    (hagree : LocallyZero (pullbackCochain (interToLeft K₁ K₂) a₁ +
                           pullbackCochain (interToRight K₁ K₂) a₂)) :
    LocallyZero (pullbackCochain (inclSub K₂) (patchCochain K₁ K₂ a₁ a₂) + a₂) := by
  have heq : pullbackCochain (inclSub K₂) (patchCochain K₁ K₂ a₁ a₂) + a₂ =
      pullbackCochain (inclSub K₂) (extCochain₁ K₁ (a₁ + pullbackCochain (inclSub K₁) (extCochain₁ K₂ a₂))) := by
    ext x
    by_cases h1 : ∀ i, (x i).1 ∈ K₁
    · simp [Pi.add_apply, pullbackCochain, patchCochain, extCochain₁, inclSub, h1, fun i => (x i).2]
    · simp [Pi.add_apply, pullbackCochain, patchCochain, extCochain₁, inclSub, h1, fun i => (x i).2,
        zmod2_add_self]
  rw [heq]
  apply locallyZero_extCochain₁_right hK₁
  have heq2 : pullbackCochain (interToLeft K₁ K₂)
        (a₁ + pullbackCochain (inclSub K₁) (extCochain₁ K₂ a₂)) =
      pullbackCochain (interToLeft K₁ K₂) a₁ + pullbackCochain (interToRight K₁ K₂) a₂ := by
    ext x
    simp [Pi.add_apply, pullbackCochain, extCochain₁, interToLeft, interToRight, inclSub,
      fun i => (x i).2.2]
    rfl
  rw [heq2]
  exact hagree

lemma locallyZero_extCochain₁₂_of_locallyZero {n : ℕ} {K₁ K₂ : Set X} (hK₂ : IsClosed K₂)
    {e : Cochain n ↥(K₁ ∩ K₂)} (he : LocallyZero e) :
    LocallyZero (extCochain₁₂ K₁ K₂ e) := by
  obtain ⟨𝒲, hWo, hWc, hWz⟩ := he
  let 𝒪 : Set (Set K₁) :=
    {((Subtype.val : K₁ → X) ⁻¹' K₂ᶜ)} ∪
    {O | ∃ W ∈ 𝒲, ∃ U : Set X, IsOpen U ∧ (Subtype.val : ↥(K₁ ∩ K₂) → X) ⁻¹' U = W ∧
      O = (Subtype.val : K₁ → X) ⁻¹' U}
  refine ⟨𝒪, ?_, ?_, ?_⟩
  · rintro O (rfl | ⟨W, _, U, hUo, _, rfl⟩)
    · exact hK₂.isOpen_compl.preimage continuous_subtype_val
    · exact hUo.preimage continuous_subtype_val
  · ext p; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hp : p.1 ∈ K₂
    · have hmem : (⟨p.1, p.2, hp⟩ : ↥(K₁ ∩ K₂)) ∈ ⋃₀ 𝒲 := by rw [hWc]; trivial
      obtain ⟨W, hW, hpW⟩ := Set.mem_sUnion.mp hmem
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (hWo W hW)
      refine ⟨(Subtype.val : K₁ → X) ⁻¹' U, Or.inr ⟨W, hW, U, hUo, hUeq, rfl⟩, ?_⟩
      change (⟨p.1, p.2, hp⟩ : ↥(K₁ ∩ K₂)) ∈ (Subtype.val : ↥(K₁ ∩ K₂) → X) ⁻¹' U
      rw [hUeq]; exact hpW
    · exact ⟨(Subtype.val : K₁ → X) ⁻¹' K₂ᶜ, Or.inl rfl, hp⟩
  · rintro x ⟨O, hO, hx⟩
    simp only [extCochain₁₂]
    split_ifs with hall
    · rcases hO with rfl | ⟨W, hW, U, _, hUeq, rfl⟩
      · exact absurd (hall 0) (hx 0)
      · exact hWz (fun i => ⟨(x i).1, (x i).2, hall i⟩)
          ⟨W, hW, fun i => by rw [← hUeq]; exact hx i⟩
    · rfl

lemma mv_delta_cocycle {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ)
    {a : Cochain n ↥(K₁ ∩ K₂)} (ha : IsCocycle a) :
    IsCocycle (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a))) := by
  rw [IsCocycle]
  apply locallyZero_of_closed_cover hcov
  · rw [pullbackCochain_d, pullback_extCochain₁, d_comp_d]
    exact LocallyZero.zero
  · rw [pullbackCochain_d]
    apply LocallyZero.d
    apply locallyZero_extCochain₁_right hK₁
    rw [pullbackCochain_d, pullback_extCochain₁₂]
    exact ha

noncomputable def mv_delta {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ) :
    Cohom n ↥(K₁ ∩ K₂) →+ Cohom (n + 1) X where
  toFun := Quotient.lift
    (fun a => mkCohom (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1)))
      (mv_delta_cocycle hK₁ hcov a.2))
    (fun a b hab => by
      apply Quotient.sound
      change IsCoboundary (n + 1)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1)) +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)))
      have hsum : extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1)) +
          extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)) =
          extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))) := by
        ext x; simp only [Pi.add_apply, extCochain₁, d, extCochain₁₂]
        split_ifs
        · rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
        · simp
      rw [hsum]
      cases n with
      | zero =>
        refine ⟨extCochain₁ K₁ (extCochain₁₂ K₁ K₂ (a.1 + b.1)), ?_⟩
        apply locallyZero_of_closed_cover hcov
        · rw [show pullbackCochain (inclSub K₁)
              (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))) +
               d (extCochain₁ K₁ (extCochain₁₂ K₁ K₂ (a.1 + b.1)))) = 0 from by
            ext x
            change (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))))) x +
              (d (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (extCochain₁₂ K₁ K₂ (a.1 + b.1))))) x = 0
            rw [pullback_extCochain₁, pullback_extCochain₁]
            exact zmod2_add_self _]
          exact LocallyZero.zero
        · have h1 : LocallyZero (pullbackCochain (inclSub K₂)
              (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))))) := by
            apply locallyZero_extCochain₁_right hK₁
            rw [pullbackCochain_d, pullback_extCochain₁₂]
            exact hab.d
          have h2 : LocallyZero (pullbackCochain (inclSub K₂)
              (d (extCochain₁ K₁ (extCochain₁₂ K₁ K₂ (a.1 + b.1))))) := by
            rw [pullbackCochain_d]
            apply LocallyZero.d
            apply locallyZero_extCochain₁_right hK₁
            rw [pullback_extCochain₁₂]
            exact hab
          exact h1.add h2
      | succ m =>
        obtain ⟨u, hu⟩ := hab
        let β : Cochain (m + 1) X :=
          extCochain₁ K₁ (extCochain₁₂ K₁ K₂ (a.1 + b.1) + d (extCochain₁₂ K₁ K₂ u))
        refine ⟨β, ?_⟩
        apply locallyZero_of_closed_cover hcov
        · have hzero : pullbackCochain (inclSub K₁)
              (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))) + d β) = 0 := by
            ext x
            change (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))))) x +
              (d (pullbackCochain (inclSub K₁) β)) x = 0
            rw [pullback_extCochain₁, pullback_extCochain₁, d_add, d_comp_d, add_zero]
            exact zmod2_add_self _
          rw [hzero]; exact LocallyZero.zero
        · have h1 : LocallyZero (pullbackCochain (inclSub K₂)
              (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))))) := by
            apply locallyZero_extCochain₁_right hK₁
            rw [pullbackCochain_d, pullback_extCochain₁₂]
            have hdb : d (a.1 + b.1) = d (a.1 + b.1 + d u) := by
              rw [d_add (a.1 + b.1), d_comp_d, add_zero]
            rw [hdb]; exact hu.d
          have h2 : LocallyZero (pullbackCochain (inclSub K₂) (d β)) := by
            rw [pullbackCochain_d]
            apply LocallyZero.d
            apply locallyZero_extCochain₁_right hK₁
            have hpb : pullbackCochain (interToLeft K₁ K₂)
                (extCochain₁₂ K₁ K₂ (a.1 + b.1) + d (extCochain₁₂ K₁ K₂ u)) =
                a.1 + b.1 + d u := by
              ext x
              change (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ (a.1 + b.1))) x +
                (d (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ u))) x = _
              rw [pullback_extCochain₁₂, pullback_extCochain₁₂]
              rfl
            rw [hpb]; exact hu
          exact h1.add h2)
  map_zero' := by
    apply Quotient.sound
    change IsCoboundary (n + 1) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ 0)) + 0)
    have : extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (0 : Cochain n ↥(K₁ ∩ K₂)))) + 0 = 0 := by
      ext x; simp [extCochain₁, d, extCochain₁₂]
    rw [this]; exact IsCoboundary.zero
  map_add' a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    apply Quotient.sound
    change IsCoboundary (n + 1)
      (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))) +
       (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1)) +
        extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1))))
    have : extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (a.1 + b.1))) =
        extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1)) +
        extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)) := by
      ext x; simp only [Pi.add_apply, extCochain₁, d, extCochain₁₂]
      split_ifs
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
      · simp
    rw [this, cochain_add_self]; exact IsCoboundary.zero

lemma mv_exact_at_X_zero {K₁ K₂ : Set X}
    (hcov : interior K₁ ∪ interior K₂ = Set.univ)
    (α : Cohom 0 X)
    (h1 : pullback (inclSub K₁) α = 0)
    (h2 : pullback (inclSub K₂) α = 0) : α = 0 := by
  induction α using Quotient.inductionOn with | _ a =>
  change mkCohom a.1 a.2 = 0
  rw [cohom_eq_zero_iff]
  have h1' : LocallyZero (pullbackCochain (inclSub K₁) a.1) := (cohom_eq_zero_iff _ _).mp h1
  have h2' : LocallyZero (pullbackCochain (inclSub K₂) a.1) := (cohom_eq_zero_iff _ _).mp h2
  exact locallyZero_of_closed_cover hcov h1' h2'

lemma mv_exact_at_X {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ)
    (α : Cohom (n + 1) X)
    (h1 : pullback (inclSub K₁) α = 0)
    (h2 : pullback (inclSub K₂) α = 0) :
    ∃ β : Cohom n ↥(K₁ ∩ K₂), mv_delta hK₁ hK₂ hcov β = α := by
  induction α using Quotient.inductionOn with | _ a =>
  obtain ⟨b₁, hb₁⟩ := (cohom_eq_zero_iff _ _).mp h1
  obtain ⟨b₂, hb₂⟩ := (cohom_eq_zero_iff _ _).mp h2
  let βc : Cochain n ↥(K₁ ∩ K₂) :=
    pullbackCochain (interToLeft K₁ K₂) b₁ + pullbackCochain (interToRight K₁ K₂) b₂
  have hβc : IsCocycle βc := by
    rw [IsCocycle]
    have heq : d βc =
        pullbackCochain (interToLeft K₁ K₂) (pullbackCochain (inclSub K₁) a.1 + d b₁) +
        pullbackCochain (interToRight K₁ K₂) (pullbackCochain (inclSub K₂) a.1 + d b₂) := by
      ext x
      simp only [βc, Pi.add_apply, pullbackCochain, interToLeft, interToRight, inclSub,
        ContinuousMap.coe_mk, d]
      rw [Finset.sum_add_distrib]
      have h2 : a.1 (Subtype.val ∘ (fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.1⟩ : K₁)) ∘ x) =
          a.1 (Subtype.val ∘ (fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x) := rfl
      rw [h2]
      have ha_self := zmod2_add_self (a.1 (Subtype.val ∘ (fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x))
      have hb1_eq : (∑ i : Fin (n + 2), b₁ ((fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.1⟩ : K₁)) ∘ x ∘ i.succAbove)) =
          (∑ i : Fin (n + 2), b₁ (((fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.1⟩ : K₁)) ∘ x) ∘ i.succAbove)) := rfl
      have hb2_eq : (∑ i : Fin (n + 2), b₂ ((fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x ∘ i.succAbove)) =
          (∑ i : Fin (n + 2), b₂ (((fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x) ∘ i.succAbove)) := rfl
      rw [hb1_eq, hb2_eq]
      calc _ = (a.1 (Subtype.val ∘ (fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x) +
                a.1 (Subtype.val ∘ (fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x)) +
               ((∑ i : Fin (n + 2), b₁ (((fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.1⟩ : K₁)) ∘ x) ∘ i.succAbove)) +
                (∑ i : Fin (n + 2), b₂ (((fun p : ↥(K₁ ∩ K₂) => (⟨p.1, p.2.2⟩ : K₂)) ∘ x) ∘ i.succAbove))) := by
                  rw [ha_self, zero_add]
        _ = _ := by ring
    rw [heq]
    exact (hb₁.pullback (interToLeft K₁ K₂)).add (hb₂.pullback (interToRight K₁ K₂))
  refine ⟨mkCohom βc hβc, ?_⟩
  apply Quotient.sound
  change IsCoboundary (n + 1) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ βc)) + a.1)
  let g : Cochain n X := patchCochain K₁ K₂ (b₁ + extCochain₁₂ K₁ K₂ βc) b₂
  refine ⟨g, ?_⟩
  apply locallyZero_of_closed_cover hcov
  · have heq1 : pullbackCochain (inclSub K₁)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ βc)) + a.1 + d g) =
        pullbackCochain (inclSub K₁) a.1 + d b₁ := by
      ext x
      change (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ βc)))) x +
        (pullbackCochain (inclSub K₁) a.1) x + (d (pullbackCochain (inclSub K₁) g)) x = _
      rw [pullback_extCochain₁, pullback_patchCochain_left, d_add]
      simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
    rw [heq1]; exact hb₁
  · have hg2 : pullbackCochain (inclSub K₂) g = b₂ := by
      ext x
      simp only [g, pullbackCochain, patchCochain, inclSub, ContinuousMap.coe_mk, Function.comp_apply]
      by_cases h1 : ∀ i, (x i).1 ∈ K₁
      · rw [dif_pos h1]
        simp only [Pi.add_apply, extCochain₁₂, dif_pos (fun i => (x i).2), βc,
          pullbackCochain, interToLeft, interToRight, ContinuousMap.coe_mk, Function.comp_apply]
        have hself : b₁ (fun i => ⟨(x i).1, h1 i⟩) + b₁ (fun i => ⟨(x i).1, h1 i⟩) = 0 :=
          zmod2_add_self _
        calc b₁ (fun i => ⟨(x i).1, h1 i⟩) + (b₁ (fun i => ⟨(x i).1, h1 i⟩) + b₂ x)
            = (b₁ (fun i => ⟨(x i).1, h1 i⟩) + b₁ (fun i => ⟨(x i).1, h1 i⟩)) + b₂ x := by ring
          _ = b₂ x := by rw [hself, zero_add]
      · rw [dif_neg h1, dif_pos (fun i => (x i).2)]
    have heq2 : pullbackCochain (inclSub K₂)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ βc)) + a.1 + d g) =
        pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ βc))) +
        (pullbackCochain (inclSub K₂) a.1 + d b₂) := by
      ext x
      change (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ βc)))) x +
        (pullbackCochain (inclSub K₂) a.1) x + (d (pullbackCochain (inclSub K₂) g)) x = _
      rw [hg2]; simp only [Pi.add_apply]; ring
    rw [heq2]
    apply LocallyZero.add _ hb₂
    apply locallyZero_extCochain₁_right hK₁
    rw [pullbackCochain_d, pullback_extCochain₁₂]
    exact hβc

lemma mv_delta_comp_left {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ) (α₁ : Cohom n K₁) :
    mv_delta hK₁ hK₂ hcov (pullback (interToLeft K₁ K₂) α₁) = 0 := by
  induction α₁ using Quotient.inductionOn with | _ a₁ =>
  change mkCohom _ _ = 0
  rw [cohom_eq_zero_iff]
  let g : Cochain n X := extCochain₁ K₁ (a₁.1 + extCochain₁₂ K₁ K₂ (pullbackCochain (interToLeft K₁ K₂) a₁.1))
  refine ⟨g, ?_⟩
  apply locallyZero_of_closed_cover hcov
  · have heq1 : pullbackCochain (inclSub K₁)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToLeft K₁ K₂) a₁.1))) + d g) =
        d a₁.1 := by
      ext x
      change (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToLeft K₁ K₂) a₁.1))))) x +
        (d (pullbackCochain (inclSub K₁) g)) x = _
      rw [pullback_extCochain₁, pullback_extCochain₁, d_add]
      simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
    rw [heq1]; exact a₁.2
  · have hg2 : pullbackCochain (inclSub K₂) g = 0 := by
      ext x
      simp only [g, pullbackCochain, extCochain₁, inclSub, ContinuousMap.coe_mk,
        Function.comp_apply, Pi.zero_apply]
      split_ifs with h1
      · simp only [Pi.add_apply, extCochain₁₂, dif_pos (fun i => (x i).2),
          pullbackCochain, interToLeft, ContinuousMap.coe_mk, Function.comp_apply]
        exact zmod2_add_self _
      · rfl
    have heq2 : pullbackCochain (inclSub K₂)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToLeft K₁ K₂) a₁.1))) + d g) =
        pullbackCochain (inclSub K₂)
          (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToLeft K₁ K₂) a₁.1)))) := by
      ext x
      change (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToLeft K₁ K₂) a₁.1))))) x +
        (d (pullbackCochain (inclSub K₂) g)) x = _
      rw [hg2, d_zero, Pi.zero_apply, add_zero]
    rw [heq2]
    apply locallyZero_extCochain₁_right hK₁
    rw [pullbackCochain_d, pullback_extCochain₁₂, ← pullbackCochain_d]
    exact a₁.2.pullback (interToLeft K₁ K₂)

lemma mv_delta_comp_right {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ) (α₂ : Cohom n K₂) :
    mv_delta hK₁ hK₂ hcov (pullback (interToRight K₁ K₂) α₂) = 0 := by
  induction α₂ using Quotient.inductionOn with | _ a₂ =>
  change mkCohom _ _ = 0
  rw [cohom_eq_zero_iff]
  let g : Cochain n X := patchCochain K₁ K₂ (extCochain₁₂ K₁ K₂ (pullbackCochain (interToRight K₁ K₂) a₂.1)) a₂.1
  refine ⟨g, ?_⟩
  apply locallyZero_of_closed_cover hcov
  · have heq1 : pullbackCochain (inclSub K₁)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToRight K₁ K₂) a₂.1))) + d g) = 0 := by
      ext x
      change (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToRight K₁ K₂) a₂.1))))) x +
        (d (pullbackCochain (inclSub K₁) g)) x = 0
      rw [pullback_extCochain₁, pullback_patchCochain_left]
      exact zmod2_add_self _
    rw [heq1]; exact LocallyZero.zero
  · have hg2 : pullbackCochain (inclSub K₂) g = a₂.1 := by
      ext x
      simp only [g, pullbackCochain, patchCochain, inclSub, ContinuousMap.coe_mk, Function.comp_apply]
      split_ifs with h1 h2
      · simp only [extCochain₁₂, dif_pos (fun i => (x i).2), pullbackCochain, interToRight,
          ContinuousMap.coe_mk]
        rfl
      · rfl
      · exact absurd (fun i => (x i).2) h2
    have heq2 : pullbackCochain (inclSub K₂)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToRight K₁ K₂) a₂.1))) + d g) =
        pullbackCochain (inclSub K₂)
          (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain (interToRight K₁ K₂) a₂.1)))) + d a₂.1 := by
      ext x
      change _ + (d (pullbackCochain (inclSub K₂) g)) x = _
      rw [hg2]; rfl
    rw [heq2]
    apply LocallyZero.add _ a₂.2
    apply locallyZero_extCochain₁_right hK₁
    rw [pullbackCochain_d, pullback_extCochain₁₂, ← pullbackCochain_d]
    exact a₂.2.pullback (interToRight K₁ K₂)

lemma mv_exact_at_inter {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ) (β : Cohom n ↥(K₁ ∩ K₂)) :
    mv_delta hK₁ hK₂ hcov β = 0 ↔
      ∃ (α₁ : Cohom n K₁) (α₂ : Cohom n K₂),
        pullback (interToLeft K₁ K₂) α₁ + pullback (interToRight K₁ K₂) α₂ = β := by
  constructor
  · intro h0
    induction β using Quotient.inductionOn with | _ b =>
    obtain ⟨u, hu⟩ := (cohom_eq_zero_iff _ _).mp h0
    let a₁ : Cochain n K₁ := extCochain₁₂ K₁ K₂ b.1 + pullbackCochain (inclSub K₁) u
    let a₂ : Cochain n K₂ := pullbackCochain (inclSub K₂) u
    have ha₁ : IsCocycle a₁ := by
      rw [IsCocycle]
      have heq : d a₁ = pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)) + d u) := by
        ext x
        simp only [a₁, d_add, Pi.add_apply]
        change d (extCochain₁₂ K₁ K₂ b.1) x + d (pullbackCochain (inclSub K₁) u) x =
          (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)))) x +
          (pullbackCochain (inclSub K₁) (d u)) x
        rw [pullback_extCochain₁, pullbackCochain_d]
      rw [heq]
      exact hu.pullback (inclSub K₁)
    have ha₂ : IsCocycle a₂ := by
      rw [IsCocycle]
      have heq : d a₂ =
          pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)) + d u) +
          pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1))) := by
        ext x
        simp only [a₂, Pi.add_apply]
        change (d (pullbackCochain (inclSub K₂) u)) x =
          ((pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)))) x +
           (d (pullbackCochain (inclSub K₂) u)) x) +
          (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ b.1)))) x
        ring_nf; rw [zmod2_two]; ring
      rw [heq]
      apply (hu.pullback (inclSub K₂)).add
      apply locallyZero_extCochain₁_right hK₁
      rw [pullbackCochain_d, pullback_extCochain₁₂]
      exact b.2
    refine ⟨mkCohom a₁ ha₁, mkCohom a₂ ha₂, ?_⟩
    apply Quotient.sound
    change IsCoboundary n
      ((pullbackCochain (interToLeft K₁ K₂) a₁ + pullbackCochain (interToRight K₁ K₂) a₂) + b.1)
    have hzero : (pullbackCochain (interToLeft K₁ K₂) a₁ +
        pullbackCochain (interToRight K₁ K₂) a₂) + b.1 = 0 := by
      ext x
      simp only [a₁, a₂, Pi.add_apply, Pi.zero_apply]
      change (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ b.1)) x +
        u ((inclSub K₁) ∘ (interToLeft K₁ K₂) ∘ x) +
        u ((inclSub K₂) ∘ (interToRight K₁ K₂) ∘ x) + b.1 x = 0
      rw [pullback_extCochain₁₂]
      have hu_eq : ((inclSub K₁) ∘ (interToLeft K₁ K₂) ∘ x) = ((inclSub K₂) ∘ (interToRight K₁ K₂) ∘ x) := rfl
      rw [hu_eq]; ring_nf; rw [zmod2_two]; ring
    rw [hzero]; exact IsCoboundary.zero
  · rintro ⟨α₁, α₂, rfl⟩
    rw [map_add, mv_delta_comp_left, mv_delta_comp_right, add_zero]

lemma mv_exact_at_K {n : ℕ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ)
    (α₁ : Cohom n K₁) (α₂ : Cohom n K₂)
    (hagree : pullback (interToLeft K₁ K₂) α₁ + pullback (interToRight K₁ K₂) α₂ = 0) :
    ∃ α : Cohom n X, pullback (inclSub K₁) α = α₁ ∧ pullback (inclSub K₂) α = α₂ := by
  induction α₁ using Quotient.inductionOn with | _ a₁ =>
  induction α₂ using Quotient.inductionOn with | _ a₂ =>
  have hcb : IsCoboundary n
      (pullbackCochain (interToLeft K₁ K₂) a₁.1 + pullbackCochain (interToRight K₁ K₂) a₂.1) :=
    (cohom_eq_zero_iff _ _).mp hagree
  cases n with
  | zero =>
    let c : Cochain 0 X := patchCochain K₁ K₂ a₁.1 a₂.1
    have hc : IsCocycle c := by
      rw [IsCocycle]
      apply locallyZero_of_closed_cover hcov
      · rw [pullbackCochain_d, pullback_patchCochain_left]; exact a₁.2
      · rw [pullbackCochain_d]
        have heq : d (pullbackCochain (inclSub K₂) c) =
            d (pullbackCochain (inclSub K₂) c + a₂.1) + d a₂.1 := by
          rw [d_add]; ext x; simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
        rw [heq]
        exact (locallyZero_patchCochain_right hK₁ hcb).d.add a₂.2
    refine ⟨mkCohom c hc, ?_, ?_⟩
    · apply Quotient.sound
      change IsCoboundary 0 (pullbackCochain (inclSub K₁) c + a₁.1)
      rw [pullback_patchCochain_left, cochain_add_self]; exact IsCoboundary.zero
    · apply Quotient.sound
      change LocallyZero (pullbackCochain (inclSub K₂) c + a₂.1)
      exact locallyZero_patchCochain_right hK₁ hcb
  | succ m =>
    obtain ⟨v, hv⟩ := hcb
    let a₁' : Cochain (m + 1) K₁ := a₁.1 + d (extCochain₁₂ K₁ K₂ v)
    have ha₁' : IsCocycle a₁' := by
      rw [IsCocycle, d_add, d_comp_d, add_zero]; exact a₁.2
    have hagree' : LocallyZero (pullbackCochain (interToLeft K₁ K₂) a₁' +
        pullbackCochain (interToRight K₁ K₂) a₂.1) := by
      have heq : pullbackCochain (interToLeft K₁ K₂) a₁' + pullbackCochain (interToRight K₁ K₂) a₂.1 =
          pullbackCochain (interToLeft K₁ K₂) a₁.1 + pullbackCochain (interToRight K₁ K₂) a₂.1 + d v := by
        ext x
        simp only [a₁', Pi.add_apply]
        change (pullbackCochain (interToLeft K₁ K₂) a₁.1) x +
          (d (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ v))) x +
          (pullbackCochain (interToRight K₁ K₂) a₂.1) x = _
        rw [pullback_extCochain₁₂]; ring
      rw [heq]; exact hv
    let c : Cochain (m + 1) X := patchCochain K₁ K₂ a₁' a₂.1
    have hc : IsCocycle c := by
      rw [IsCocycle]
      apply locallyZero_of_closed_cover hcov
      · rw [pullbackCochain_d, pullback_patchCochain_left]; exact ha₁'
      · rw [pullbackCochain_d]
        have heq : d (pullbackCochain (inclSub K₂) c) =
            d (pullbackCochain (inclSub K₂) c + a₂.1) + d a₂.1 := by
          rw [d_add]; ext x; simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
        rw [heq]
        exact (locallyZero_patchCochain_right hK₁ hagree').d.add a₂.2
    refine ⟨mkCohom c hc, ?_, ?_⟩
    · apply Quotient.sound
      change IsCoboundary (m + 1) (pullbackCochain (inclSub K₁) c + a₁.1)
      rw [pullback_patchCochain_left]
      refine ⟨extCochain₁₂ K₁ K₂ v, ?_⟩
      have : a₁' + a₁.1 + d (extCochain₁₂ K₁ K₂ v) = 0 := by
        ext x; simp only [a₁', Pi.add_apply, Pi.zero_apply]; ring_nf; rw [zmod2_two]; ring
      rw [this]; exact LocallyZero.zero
    · apply Quotient.sound
      change IsCoboundary (m + 1) (pullbackCochain (inclSub K₂) c + a₂.1)
      exact IsCoboundary.of_locallyZero (locallyZero_patchCochain_right hK₁ hagree')

lemma mv_delta_sq2 {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ) (x : Cohom 2 ↥(K₁ ∩ K₂)) :
    Sq2 (mv_delta hK₁ hK₂ hcov x) = mv_delta hK₁ hK₂ hcov (cupCohom x x) := by
  induction x using Quotient.inductionOn with | _ a =>
  apply Quotient.sound
  change IsCoboundary 5
    (cup1_33 (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1)))
             (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1))) +
     extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 a.1))))
  let z : Cochain 2 K₁ := extCochain₁₂ K₁ K₂ a.1
  let w : Cochain 4 K₁ := cup1_23 z (d z) + cup z z + extCochain₁₂ K₁ K₂ (cup a.1 a.1)
  refine ⟨extCochain₁ K₁ w, ?_⟩
  apply locallyZero_of_closed_cover hcov
  · have hzero : pullbackCochain (inclSub K₁)
        (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z)) +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 a.1))) +
         d (extCochain₁ K₁ w)) = 0 := by
      ext t
      have h1 : pullbackCochain (inclSub K₁) (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z))) =
          cup1_33 (d z) (d z) := by
        ext u; simp only [pullbackCochain, cup1_33]
        have hp : ∀ f : Fin 4 → Fin 6, extCochain₁ K₁ (d z) ((inclSub K₁ ∘ u) ∘ f) = d z (u ∘ f) :=
          fun f => by
            change (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d z))) (u ∘ f) = d z (u ∘ f)
            rw [pullback_extCochain₁]
        simp only [hp]
      change (pullbackCochain (inclSub K₁) (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z)))) t +
        (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 a.1))))) t +
        (d (pullbackCochain (inclSub K₁) (extCochain₁ K₁ w))) t = 0
      rw [h1, pullback_extCochain₁, pullback_extCochain₁, cup1_33_d_self z]
      simp only [w, d_add, Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
    rw [hzero]; exact LocallyZero.zero
  · have h1 : LocallyZero (pullbackCochain (inclSub K₂)
        (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z)))) := by
      have hdz2 : LocallyZero (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d z))) := by
        apply locallyZero_extCochain₁_right hK₁
        rw [pullbackCochain_d, pullback_extCochain₁₂]
        exact a.2
      have hpb : pullbackCochain (inclSub K₂)
          (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z))) =
          cup1_33 (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d z)))
                  (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d z))) := rfl
      rw [hpb]
      exact hdz2.cup1_33_left _
    have h2 : LocallyZero (pullbackCochain (inclSub K₂)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 a.1))))) := by
      apply locallyZero_extCochain₁_right hK₁
      rw [pullbackCochain_d, pullback_extCochain₁₂, d_cup]
      have ha1 : LocallyZero (fun t : Fin 6 → ↥(K₁ ∩ K₂) =>
          cup (d a.1) a.1 (fun i => t ⟨i.1, by omega⟩)) := by
        obtain ⟨𝒰, ho, hc, hz⟩ := a.2.cup_left a.1
        exact ⟨𝒰, ho, hc, fun t ⟨U, hU, ht⟩ => hz _ ⟨U, hU, fun j => ht _⟩⟩
      have ha2 : LocallyZero (fun t : Fin 6 → ↥(K₁ ∩ K₂) =>
          cup a.1 (d a.1) (fun i => t ⟨i.1, by omega⟩)) := by
        obtain ⟨𝒰, ho, hc, hz⟩ := a.2.cup_right a.1
        exact ⟨𝒰, ho, hc, fun t ⟨U, hU, ht⟩ => hz _ ⟨U, hU, fun j => ht _⟩⟩
      exact ha1.add ha2
    have h3 : LocallyZero (pullbackCochain (inclSub K₂) (d (extCochain₁ K₁ w))) := by
      rw [pullbackCochain_d]
      apply LocallyZero.d
      apply locallyZero_extCochain₁_right hK₁
      have hw : pullbackCochain (interToLeft K₁ K₂) w = cup1_23 a.1 (d a.1) := by
        ext t
        have hz_pb : pullbackCochain (interToLeft K₁ K₂) z = a.1 := pullback_extCochain₁₂ K₁ K₂ a.1
        have hdz_pb : pullbackCochain (interToLeft K₁ K₂) (d z) = d a.1 := by
          rw [pullbackCochain_d, hz_pb]
        change cup1_23 (pullbackCochain (interToLeft K₁ K₂) z) (pullbackCochain (interToLeft K₁ K₂) (d z)) t +
          cup (pullbackCochain (interToLeft K₁ K₂) z) (pullbackCochain (interToLeft K₁ K₂) z) t +
          (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ (cup a.1 a.1))) t = _
        rw [hz_pb, hdz_pb, pullback_extCochain₁₂]
        ring_nf; rw [zmod2_two]; ring
      rw [hw]
      exact a.2.cup1_23_right a.1
    have hadd : pullbackCochain (inclSub K₂)
        (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z)) +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 a.1))) +
         d (extCochain₁ K₁ w)) =
        pullbackCochain (inclSub K₂) (cup1_33 (extCochain₁ K₁ (d z)) (extCochain₁ K₁ (d z))) +
        pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 a.1)))) +
        pullbackCochain (inclSub K₂) (d (extCochain₁ K₁ w)) := rfl
    rw [hadd]
    exact (h1.add h2).add h3

lemma mv_delta_cup_01 {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcov : interior K₁ ∪ interior K₂ = Set.univ)
    (a : Cohom 0 ↥(K₁ ∩ K₂)) (b : Cohom 1 X) :
    cupCohom (mv_delta hK₁ hK₂ hcov a) b =
      mv_delta hK₁ hK₂ hcov (cupCohom a (pullback (inclSub (K₁ ∩ K₂)) b)) := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  change IsCoboundary 2
    (cup (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ a.1))) b.1 +
     extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)))))
  let z : Cochain 0 K₁ := extCochain₁₂ K₁ K₂ a.1
  let b₁ : Cochain 1 K₁ := pullbackCochain (inclSub K₁) b.1
  let w : Cochain 1 K₁ := cup z b₁ + extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1))
  refine ⟨extCochain₁ K₁ w, ?_⟩
  apply locallyZero_of_closed_cover hcov
  · have heq1 : pullbackCochain (inclSub K₁)
        (cup (extCochain₁ K₁ (d z)) b.1 +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)))) +
         d (extCochain₁ K₁ w)) =
        (fun x : Fin 3 → K₁ => cup z (d b₁) (fun i => x ⟨i.1, by omega⟩)) := by
      ext x
      have hcup_pb : pullbackCochain (inclSub K₁) (cup (extCochain₁ K₁ (d z)) b.1) = cup (d z) b₁ := by
        ext t; simp only [pullbackCochain, cup]
        have : extCochain₁ K₁ (d z) (fun i => (inclSub K₁ ∘ t) ⟨i.1, by omega⟩) =
            (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d z))) (fun i => t ⟨i.1, by omega⟩) := rfl
        rw [this, pullback_extCochain₁]; rfl
      change (pullbackCochain (inclSub K₁) (cup (extCochain₁ K₁ (d z)) b.1)) x +
        (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)))))) x +
        (d (pullbackCochain (inclSub K₁) (extCochain₁ K₁ w))) x = _
      rw [hcup_pb, pullback_extCochain₁, pullback_extCochain₁]
      simp only [w, d_add, Pi.add_apply]
      rw [d_cup]
      simp only [Pi.add_apply]
      have hcb : cup (d z) b₁ (fun i => x ⟨i.1, by omega⟩) = cup (d z) b₁ x := rfl
      rw [hcb]
      ring_nf; rw [zmod2_two]; ring
    rw [heq1]
    obtain ⟨𝒰, ho, hc, hz⟩ := (b.2.pullback (inclSub K₁)).cup_right z
    exact ⟨𝒰, ho, hc, fun x ⟨U, hU, hx⟩ => hz _ ⟨U, hU, fun j => hx _⟩⟩
  · have h1 : LocallyZero (pullbackCochain (inclSub K₂) (cup (extCochain₁ K₁ (d z)) b.1)) := by
      have hpb : pullbackCochain (inclSub K₂) (cup (extCochain₁ K₁ (d z)) b.1) =
          cup (pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d z))) (pullbackCochain (inclSub K₂) b.1) := rfl
      rw [hpb]
      apply LocallyZero.cup_left
      apply locallyZero_extCochain₁_right hK₁
      rw [pullbackCochain_d, pullback_extCochain₁₂]
      exact a.2
    have h2 : LocallyZero (pullbackCochain (inclSub K₂)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)))))) := by
      apply locallyZero_extCochain₁_right hK₁
      rw [pullbackCochain_d, pullback_extCochain₁₂, d_cup]
      have ha1 : LocallyZero (fun t : Fin 3 → ↥(K₁ ∩ K₂) =>
          cup (d a.1) (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1) (fun i => t ⟨i.1, by omega⟩)) := by
        obtain ⟨𝒰, ho, hc, hz⟩ := a.2.cup_left (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)
        exact ⟨𝒰, ho, hc, fun t ⟨U, hU, ht⟩ => hz _ ⟨U, hU, fun j => ht _⟩⟩
      have ha2 : LocallyZero (fun t : Fin 3 → ↥(K₁ ∩ K₂) =>
          cup a.1 (d (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)) (fun i => t ⟨i.1, by omega⟩)) := by
        obtain ⟨𝒰, ho, hc, hz⟩ := (b.2.pullback (inclSub (K₁ ∩ K₂))).cup_right a.1
        exact ⟨𝒰, ho, hc, fun t ⟨U, hU, ht⟩ => hz _ ⟨U, hU, fun j => ht _⟩⟩
      exact ha1.add ha2
    have h3 : LocallyZero (pullbackCochain (inclSub K₂) (d (extCochain₁ K₁ w))) := by
      rw [pullbackCochain_d]
      apply LocallyZero.d
      apply locallyZero_extCochain₁_right hK₁
      have hw : pullbackCochain (interToLeft K₁ K₂) w = 0 := by
        ext t
        change cup (pullbackCochain (interToLeft K₁ K₂) z) (pullbackCochain (interToLeft K₁ K₂) b₁) t +
          (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)))) t = 0
        rw [pullback_extCochain₁₂, pullback_extCochain₁₂]
        have hb1_eq : pullbackCochain (interToLeft K₁ K₂) b₁ = pullbackCochain (inclSub (K₁ ∩ K₂)) b.1 := rfl
        rw [hb1_eq]
        exact zmod2_add_self _
      rw [hw]; exact LocallyZero.zero
    have hadd : pullbackCochain (inclSub K₂)
        (cup (extCochain₁ K₁ (d z)) b.1 +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1)))) +
         d (extCochain₁ K₁ w)) =
        pullbackCochain (inclSub K₂) (cup (extCochain₁ K₁ (d z)) b.1) +
        pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (cup a.1 (pullbackCochain (inclSub (K₁ ∩ K₂)) b.1))))) +
        pullbackCochain (inclSub K₂) (d (extCochain₁ K₁ w)) := rfl
    rw [hadd]
    exact (h1.add h2).add h3

lemma mv_delta_natural {n : ℕ} {Y : Type} [TopologicalSpace Y]
    {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hcovX : interior K₁ ∪ interior K₂ = Set.univ)
    {L₁ L₂ : Set Y} (hL₁ : IsClosed L₁) (hL₂ : IsClosed L₂)
    (hcovY : interior L₁ ∪ interior L₂ = Set.univ)
    (f : C(X, Y)) (hf₁ : ∀ x ∈ K₁, f x ∈ L₁) (hf₂ : ∀ x ∈ K₂, f x ∈ L₂)
    (β : Cohom n ↥(L₁ ∩ L₂)) :
    pullback f (mv_delta hL₁ hL₂ hcovY β) =
      mv_delta hK₁ hK₂ hcovX
        (pullback (⟨fun p => ⟨f p.1, hf₁ p.1 p.2.1, hf₂ p.1 p.2.2⟩,
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(K₁ ∩ K₂), ↥(L₁ ∩ L₂))) β) := by
  let f₁ : C(K₁, L₁) := ⟨fun p => ⟨f p.1, hf₁ p.1 p.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let f₁₂ : C(↥(K₁ ∩ K₂), ↥(L₁ ∩ L₂)) :=
    ⟨fun p => ⟨f p.1, hf₁ p.1 p.2.1, hf₂ p.1 p.2.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  induction β using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  change IsCoboundary (n + 1)
    (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1))) +
     extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1))))
  let w : Cochain n K₁ :=
    pullbackCochain f₁ (extCochain₁₂ L₁ L₂ b.1) + extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1)
  refine ⟨extCochain₁ K₁ w, ?_⟩
  apply locallyZero_of_closed_cover hcovX
  · have hzero : pullbackCochain (inclSub K₁)
        (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1))) +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1))) +
         d (extCochain₁ K₁ w)) = 0 := by
      ext t
      have h1 : pullbackCochain (inclSub K₁) (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1)))) =
          d (pullbackCochain f₁ (extCochain₁₂ L₁ L₂ b.1)) := by
        rw [← pullbackCochain_d]
        ext u
        change extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1)) (inclSub L₁ ∘ f₁ ∘ u) = _
        change (pullbackCochain (inclSub L₁) (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1)))) (f₁ ∘ u) = _
        rw [pullback_extCochain₁]; rfl
      change (pullbackCochain (inclSub K₁) (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1))))) t +
        (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1))))) t +
        (d (pullbackCochain (inclSub K₁) (extCochain₁ K₁ w))) t = 0
      rw [h1, pullback_extCochain₁, pullback_extCochain₁]
      simp only [w, d_add, Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
    rw [hzero]; exact LocallyZero.zero
  · let f₂ : C(K₂, L₂) := ⟨fun p => ⟨f p.1, hf₂ p.1 p.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h1 : LocallyZero (pullbackCochain (inclSub K₂)
        (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1))))) := by
      have hcomm : pullbackCochain (inclSub K₂) (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1)))) =
          pullbackCochain f₂ (pullbackCochain (inclSub L₂) (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1)))) := rfl
      rw [hcomm]
      apply LocallyZero.pullback f₂
      apply locallyZero_extCochain₁_right hL₁
      rw [pullbackCochain_d, pullback_extCochain₁₂]
      exact b.2
    have h2 : LocallyZero (pullbackCochain (inclSub K₂)
        (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1))))) := by
      apply locallyZero_extCochain₁_right hK₁
      rw [pullbackCochain_d, pullback_extCochain₁₂, ← pullbackCochain_d]
      exact b.2.pullback f₁₂
    have h3 : LocallyZero (pullbackCochain (inclSub K₂) (d (extCochain₁ K₁ w))) := by
      rw [pullbackCochain_d]
      apply LocallyZero.d
      apply locallyZero_extCochain₁_right hK₁
      have hw : pullbackCochain (interToLeft K₁ K₂) w = 0 := by
        ext t
        simp only [w, Pi.add_apply, Pi.zero_apply]
        change (pullbackCochain f₁₂ (pullbackCochain (interToLeft L₁ L₂) (extCochain₁₂ L₁ L₂ b.1))) t +
          (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1))) t = 0
        rw [pullback_extCochain₁₂, pullback_extCochain₁₂]
        exact zmod2_add_self _
      rw [hw]; exact LocallyZero.zero
    have hadd : pullbackCochain (inclSub K₂)
        (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1))) +
         extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1))) +
         d (extCochain₁ K₁ w)) =
        pullbackCochain (inclSub K₂) (pullbackCochain f (extCochain₁ L₁ (d (extCochain₁₂ L₁ L₂ b.1)))) +
        pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain f₁₂ b.1)))) +
        pullbackCochain (inclSub K₂) (d (extCochain₁ K₁ w)) := rfl
    rw [hadd]
    exact (h1.add h2).add h3

end MayerVietoris

/-
  Part 5: Cohomology of Spheres and Torus S¹ × S¹
-/

section SpheresAndTorus

open OMA.S_mo_257665 (Sphere)

def oneCohom (X : Type) [TopologicalSpace X] : Cohom 0 X :=
  mkCohom (fun _ => 1) (by
    rw [IsCocycle]
    refine ⟨{Set.univ}, by simp, by simp, fun x _ => ?_⟩
    simp only [d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact zmod2_add_self 1)

lemma pullback_oneCohom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    pullback f (oneCohom Y) = oneCohom X := rfl

lemma cupCohom_one_left_1 {X : Type} [TopologicalSpace X] (b : Cohom 1 X) :
    cupCohom (oneCohom X) b = b := by
  induction b using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  change IsCoboundary 1 (cup (fun _ => 1) b.1 + b.1)
  have hzero : cup (fun _ => 1) b.1 + b.1 = 0 := by
    ext x
    simp only [cup, one_mul, Pi.add_apply, Pi.zero_apply]
    have : (fun j : Fin 2 => x ⟨0 + j.1, by omega⟩) = x := by
      funext i; congr 1; apply Fin.ext; simp
    rw [this]; exact zmod2_add_self _
  rw [hzero]; exact IsCoboundary.zero

lemma cupCohom_zero_left {p q : ℕ} {X : Type} [TopologicalSpace X] (b : Cohom q X) :
    cupCohom (0 : Cohom p X) b = 0 := by
  induction b using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  change IsCoboundary (p + q) (cup (0 : Cochain p X) b.1 + 0)
  have : cup (0 : Cochain p X) b.1 + 0 = 0 := by ext x; simp [cup]
  rw [this]; exact IsCoboundary.zero

lemma cupCohom_zero_right {p q : ℕ} {X : Type} [TopologicalSpace X] (a : Cohom p X) :
    cupCohom a (0 : Cohom q X) = 0 := by
  induction a using Quotient.inductionOn with | _ a =>
  apply Quotient.sound
  change IsCoboundary (p + q) (cup a.1 (0 : Cochain q X) + 0)
  have : cup a.1 (0 : Cochain q X) + 0 = 0 := by ext x; simp [cup]
  rw [this]; exact IsCoboundary.zero

def evalPt {X : Type} [TopologicalSpace X] (p : X) : Cohom 0 X →+ ZMod 2 where
  toFun := Quotient.lift (fun a => a.1 (fun _ => p)) (fun a b hab => by
    obtain ⟨𝒰, _, hcov, hz⟩ := hab
    have hp : p ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hp
    have h0 := hz (fun _ => p) ⟨U, hU, fun _ => hpU⟩
    simp only [Pi.add_apply] at h0
    calc a.1 (fun _ => p) = a.1 (fun _ => p) + (b.1 (fun _ => p) + b.1 (fun _ => p)) := by
            rw [zmod2_add_self, add_zero]
      _ = (a.1 (fun _ => p) + b.1 (fun _ => p)) + b.1 (fun _ => p) := by ring
      _ = b.1 (fun _ => p) := by rw [h0, zero_add])
  map_zero' := rfl
  map_add' a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    rfl

lemma evalPt_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p : X) (α : Cohom 0 Y) :
    evalPt p (pullback f α) = evalPt (f p) α := by
  induction α using Quotient.inductionOn with | _ a =>
  rfl

lemma evalPt_one {X : Type} [TopologicalSpace X] (p : X) : evalPt p (oneCohom X) = 1 := rfl

lemma evalPt_eq_of_joined {X : Type} [TopologicalSpace X] {p q : X}
    (γ : Path p q) (α : Cohom 0 X) : evalPt p α = evalPt q α := by
  let f₀ : C(PUnit, I) := ContinuousMap.const PUnit 0
  let f₁ : C(PUnit, I) := ContinuousMap.const PUnit 1
  have hhom : ContinuousMap.Homotopic f₀ f₁ := ⟨{
    toContinuousMap := ⟨fun x => x.1, continuous_fst⟩
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩
  have hpull := pullback_eq_of_homotopic (n := 0) hhom
  let hγ : C(I, X) := ⟨γ, γ.continuous⟩
  have h1 := congrArg (evalPt PUnit.unit) (congrFun (congrArg DFunLike.coe hpull) (pullback hγ α))
  rw [evalPt_pullback, evalPt_pullback, evalPt_pullback, evalPt_pullback] at h1
  simpa [f₀, f₁, hγ, γ.source, γ.target] using h1

lemma cohom0_eq_const_of_pathConnected {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (p₀ : X) (α : Cohom 0 X) :
    α = if evalPt p₀ α = 0 then 0 else oneCohom X := by
  induction α using Quotient.inductionOn with | _ a =>
  have heq_all : ∀ x : X, a.1 (fun _ => x) = a.1 (fun _ => p₀) := fun x =>
    evalPt_eq_of_joined (PathConnectedSpace.somePath x p₀) (mkCohom a.1 a.2)
  split_ifs with h0
  · change mkCohom a.1 a.2 = 0
    rw [cohom_eq_zero_iff]
    refine ⟨{Set.univ}, by simp, by simp, fun x _ => ?_⟩
    have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
    rw [hx, heq_all (x 0)]
    exact h0
  · have h1 : a.1 (fun _ => p₀) = 1 := by
      have hv : a.1 (fun _ => p₀) = 0 ∨ a.1 (fun _ => p₀) = 1 := by
        generalize a.1 (fun _ => p₀) = v; revert v; decide
      exact hv.resolve_left h0
    apply Quotient.sound
    change LocallyZero (a.1 + fun _ => 1)
    refine ⟨{Set.univ}, by simp, by simp, fun x _ => ?_⟩
    have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
    simp only [Pi.add_apply]
    rw [hx, heq_all (x 0), h1]
    exact zmod2_add_self 1

/- Sphere 0 -/

noncomputable def spherePos0 : Sphere 0 :=
  ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere]⟩

noncomputable def sphereNeg0 : Sphere 0 :=
  ⟨EuclideanSpace.single 0 (-1), by simp [Metric.mem_sphere]⟩

lemma sphere0_cases (p : Sphere 0) : p = spherePos0 ∨ p = sphereNeg0 := by
  have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsq : (p.1 0) ^ 2 = 1 := by
    have h1 : ‖p.1‖ ^ 2 = ∑ i : Fin 1, ‖p.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq p.1
    rw [hn, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  rcases sq_eq_one_iff.mp hsq with h | h
  · left; apply Subtype.ext; ext i; fin_cases i
    simp [spherePos0, h]
  · right; apply Subtype.ext; ext i; fin_cases i
    simp [sphereNeg0, h]

lemma spherePos0_ne_sphereNeg0 : spherePos0 ≠ sphereNeg0 := by
  intro h
  have := congrArg (fun p : Sphere 0 => p.1 0) h
  simp [spherePos0, sphereNeg0] at this
  norm_num at this

lemma isOpen_singleton_sphere0 (p : Sphere 0) : IsOpen ({p} : Set (Sphere 0)) := by
  have hclosed : IsClosed ({p}ᶜ : Set (Sphere 0)) := by
    rcases sphere0_cases p with rfl | rfl
    · have : ({spherePos0}ᶜ : Set (Sphere 0)) = {sphereNeg0} := by
        ext q; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases sphere0_cases q with rfl | rfl
        · simp [spherePos0_ne_sphereNeg0]
        · simp [spherePos0_ne_sphereNeg0.symm]
      rw [this]; exact isClosed_singleton
    · have : ({sphereNeg0}ᶜ : Set (Sphere 0)) = {spherePos0} := by
        ext q; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases sphere0_cases q with rfl | rfl
        · simp [spherePos0_ne_sphereNeg0]
        · simp [spherePos0_ne_sphereNeg0.symm]
      rw [this]; exact isClosed_singleton
  simpa using isOpen_compl_iff.mpr hclosed

lemma cohom_sphere0_succ {k : ℕ} (α : Cohom (k + 1) (Sphere 0)) : α = 0 := by
  induction α using Quotient.inductionOn with | _ a =>
  change mkCohom a.1 a.2 = 0
  rw [cohom_eq_zero_iff]
  refine ⟨fun x => a.1 (fun _ => x 0), ?_⟩
  refine ⟨{{spherePos0}, {sphereNeg0}}, ?_, ?_, ?_⟩
  · rintro U (rfl | rfl) <;> exact isOpen_singleton_sphere0 _
  · ext p; simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases sphere0_cases p with rfl | rfl
    · exact ⟨{spherePos0}, Or.inl rfl, rfl⟩
    · exact ⟨{sphereNeg0}, Or.inr rfl, rfl⟩
  · rintro x ⟨U, hU, hx⟩
    have hconst : ∀ i, x i = x 0 := fun i => by
      rcases hU with rfl | rfl
      · exact (hx i).trans (hx 0).symm
      · exact (hx i).trans (hx 0).symm
    obtain ⟨𝒱, _, hVcov, hVz⟩ := a.2
    have hmem : x 0 ∈ ⋃₀ 𝒱 := by rw [hVcov]; trivial
    obtain ⟨V, hV, hx0V⟩ := Set.mem_sUnion.mp hmem
    have hda : d a.1 (fun _ => x 0) = 0 := hVz _ ⟨V, hV, fun _ => hx0V⟩
    have hx_eq : x = fun _ => x 0 := funext hconst
    rw [hx_eq]
    simp only [d, Pi.add_apply, Function.comp_apply] at hda ⊢
    have h1 : (∑ _ : Fin (k + 3), a.1 (fun _ => x 0)) = (k + 3) • a.1 (fun _ => x 0) := by simp
    have h2 : (∑ _ : Fin (k + 2), a.1 (fun _ => x 0)) = (k + 2) • a.1 (fun _ => x 0) := by simp
    change (∑ _ : Fin (k + 3), a.1 (fun _ => x 0)) = 0 at hda
    rw [h1, show k + 3 = (k + 2) + 1 by omega, add_nsmul, one_nsmul, add_comm] at hda
    change a.1 (fun _ => x 0) + (∑ _ : Fin (k + 2), a.1 (fun _ => x 0)) = 0
    rw [h2]
    exact hda

noncomputable def g0 : Cohom 0 (Sphere 0) :=
  mkCohom (fun x => if 0 < (x 0).1 0 then 1 else 0) (by
    rw [IsCocycle]
    refine ⟨{{spherePos0}, {sphereNeg0}}, ?_, ?_, ?_⟩
    · rintro U (rfl | rfl) <;> exact isOpen_singleton_sphere0 _
    · ext p; simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases sphere0_cases p with rfl | rfl
      · exact ⟨{spherePos0}, Or.inl rfl, rfl⟩
      · exact ⟨{sphereNeg0}, Or.inr rfl, rfl⟩
    · rintro x ⟨U, hU, hx⟩
      have hconst : ∀ i, x i = x 0 := fun i => by
        rcases hU with rfl | rfl <;> exact (hx i).trans (hx 0).symm
      simp only [d, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Function.comp_apply, hconst]
      exact zmod2_add_self _)

lemma evalPt_g0_pos : evalPt spherePos0 g0 = 1 := by
  change (if 0 < spherePos0.1 0 then (1 : ZMod 2) else 0) = 1
  simp [spherePos0]

lemma evalPt_g0_neg : evalPt sphereNeg0 g0 = 0 := by
  change (if 0 < sphereNeg0.1 0 then (1 : ZMod 2) else 0) = 0
  simp [sphereNeg0]

lemma cohom0_sphere0_eq (α : Cohom 0 (Sphere 0)) :
    α = (if evalPt spherePos0 α = 1 then g0 else 0) +
        (if evalPt sphereNeg0 α = 1 then g0 + oneCohom (Sphere 0) else 0) := by
  induction α using Quotient.inductionOn with | _ a =>
  rw [cohom_eq_iff_add_eq_zero]
  have h1 : ∀ p : Sphere 0,
      evalPt p (mkCohom a.1 a.2 +
        ((if evalPt spherePos0 (mkCohom a.1 a.2) = 1 then g0 else 0) +
         (if evalPt sphereNeg0 (mkCohom a.1 a.2) = 1 then g0 + oneCohom (Sphere 0) else 0))) = 0 := by
    intro p
    simp only [map_add]
    rcases sphere0_cases p with rfl | rfl
    · have hv : evalPt spherePos0 (mkCohom a.1 a.2) = 0 ∨ evalPt spherePos0 (mkCohom a.1 a.2) = 1 := by
        generalize evalPt spherePos0 (mkCohom a.1 a.2) = v; revert v; decide
      rcases hv with h | h <;> simp [h, evalPt_g0_pos, evalPt_one, zmod2_add_self] <;>
        split_ifs <;> simp [evalPt_g0_pos, evalPt_one, zmod2_add_self]
    · have hv : evalPt sphereNeg0 (mkCohom a.1 a.2) = 0 ∨ evalPt sphereNeg0 (mkCohom a.1 a.2) = 1 := by
        generalize evalPt sphereNeg0 (mkCohom a.1 a.2) = v; revert v; decide
      rcases hv with h | h <;> simp [h, evalPt_g0_neg, evalPt_one, zmod2_add_self] <;>
        split_ifs <;> simp [evalPt_g0_neg, evalPt_one, zmod2_add_self]
  -- A 0-cocycle on Sphere 0 vanishing at both points is locally zero
  have hvan : ∀ β : Cohom 0 (Sphere 0), (∀ p, evalPt p β = 0) → β = 0 := by
    intro β hβ
    induction β using Quotient.inductionOn with | _ b =>
    change mkCohom b.1 b.2 = 0
    rw [cohom_eq_zero_iff]
    refine ⟨{Set.univ}, by simp, by simp, fun x _ => ?_⟩
    have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
    rw [hx]
    exact hβ (x 0)
  exact hvan _ h1

/- Closed caps and equatorial belt on Sphere (n + 1) -/

def capPos (n : ℕ) : Set (Sphere (n + 1)) :=
  {p | -(1 / 2 : ℝ) ≤ p.1 (Fin.last (n + 1))}

def capNeg (n : ℕ) : Set (Sphere (n + 1)) :=
  {p | p.1 (Fin.last (n + 1)) ≤ (1 / 2 : ℝ)}

lemma isClosed_capPos (n : ℕ) : IsClosed (capPos n) :=
  isClosed_Ici.preimage ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp continuous_subtype_val)

lemma isClosed_capNeg (n : ℕ) : IsClosed (capNeg n) :=
  isClosed_Iic.preimage ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp continuous_subtype_val)

lemma interior_capPos_union_capNeg (n : ℕ) :
    interior (capPos n) ∪ interior (capNeg n) = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : -(1 / 2 : ℝ) < p.1 (Fin.last (n + 1))
  · left
    rw [mem_interior]
    refine ⟨{q | -(1 / 2 : ℝ) < q.1 (Fin.last (n + 1))}, ?_, ?_, h⟩
    · intro q hq; exact le_of_lt (show -(1 / 2 : ℝ) < q.1 (Fin.last (n + 1)) from hq)
    · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp continuous_subtype_val)
  · right
    have hlt : p.1 (Fin.last (n + 1)) < 1 / 2 := by linarith
    rw [mem_interior]
    refine ⟨{q | q.1 (Fin.last (n + 1)) < 1 / 2}, ?_, ?_, hlt⟩
    · intro q hq; exact le_of_lt (show q.1 (Fin.last (n + 1)) < 1 / 2 from hq)
    · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp continuous_subtype_val)

noncomputable def northPole (n : ℕ) : Sphere (n + 1) :=
  ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by simp [Metric.mem_sphere]⟩

noncomputable def southPole (n : ℕ) : Sphere (n + 1) :=
  ⟨EuclideanSpace.single (Fin.last (n + 1)) (-1), by simp [Metric.mem_sphere]⟩

lemma northPole_mem_capPos (n : ℕ) : northPole n ∈ capPos n := by
  simp [capPos, northPole]; norm_num

lemma southPole_mem_capNeg (n : ℕ) : southPole n ∈ capNeg n := by
  simp [capNeg, southPole]; norm_num

lemma norm_combo_pole_pos {n : ℕ} (t : I) (p : Sphere (n + 1)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hcoord : -(1 / 2 : ℝ) ≤ s * p.1 (Fin.last (n + 1))) :
    0 < ‖(1 - (t : ℝ)) • p.1 + (t : ℝ) • EuclideanSpace.single (Fin.last (n + 1)) s‖ := by
  apply norm_pos_iff.mpr
  intro h0
  have hsq : ‖(1 - (t : ℝ)) • p.1 + (t : ℝ) • EuclideanSpace.single (Fin.last (n + 1)) s‖ ^ 2 = 0 := by
    rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
      Real.norm_of_nonneg t.2.1, mem_sphere_zero_iff_norm.mp p.2, EuclideanSpace.norm_single] at hsq
  have habs : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [habs, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_right] at hsq
  have hmul : (p.1 (Fin.last (n + 1))) * s = s * p.1 (Fin.last (n + 1)) := mul_comm _ _
  have hge : 1 / 4 ≤ (1 - (t : ℝ)) ^ 2 + 2 * ((1 - (t : ℝ)) * ((t : ℝ) * (s * p.1 (Fin.last (n + 1))))) + (t : ℝ) ^ 2 := by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hprod : 0 ≤ (1 - (t : ℝ)) * (t : ℝ) := mul_nonneg (sub_nonneg.mpr ht1) ht0
    nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  simp only [starRingEnd_apply, star_trivial, hmul] at hsq
  linarith

lemma capPos_contractible (n : ℕ) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥(capPos n))
      (ContinuousMap.const ↥(capPos n) ⟨northPole n, northPole_mem_capPos n⟩) := by
  let raw : I × ↥(capPos n) → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun x => (1 - (x.1 : ℝ)) • x.2.1.1 + (x.1 : ℝ) • (northPole n).1
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hraw_pos : ∀ x, 0 < ‖raw x‖ := fun ⟨t, p⟩ => by
    apply norm_combo_pole_pos t p.1 1 (Or.inl rfl)
    rw [one_mul]; exact p.2
  have hmem_sphere : ∀ x, (‖raw x‖⁻¹ • raw x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hraw_pos x).ne']
  have hmem_cap : ∀ x, (⟨‖raw x‖⁻¹ • raw x, hmem_sphere x⟩ : Sphere (n + 1)) ∈ capPos n := fun ⟨t, p⟩ => by
    change -(1 / 2 : ℝ) ≤ (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1))
    have hcoord : (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1)) =
        ‖raw (t, p)‖⁻¹ * ((1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * 1) := by
      rw [PiLp.smul_apply, smul_eq_mul]; congr 1
      change ((1 - (t : ℝ)) • p.1.1 + (t : ℝ) • (northPole n).1) (Fin.last (n + 1)) = _
      simp [northPole, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hcoord]
    have hnorm_pos : 0 < ‖raw (t, p)‖ := hraw_pos (t, p)
    have hsq : ‖raw (t, p)‖ ^ 2 = (1 - (t : ℝ)) ^ 2 +
        2 * ((1 - (t : ℝ)) * (t : ℝ) * p.1.1 (Fin.last (n + 1))) + (t : ℝ) ^ 2 := by
      change ‖(1 - (t : ℝ)) • p.1.1 + (t : ℝ) • (northPole n).1‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
          Real.norm_of_nonneg t.2.1, mem_sphere_zero_iff_norm.mp p.1.2,
          mem_sphere_zero_iff_norm.mp (northPole n).2, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right]
      simp only [northPole, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      ring
    have hnum : -(1 / 2 : ℝ) * ‖raw (t, p)‖ ≤ (1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * 1 := by
      have hp : -(1 / 2 : ℝ) ≤ p.1.1 (Fin.last (n + 1)) := p.2
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      by_cases hpos : 0 ≤ (1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * 1
      · linarith
      · have hp0 : p.1.1 (Fin.last (n + 1)) ≤ 0 := by nlinarith
        have h4 : 4 * ((1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * 1) ^ 2 ≤ ‖raw (t, p)‖ ^ 2 := by
          have hp2 : (p.1.1 (Fin.last (n + 1))) ^ 2 ≤ 1 / 4 := by nlinarith
          have hval : ((1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * 1) ^ 2 ≤
              (1 / 4 : ℝ) * (1 - (t : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (1 - (t : ℝ))]
        nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀ hnorm_pos]
    exact hnum
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨⟨‖raw x‖⁻¹ • raw x, hmem_sphere x⟩, hmem_cap x⟩,
      (((hraw_cont.norm.inv₀ fun x => (hraw_pos x).ne').smul hraw_cont).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      change ‖raw (0, p)‖⁻¹ • raw (0, p) = p.1.1
      have h0 : raw (0, p) = p.1.1 := by
        change (1 - ((0 : I) : ℝ)) • p.1.1 + ((0 : I) : ℝ) • (northPole n).1 = p.1.1
        simp
      rw [h0, mem_sphere_zero_iff_norm.mp p.1.2, inv_one, one_smul]
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      change ‖raw (1, p)‖⁻¹ • raw (1, p) = (northPole n).1
      have h1 : raw (1, p) = (northPole n).1 := by
        change (1 - ((1 : I) : ℝ)) • p.1.1 + ((1 : I) : ℝ) • (northPole n).1 = (northPole n).1
        simp
      rw [h1, mem_sphere_zero_iff_norm.mp (northPole n).2, inv_one, one_smul] }⟩

lemma capNeg_contractible (n : ℕ) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥(capNeg n))
      (ContinuousMap.const ↥(capNeg n) ⟨southPole n, southPole_mem_capNeg n⟩) := by
  let raw : I × ↥(capNeg n) → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun x => (1 - (x.1 : ℝ)) • x.2.1.1 + (x.1 : ℝ) • (southPole n).1
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hraw_pos : ∀ x, 0 < ‖raw x‖ := fun ⟨t, p⟩ => by
    apply norm_combo_pole_pos t p.1 (-1) (Or.inr rfl)
    have : p.1.1 (Fin.last (n + 1)) ≤ 1 / 2 := p.2
    linarith
  have hmem_sphere : ∀ x, (‖raw x‖⁻¹ • raw x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hraw_pos x).ne']
  have hmem_cap : ∀ x, (⟨‖raw x‖⁻¹ • raw x, hmem_sphere x⟩ : Sphere (n + 1)) ∈ capNeg n := fun ⟨t, p⟩ => by
    change (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1)) ≤ 1 / 2
    have hcoord : (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1)) =
        ‖raw (t, p)‖⁻¹ * ((1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * (-1)) := by
      rw [PiLp.smul_apply, smul_eq_mul]; congr 1
      change ((1 - (t : ℝ)) • p.1.1 + (t : ℝ) • (southPole n).1) (Fin.last (n + 1)) = _
      simp [southPole, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hcoord]
    have hnorm_pos : 0 < ‖raw (t, p)‖ := hraw_pos (t, p)
    have hsq : ‖raw (t, p)‖ ^ 2 = (1 - (t : ℝ)) ^ 2 -
        2 * ((1 - (t : ℝ)) * (t : ℝ) * p.1.1 (Fin.last (n + 1))) + (t : ℝ) ^ 2 := by
      change ‖(1 - (t : ℝ)) • p.1.1 + (t : ℝ) • (southPole n).1‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
          Real.norm_of_nonneg t.2.1, mem_sphere_zero_iff_norm.mp p.1.2,
          mem_sphere_zero_iff_norm.mp (southPole n).2, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right]
      simp only [southPole, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      ring
    have hnum : (1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * (-1) ≤ (1 / 2 : ℝ) * ‖raw (t, p)‖ := by
      have hp : p.1.1 (Fin.last (n + 1)) ≤ 1 / 2 := p.2
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      by_cases hneg : (1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * (-1) ≤ 0
      · linarith
      · have hp0 : 0 ≤ p.1.1 (Fin.last (n + 1)) := by nlinarith
        have h4 : 4 * ((1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * (-1)) ^ 2 ≤ ‖raw (t, p)‖ ^ 2 := by
          have hp2 : (p.1.1 (Fin.last (n + 1))) ^ 2 ≤ 1 / 4 := by nlinarith
          have hval : ((1 - (t : ℝ)) * p.1.1 (Fin.last (n + 1)) + (t : ℝ) * (-1)) ^ 2 ≤
              (1 / 4 : ℝ) * (1 - (t : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (1 - (t : ℝ))]
        nlinarith
    rw [← div_eq_inv_mul, div_le_iff₀ hnorm_pos]
    exact hnum
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨⟨‖raw x‖⁻¹ • raw x, hmem_sphere x⟩, hmem_cap x⟩,
      (((hraw_cont.norm.inv₀ fun x => (hraw_pos x).ne').smul hraw_cont).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      change ‖raw (0, p)‖⁻¹ • raw (0, p) = p.1.1
      have h0 : raw (0, p) = p.1.1 := by
        change (1 - ((0 : I) : ℝ)) • p.1.1 + ((0 : I) : ℝ) • (southPole n).1 = p.1.1
        simp
      rw [h0, mem_sphere_zero_iff_norm.mp p.1.2, inv_one, one_smul]
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      change ‖raw (1, p)‖⁻¹ • raw (1, p) = (southPole n).1
      have h1 : raw (1, p) = (southPole n).1 := by
        change (1 - ((1 : I) : ℝ)) • p.1.1 + ((1 : I) : ℝ) • (southPole n).1 = (southPole n).1
        simp
      rw [h1, mem_sphere_zero_iff_norm.mp (southPole n).2, inv_one, one_smul] }⟩

lemma compact_capPos (n : ℕ) : CompactSpace ↥(capPos n) :=
  isCompact_iff_compactSpace.mp (isClosed_capPos n).isCompact

lemma compact_capNeg (n : ℕ) : CompactSpace ↥(capNeg n) :=
  isCompact_iff_compactSpace.mp (isClosed_capNeg n).isCompact

lemma compact_capInter (n : ℕ) : CompactSpace ↥(capPos n ∩ capNeg n) :=
  isCompact_iff_compactSpace.mp ((isClosed_capPos n).inter (isClosed_capNeg n)).isCompact

lemma pathConnected_of_contractible {X : Type} [TopologicalSpace X] (x₀ : X)
    (hH : ContinuousMap.Homotopic (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := hH
  refine ⟨⟨x₀⟩, fun x y => ?_⟩
  have hx : Joined x x₀ := ⟨{
    toFun := fun t => H (t, x)
    continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
    source' := H.apply_zero x
    target' := H.apply_one x }⟩
  have hy : Joined y x₀ := ⟨{
    toFun := fun t => H (t, y)
    continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
    source' := H.apply_zero y
    target' := H.apply_one y }⟩
  exact hx.trans hy.symm

/- Equatorial belt homotopy equivalence: capPos n ∩ capNeg n ≃ Sphere n -/

noncomputable def inclEq (n : ℕ) : C(Sphere n, ↥(capPos n ∩ capNeg n)) where
  toFun p :=
    let v : EuclideanSpace ℝ (Fin (n + 2)) :=
      (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (Fin.snoc p.1 0)
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hp : ∑ i : Fin (n + 1), (p.1 i) ^ 2 = 1 := by
          have h1 : ∑ i : Fin (n + 1), ‖p.1 i‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
          simpa [Real.norm_eq_abs, sq_abs] using h1
        simp [v, Real.norm_eq_abs, sq_abs, hp]
      nlinarith [norm_nonneg v]
    ⟨⟨v, hv⟩, by simp [capPos, v], by simp [capNeg, v]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun p : Sphere n => Fin.snoc (α := fun _ => ℝ) p.1 (0 : ℝ) (Fin.last (n + 1))) = fun _ => 0 := by
        funext p; exact Fin.snoc_last _ _
      rw [this]; exact continuous_const
    · have : (fun p : Sphere n => Fin.snoc (α := fun _ => ℝ) p.1 (0 : ℝ) j.castSucc) = fun p => p.1 j := by
        funext p; exact Fin.snoc_castSucc _ _ j
      rw [this]; exact (PiLp.continuous_apply 2 (fun _ => ℝ) j).comp continuous_subtype_val

noncomputable def dropLastVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (fun i => v i.castSucc)

lemma continuous_dropLastVec {n : ℕ} : Continuous (@dropLastVec n) := by
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

lemma norm_dropLastVec_pos {n : ℕ} (p : ↥(capPos n ∩ capNeg n)) :
    0 < ‖dropLastVec p.1.1‖ := by
  apply norm_pos_iff.mpr
  intro h0
  have hsq : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
  have hd : ∑ i : Fin (n + 1), ‖p.1.1 i.castSucc‖ ^ 2 = 0 := by
    have : ‖dropLastVec p.1.1‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [EuclideanSpace.norm_sq_eq] at this
    exact this
  rw [hd, zero_add, Real.norm_eq_abs, sq_abs] at hsq
  have h1 : -(1 / 2 : ℝ) ≤ p.1.1 (Fin.last (n + 1)) := p.2.1
  have h2 : p.1.1 (Fin.last (n + 1)) ≤ 1 / 2 := p.2.2
  nlinarith

noncomputable def projEq (n : ℕ) : C(↥(capPos n ∩ capNeg n), Sphere n) where
  toFun p := ⟨‖dropLastVec p.1.1‖⁻¹ • dropLastVec p.1.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_dropLastVec_pos p).ne']⟩
  continuous_toFun := by
    have hc : Continuous fun p : ↥(capPos n ∩ capNeg n) => dropLastVec p.1.1 :=
      continuous_dropLastVec.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((hc.norm.inv₀ fun p => (norm_dropLastVec_pos p).ne').smul hc).subtype_mk _

lemma projEq_comp_inclEq (n : ℕ) : (projEq n).comp (inclEq n) = ContinuousMap.id (Sphere n) := by
  ext p i
  have hd : dropLastVec (inclEq n p).1.1 = p.1 := by
    ext j; simp [dropLastVec, inclEq]
  simp only [ContinuousMap.comp_apply, projEq, ContinuousMap.coe_mk, ContinuousMap.id_apply, hd,
    mem_sphere_zero_iff_norm.mp p.2, inv_one, one_smul]

lemma inclEq_comp_projEq_homotopic (n : ℕ) :
    ContinuousMap.Homotopic ((inclEq n).comp (projEq n)) (ContinuousMap.id ↥(capPos n ∩ capNeg n)) := by
  let raw : I × ↥(capPos n ∩ capNeg n) → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun x => (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm
      (Fin.snoc (fun i => x.2.1.1 i.castSucc) ((x.1 : ℝ) * x.2.1.1 (Fin.last (n + 1))))
  have hraw_cont : Continuous raw := by
    refine (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun x : I × ↥(capPos n ∩ capNeg n) =>
          Fin.snoc (α := fun _ => ℝ) (fun k => x.2.1.1 k.castSucc) ((x.1 : ℝ) * x.2.1.1 (Fin.last (n + 1))) (Fin.last (n + 1))) =
          fun x => (x.1 : ℝ) * x.2.1.1 (Fin.last (n + 1)) := by
        funext x; exact Fin.snoc_last _ _
      rw [this]
      exact (continuous_subtype_val.comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last (n + 1))).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    · have : (fun x : I × ↥(capPos n ∩ capNeg n) =>
          Fin.snoc (α := fun _ => ℝ) (fun k => x.2.1.1 k.castSucc) ((x.1 : ℝ) * x.2.1.1 (Fin.last (n + 1))) j.castSucc) =
          fun x => x.2.1.1 j.castSucc := by
        funext x; exact Fin.snoc_castSucc _ _ j
      rw [this]
      exact (PiLp.continuous_apply 2 (fun _ => ℝ) j.castSucc).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hraw_pos : ∀ x, 0 < ‖raw x‖ := fun ⟨t, p⟩ => by
    apply norm_pos_iff.mpr
    intro h0
    have hsq : ‖raw (t, p)‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
    have hdrop : ∑ i : Fin (n + 1), ‖(raw (t, p)) i.castSucc‖ ^ 2 = ‖dropLastVec p.1.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [raw, dropLastVec]
    rw [hdrop] at hsq
    have hp : 0 < ‖dropLastVec p.1.1‖ ^ 2 := sq_pos_of_pos (norm_dropLastVec_pos p)
    nlinarith [sq_nonneg ‖(raw (t, p)) (Fin.last (n + 1))‖]
  have hmem_sphere : ∀ x, (‖raw x‖⁻¹ • raw x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hraw_pos x).ne']
  have hnorm_ge : ∀ x : I × ↥(capPos n ∩ capNeg n), (1 / 2 : ℝ) < ‖raw x‖ := fun ⟨t, p⟩ => by
    have hsq : ‖raw (t, p)‖ ^ 2 ≥ ‖dropLastVec p.1.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
      have hge0 : 0 ≤ ‖(raw (t, p)) (Fin.last (n + 1))‖ ^ 2 := sq_nonneg _
      have heq : ∑ i : Fin (n + 1), ‖(raw (t, p)) i.castSucc‖ ^ 2 =
          ∑ i : Fin (n + 1), ‖(dropLastVec p.1.1) i‖ ^ 2 := by simp [raw, dropLastVec]
      linarith
    have hp_sq : ‖dropLastVec p.1.1‖ ^ 2 ≥ 3 / 4 := by
      have h1 : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h1
      have hdrop : ∑ i : Fin (n + 1), ‖p.1.1 i.castSucc‖ ^ 2 = ‖dropLastVec p.1.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [hdrop, Real.norm_eq_abs, sq_abs] at h1
      have ha : -(1 / 2 : ℝ) ≤ p.1.1 (Fin.last (n + 1)) := p.2.1
      have hb : p.1.1 (Fin.last (n + 1)) ≤ 1 / 2 := p.2.2
      nlinarith
    nlinarith [norm_nonneg (raw (t, p))]
  have hmem_inter : ∀ x, (⟨‖raw x‖⁻¹ • raw x, hmem_sphere x⟩ : Sphere (n + 1)) ∈ capPos n ∩ capNeg n := fun ⟨t, p⟩ => by
    have hnp : 0 < ‖raw (t, p)‖ := hraw_pos (t, p)
    have hge : 1 / 2 < ‖raw (t, p)‖ := hnorm_ge (t, p)
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h1 : -(1 / 2 : ℝ) ≤ p.1.1 (Fin.last (n + 1)) := p.2.1
    have h2 : p.1.1 (Fin.last (n + 1)) ≤ 1 / 2 := p.2.2
    have hlast : (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1)) =
        ((t : ℝ) * p.1.1 (Fin.last (n + 1))) / ‖raw (t, p)‖ := by
      simp [raw, div_eq_inv_mul]
    have hsq_raw : ‖raw (t, p)‖ ^ 2 =
        (1 - (p.1.1 (Fin.last (n + 1))) ^ 2) + ((t : ℝ) * p.1.1 (Fin.last (n + 1))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hfull : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hfull
      have hmatch : ∑ i : Fin (n + 1), ‖(raw (t, p)) i.castSucc‖ ^ 2 =
          ∑ i : Fin (n + 1), ‖p.1.1 i.castSucc‖ ^ 2 := by simp [raw]
      rw [hmatch]
      simp only [raw, WithLp.equiv_symm_apply, Fin.snoc_last, Real.norm_eq_abs, sq_abs] at hfull ⊢
      linarith
    have h4sq : 4 * ((t : ℝ) * p.1.1 (Fin.last (n + 1))) ^ 2 ≤ ‖raw (t, p)‖ ^ 2 := by
      have hp2 : (p.1.1 (Fin.last (n + 1))) ^ 2 ≤ 1 / 4 := by nlinarith
      have ht2 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
      have hmul : ((t : ℝ) * p.1.1 (Fin.last (n + 1))) ^ 2 ≤ (p.1.1 (Fin.last (n + 1))) ^ 2 := by
        nlinarith [sq_nonneg (p.1.1 (Fin.last (n + 1)))]
      nlinarith
    have hprod_lo : -(1 / 2 : ℝ) * ‖raw (t, p)‖ ≤ (t : ℝ) * p.1.1 (Fin.last (n + 1)) := by nlinarith
    have hprod_hi : (t : ℝ) * p.1.1 (Fin.last (n + 1)) ≤ (1 / 2 : ℝ) * ‖raw (t, p)‖ := by nlinarith
    constructor
    · change -(1 / 2 : ℝ) ≤ (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1))
      rw [hlast, le_div_iff₀ hnp]; exact hprod_lo
    · change (‖raw (t, p)‖⁻¹ • raw (t, p)) (Fin.last (n + 1)) ≤ 1 / 2
      rw [hlast, div_le_iff₀ hnp]; exact hprod_hi
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨⟨‖raw x‖⁻¹ • raw x, hmem_sphere x⟩, hmem_inter x⟩,
      (((hraw_cont.norm.inv₀ fun x => (hraw_pos x).ne').smul hraw_cont).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      dsimp only
      have hnorm : ‖raw (0, p)‖ = ‖dropLastVec p.1.1‖ := by
        have hsq : ‖raw (0, p)‖ ^ 2 = ‖dropLastVec p.1.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
          simp [raw, dropLastVec]
        nlinarith [norm_nonneg (raw (0, p)), norm_nonneg (dropLastVec p.1.1)]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [raw, inclEq, projEq]
      · simp only [PiLp.smul_apply, smul_eq_mul, hnorm]
        simp [raw, inclEq, projEq, dropLastVec]
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      change ‖raw (1, p)‖⁻¹ • raw (1, p) = p.1.1
      have h1 : raw (1, p) = p.1.1 := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [raw]
      rw [h1, mem_sphere_zero_iff_norm.mp p.1.2, inv_one, one_smul] }⟩

lemma pullback_projEq_bijective (n k : ℕ) :
    Function.Bijective (pullback (n := k) (projEq n)) := by
  haveI := compact_capInter n
  exact cohom_iso_of_homotopyEquiv (projEq n) (inclEq n)
    (by rw [projEq_comp_inclEq]) (inclEq_comp_projEq_homotopic n)

/- Cohomology of Sphere n for all n -/

noncomputable def sphereGen : (n : ℕ) → Cohom n (Sphere n)
  | 0 => g0
  | n + 1 => mv_delta (isClosed_capPos n) (isClosed_capNeg n)
      (interior_capPos_union_capNeg n) (pullback (projEq n) (sphereGen n))

lemma pathConnected_sphere_succ (n : ℕ) : PathConnectedSpace (Sphere (n + 1)) := by
  haveI := pathConnected_of_contractible _ (capPos_contractible n)
  haveI := pathConnected_of_contractible _ (capNeg_contractible n)
  let eq_pt : Sphere (n + 1) := (inclEq n ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere]⟩).1
  have heq1 : eq_pt ∈ capPos n := (inclEq n _).2.1
  have heq2 : eq_pt ∈ capNeg n := (inclEq n _).2.2
  have hjoin_cap : ∀ p : Sphere (n + 1), Joined p eq_pt := fun p => by
    have hcov : p ∈ interior (capPos n) ∪ interior (capNeg n) := by
      rw [interior_capPos_union_capNeg]; trivial
    rcases hcov with h1 | h2
    · obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨p, interior_subset h1⟩ : ↥(capPos n)) ⟨eq_pt, heq1⟩
      exact ⟨γ.map continuous_subtype_val⟩
    · obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨p, interior_subset h2⟩ : ↥(capNeg n)) ⟨eq_pt, heq2⟩
      exact ⟨γ.map continuous_subtype_val⟩
  exact ⟨⟨eq_pt⟩, fun x y => (hjoin_cap x).trans (hjoin_cap y).symm⟩

lemma sphere_cohom_all : ∀ n : ℕ,
    (∀ k : ℕ, 1 ≤ k → k ≠ n → ∀ α : Cohom k (Sphere n), α = 0) ∧
    (1 ≤ n → sphereGen n ≠ 0 ∧ ∀ α : Cohom n (Sphere n), α = 0 ∨ α = sphereGen n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun k hk _ α => ?_, fun h => by omega⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact cohom_sphere0_succ α
  | succ n ih =>
    haveI := compact_capPos n
    haveI := compact_capNeg n
    haveI := compact_capInter n
    have hPos0 : ∀ m : ℕ, ∀ α : Cohom (m + 1) ↥(capPos n), α = 0 := fun m α =>
      cohom_eq_zero_of_contractible _ (capPos_contractible n) α
    have hNeg0 : ∀ m : ℕ, ∀ α : Cohom (m + 1) ↥(capNeg n), α = 0 := fun m α =>
      cohom_eq_zero_of_contractible _ (capNeg_contractible n) α
    haveI hPCpos : PathConnectedSpace ↥(capPos n) :=
      pathConnected_of_contractible _ (capPos_contractible n)
    haveI hPCneg : PathConnectedSpace ↥(capNeg n) :=
      pathConnected_of_contractible _ (capNeg_contractible n)
    have hdelta_surj : ∀ m : ℕ,
        Function.Surjective (mv_delta (n := m) (isClosed_capPos n) (isClosed_capNeg n)
          (interior_capPos_union_capNeg n)) := fun m α =>
      mv_exact_at_X (isClosed_capPos n) (isClosed_capNeg n) (interior_capPos_union_capNeg n) α
        (hPos0 m _) (hNeg0 m _)
    have hdelta_inj_succ : ∀ m : ℕ,
        Function.Injective (mv_delta (n := m + 1) (isClosed_capPos n) (isClosed_capNeg n)
          (interior_capPos_union_capNeg n)) := fun m β₁ β₂ h => by
      rw [cohom_eq_iff_add_eq_zero]
      have h0 : mv_delta (isClosed_capPos n) (isClosed_capNeg n) (interior_capPos_union_capNeg n) (β₁ + β₂) = 0 := by
        rw [map_add, h, cohom_add_self]
      obtain ⟨α₁, α₂, hα⟩ := (mv_exact_at_inter _ _ _ _).mp h0
      rw [hPos0 m α₁, hNeg0 m α₂, map_zero, map_zero, add_zero] at hα
      exact hα.symm
    cases n with
    | zero =>
      -- Sphere 1
      have hker0 : ∀ β : Cohom 0 ↥(capPos 0 ∩ capNeg 0),
          mv_delta (isClosed_capPos 0) (isClosed_capNeg 0) (interior_capPos_union_capNeg 0) β = 0 ↔
          β = 0 ∨ β = oneCohom _ := by
        intro β
        rw [mv_exact_at_inter]
        constructor
        · rintro ⟨α₁, α₂, rfl⟩
          rw [cohom0_eq_const_of_pathConnected ⟨northPole 0, northPole_mem_capPos 0⟩ α₁,
              cohom0_eq_const_of_pathConnected ⟨southPole 0, southPole_mem_capNeg 0⟩ α₂]
          split_ifs <;> simp [pullback_oneCohom, cohom_add_self]
        · rintro (rfl | rfl)
          · exact ⟨0, 0, by simp⟩
          · exact ⟨oneCohom _, 0, by simp [pullback_oneCohom]⟩
      refine ⟨fun k hk hne α => ?_, fun _ => ?_⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hm : 1 ≤ m := by omega
        obtain ⟨β, rfl⟩ := hdelta_surj m α
        obtain ⟨γ, rfl⟩ := (pullback_projEq_bijective 0 m).2 β
        rw [ih.1 m hm (by omega) γ, map_zero, map_zero]
      · constructor
        · intro h0
          rw [sphereGen, hker0] at h0
          rcases h0 with h | h
          · have h1 := congrArg (evalPt (inclEq 0 spherePos0)) h
            rw [evalPt_pullback] at h1
            have hpe : projEq 0 (inclEq 0 spherePos0) = spherePos0 :=
              congrFun (congrArg DFunLike.coe (projEq_comp_inclEq 0)) spherePos0
            rw [hpe] at h1
            change evalPt spherePos0 g0 = 0 at h1
            rw [evalPt_g0_pos] at h1; exact one_ne_zero h1
          · have h1 := congrArg (evalPt (inclEq 0 sphereNeg0)) h
            rw [evalPt_pullback] at h1
            have hpe : projEq 0 (inclEq 0 sphereNeg0) = sphereNeg0 :=
              congrFun (congrArg DFunLike.coe (projEq_comp_inclEq 0)) sphereNeg0
            rw [hpe] at h1
            change evalPt sphereNeg0 g0 = evalPt (inclEq 0 sphereNeg0) (oneCohom _) at h1
            rw [evalPt_g0_neg, evalPt_one] at h1; exact zero_ne_one h1
        · intro α
          obtain ⟨β, rfl⟩ := hdelta_surj 0 α
          obtain ⟨γ, rfl⟩ := (pullback_projEq_bijective 0 0).2 β
          rw [cohom0_sphere0_eq γ]
          have h10 : mv_delta (isClosed_capPos 0) (isClosed_capNeg 0) (interior_capPos_union_capNeg 0)
              (pullback (projEq 0) (oneCohom (Sphere 0))) = 0 := by
            rw [pullback_oneCohom, hker0]; exact Or.inr rfl
          split_ifs <;> simp [sphereGen, h10, cohom_add_self]
    | succ m =>
      -- Sphere (m + 2)
      haveI hPCeq : PathConnectedSpace (Sphere (m + 1)) := pathConnected_sphere_succ m
      have hCohom1 : ∀ α : Cohom 1 (Sphere (m + 2)), α = 0 := fun α => by
        obtain ⟨β, rfl⟩ := hdelta_surj 0 α
        obtain ⟨γ, rfl⟩ := (pullback_projEq_bijective (m + 1) 0).2 β
        rw [cohom0_eq_const_of_pathConnected (northPole m) γ]
        split_ifs
        · simp
        · rw [pullback_oneCohom, mv_exact_at_inter]
          exact ⟨oneCohom _, 0, by simp [pullback_oneCohom]⟩
      refine ⟨fun k hk hne α => ?_, fun _ => ?_⟩
      · cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => exact hCohom1 α
          | succ k'' =>
            obtain ⟨β, rfl⟩ := hdelta_surj (k'' + 1) α
            obtain ⟨γ, rfl⟩ := (pullback_projEq_bijective (m + 1) (k'' + 1)).2 β
            rw [ih.1 (k'' + 1) (by omega) (by omega) γ, map_zero, map_zero]
      · constructor
        · intro h0
          rw [sphereGen] at h0
          have h1 : pullback (projEq (m + 1)) (sphereGen (m + 1)) = 0 :=
            hdelta_inj_succ m (by simpa using h0)
          have h2 : sphereGen (m + 1) = 0 :=
            (pullback_projEq_bijective (m + 1) (m + 1)).1 (by simpa using h1)
          exact (ih.2 (by omega)).1 h2
        · intro α
          obtain ⟨β, rfl⟩ := hdelta_surj (m + 1) α
          obtain ⟨γ, rfl⟩ := (pullback_projEq_bijective (m + 1) (m + 1)).2 β
          rcases (ih.2 (by omega)).2 γ with rfl | rfl
          · left; simp
          · right; rfl

lemma sphere_cohom_zero {n k : ℕ} (hk : 1 ≤ k) (hne : k ≠ n) (α : Cohom k (Sphere n)) :
    α = 0 := (sphere_cohom_all n).1 k hk hne α

lemma sphere_gen_ne_zero {n : ℕ} (hn : 1 ≤ n) : sphereGen n ≠ 0 :=
  ((sphere_cohom_all n).2 hn).1

lemma sphere_cohom_dichotomy {n : ℕ} (hn : 1 ≤ n) (α : Cohom n (Sphere n)) :
    α = 0 ∨ α = sphereGen n := ((sphere_cohom_all n).2 hn).2 α

/- Torus S¹ × S¹: cup product nontriviality and multiplication formula -/

abbrev Torus := Sphere 1 × Sphere 1

def torusPr₁ : C(Torus, Sphere 1) := ⟨Prod.fst, continuous_fst⟩
def torusPr₂ : C(Torus, Sphere 1) := ⟨Prod.snd, continuous_snd⟩

noncomputable def torusBase : Sphere 1 := (inclEq 0 spherePos0).1

noncomputable def torusIota₁ : C(Sphere 1, Torus) :=
  ⟨fun u => (u, torusBase), continuous_id.prodMk continuous_const⟩

noncomputable def torusIota₂ : C(Sphere 1, Torus) :=
  ⟨fun v => (torusBase, v), continuous_const.prodMk continuous_id⟩

def torusK₁ : Set Torus := {p | p.1 ∈ capPos 0}
def torusK₂ : Set Torus := {p | p.1 ∈ capNeg 0}

lemma isClosed_torusK₁ : IsClosed torusK₁ := (isClosed_capPos 0).preimage continuous_fst
lemma isClosed_torusK₂ : IsClosed torusK₂ := (isClosed_capNeg 0).preimage continuous_fst

lemma interior_torusK_union : interior torusK₁ ∪ interior torusK₂ = Set.univ := by
  ext ⟨u, v⟩; simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hu : u ∈ interior (capPos 0) ∪ interior (capNeg 0) := by
    rw [interior_capPos_union_capNeg]; trivial
  rcases hu with h1 | h2
  · left
    rw [mem_interior]
    refine ⟨Prod.fst ⁻¹' interior (capPos 0), ?_, isOpen_interior.preimage continuous_fst, h1⟩
    intro p hp; exact interior_subset (s := capPos 0) hp
  · right
    rw [mem_interior]
    refine ⟨Prod.fst ⁻¹' interior (capNeg 0), ?_, isOpen_interior.preimage continuous_fst, h2⟩
    intro p hp; exact interior_subset (s := capNeg 0) hp

lemma torus_cup_ne_zero :
    cupCohom (pullback torusPr₁ (sphereGen 1)) (pullback torusPr₂ (sphereGen 1)) ≠ 0 := by
  let f₁₂ : C(↥(torusK₁ ∩ torusK₂), ↥(capPos 0 ∩ capNeg 0)) :=
    ⟨fun p => ⟨p.1.1, p.2.1, p.2.2⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hnat : pullback torusPr₁ (sphereGen 1) =
      mv_delta isClosed_torusK₁ isClosed_torusK₂ interior_torusK_union
        (pullback f₁₂ (pullback (projEq 0) g0)) :=
    mv_delta_natural isClosed_torusK₁ isClosed_torusK₂ interior_torusK_union
      (isClosed_capPos 0) (isClosed_capNeg 0) (interior_capPos_union_capNeg 0)
      torusPr₁ (fun _ h => h) (fun _ h => h) (pullback (projEq 0) g0)
  rw [hnat, mv_delta_cup_01]
  intro h0
  obtain ⟨α₁, α₂, hα⟩ := (mv_exact_at_inter isClosed_torusK₁ isClosed_torusK₂
    interior_torusK_union _).mp h0
  let ιPos : C(Sphere 1, ↥(torusK₁ ∩ torusK₂)) :=
    ⟨fun v => ⟨((inclEq 0 spherePos0).1, v), (inclEq 0 spherePos0).2.1, (inclEq 0 spherePos0).2.2⟩,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let ιNeg : C(Sphere 1, ↥(torusK₁ ∩ torusK₂)) :=
    ⟨fun v => ⟨((inclEq 0 sphereNeg0).1, v), (inclEq 0 sphereNeg0).2.1, (inclEq 0 sphereNeg0).2.2⟩,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩
  -- Both j₁ ∘ ιPos ~ j₁ ∘ ιNeg (since capPos 0 is contractible) and j₂ ∘ ιPos ~ j₂ ∘ ιNeg
  have hH₁ : ContinuousMap.Homotopic ((interToLeft torusK₁ torusK₂).comp ιPos)
      ((interToLeft torusK₁ torusK₂).comp ιNeg) := by
    haveI := pathConnected_of_contractible _ (capPos_contractible 0)
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (⟨(inclEq 0 spherePos0).1, (inclEq 0 spherePos0).2.1⟩ : ↥(capPos 0))
      (⟨(inclEq 0 sphereNeg0).1, (inclEq 0 sphereNeg0).2.1⟩ : ↥(capPos 0))
    refine ⟨{
      toContinuousMap := ⟨fun x => ⟨((γ x.1).1, x.2), (γ x.1).2⟩,
        (((continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).prodMk continuous_snd).subtype_mk _)⟩
      map_zero_left := fun v => Subtype.ext (Prod.ext (congrArg Subtype.val γ.source) rfl)
      map_one_left := fun v => Subtype.ext (Prod.ext (congrArg Subtype.val γ.target) rfl) }⟩
  have hH₂ : ContinuousMap.Homotopic ((interToRight torusK₁ torusK₂).comp ιPos)
      ((interToRight torusK₁ torusK₂).comp ιNeg) := by
    haveI := pathConnected_of_contractible _ (capNeg_contractible 0)
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (⟨(inclEq 0 spherePos0).1, (inclEq 0 spherePos0).2.2⟩ : ↥(capNeg 0))
      (⟨(inclEq 0 sphereNeg0).1, (inclEq 0 sphereNeg0).2.2⟩ : ↥(capNeg 0))
    refine ⟨{
      toContinuousMap := ⟨fun x => ⟨((γ x.1).1, x.2), (γ x.1).2⟩,
        (((continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).prodMk continuous_snd).subtype_mk _)⟩
      map_zero_left := fun v => Subtype.ext (Prod.ext (congrArg Subtype.val γ.source) rfl)
      map_one_left := fun v => Subtype.ext (Prod.ext (congrArg Subtype.val γ.target) rfl) }⟩
  have heq_pos_neg : pullback ιPos (pullback (interToLeft torusK₁ torusK₂) α₁ +
        pullback (interToRight torusK₁ torusK₂) α₂) =
      pullback ιNeg (pullback (interToLeft torusK₁ torusK₂) α₁ +
        pullback (interToRight torusK₁ torusK₂) α₂) := by
    rw [map_add, map_add, ← pullback_comp, ← pullback_comp, ← pullback_comp, ← pullback_comp,
        pullback_eq_of_homotopic hH₁, pullback_eq_of_homotopic hH₂]
  rw [hα] at heq_pos_neg
  rw [pullback_cupCohom, pullback_cupCohom] at heq_pos_neg
  have h1Pos : pullback ιPos (pullback f₁₂ (pullback (projEq 0) g0)) = oneCohom (Sphere 1) := by
    haveI := pathConnected_sphere_succ 0
    rw [cohom0_eq_const_of_pathConnected torusBase (pullback ιPos (pullback f₁₂ (pullback (projEq 0) g0)))]
    have hev : evalPt torusBase (pullback ιPos (pullback f₁₂ (pullback (projEq 0) g0))) = 1 := by
      rw [evalPt_pullback, evalPt_pullback, evalPt_pullback]
      have hpe : projEq 0 (f₁₂ (ιPos torusBase)) = spherePos0 :=
        congrFun (congrArg DFunLike.coe (projEq_comp_inclEq 0)) spherePos0
      rw [hpe, evalPt_g0_pos]
    simp [hev]
  have h1Neg : pullback ιNeg (pullback f₁₂ (pullback (projEq 0) g0)) = 0 := by
    haveI := pathConnected_sphere_succ 0
    rw [cohom0_eq_const_of_pathConnected torusBase (pullback ιNeg (pullback f₁₂ (pullback (projEq 0) g0)))]
    have hev : evalPt torusBase (pullback ιNeg (pullback f₁₂ (pullback (projEq 0) g0))) = 0 := by
      rw [evalPt_pullback, evalPt_pullback, evalPt_pullback]
      have hpe : projEq 0 (f₁₂ (ιNeg torusBase)) = sphereNeg0 :=
        congrFun (congrArg DFunLike.coe (projEq_comp_inclEq 0)) sphereNeg0
      rw [hpe, evalPt_g0_neg]
    simp [hev]
  have h2Pos : pullback ιPos (pullback (inclSub (torusK₁ ∩ torusK₂)) (pullback torusPr₂ (sphereGen 1))) =
      sphereGen 1 := by
    rw [← pullback_comp, ← pullback_comp]
    have : torusPr₂.comp ((inclSub (torusK₁ ∩ torusK₂)).comp ιPos) = ContinuousMap.id (Sphere 1) := by
      ext v i; rfl
    rw [this, pullback_id]
  rw [h1Pos, h1Neg, h2Pos, cupCohom_one_left_1, cupCohom_zero_left] at heq_pos_neg
  exact sphere_gen_ne_zero (by omega : 1 ≤ 1) heq_pos_neg

def torusMulConj : C(Torus, Sphere 1) where
  toFun p :=
    let v : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![p.1.1 0 * p.2.1 0 + p.1.1 1 * p.2.1 1, p.1.1 1 * p.2.1 0 - p.1.1 0 * p.2.1 1]
    ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h1 : (p.1.1 0) ^ 2 + (p.1.1 1) ^ 2 = 1 := by
          have h := mem_sphere_zero_iff_norm.mp p.1.2
          have h' : ‖p.1.1‖ ^ 2 = 1 := by rw [h, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h'
          simpa [Real.norm_eq_abs, sq_abs] using h'
        have h2 : (p.2.1 0) ^ 2 + (p.2.1 1) ^ 2 = 1 := by
          have h := mem_sphere_zero_iff_norm.mp p.2.2
          have h' : ‖p.2.1‖ ^ 2 = 1 := by rw [h, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h'
          simpa [Real.norm_eq_abs, sq_abs] using h'
        simp only [v, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith
      nlinarith [norm_nonneg v]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · have c0 : Continuous fun p : Torus => p.1.1 0 :=
        (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
      have c1 : Continuous fun p : Torus => p.1.1 1 :=
        (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)
      have d0 : Continuous fun p : Torus => p.2.1 0 :=
        (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
      have d1 : Continuous fun p : Torus => p.2.1 1 :=
        (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
      exact (c0.mul d0).add (c1.mul d1)
    · have c0 : Continuous fun p : Torus => p.1.1 0 :=
        (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
      have c1 : Continuous fun p : Torus => p.1.1 1 :=
        (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)
      have d0 : Continuous fun p : Torus => p.2.1 0 :=
        (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
      have d1 : Continuous fun p : Torus => p.2.1 1 :=
        (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
      exact (c1.mul d0).sub (c0.mul d1)

lemma torus_mulConj_pullback :
    pullback torusMulConj (sphereGen 1) =
      pullback torusPr₁ (sphereGen 1) + pullback torusPr₂ (sphereGen 1) := by
  let δ : Cohom 1 Torus :=
    pullback torusMulConj (sphereGen 1) + pullback torusPr₁ (sphereGen 1) + pullback torusPr₂ (sphereGen 1)
  suffices hδ : δ = 0 by
    rw [cohom_eq_iff_add_eq_zero]
    simpa [δ, add_assoc] using hδ
  -- Check pullback along torusIota₂ is 0
  have hι2 : pullback torusIota₂ δ = 0 := by
    have hcomp1 : torusPr₁.comp torusIota₂ = ContinuousMap.const (Sphere 1) torusBase := rfl
    have hcomp2 : torusPr₂.comp torusIota₂ = ContinuousMap.id (Sphere 1) := rfl
    have hinv_invol : (torusMulConj.comp torusIota₂).comp (torusMulConj.comp torusIota₂) =
        ContinuousMap.id (Sphere 1) := by
      ext v i
      have hb0 : torusBase.1 0 = 1 := by
        change Fin.snoc (α := fun _ => ℝ) spherePos0.1 (0 : ℝ) (0 : Fin 1).castSucc = 1
        rw [Fin.snoc_castSucc]; simp [spherePos0]
      have hb1 : torusBase.1 1 = 0 := by
        change Fin.snoc (α := fun _ => ℝ) spherePos0.1 (0 : ℝ) (Fin.last 1) = 0
        rw [Fin.snoc_last]
      fin_cases i
      · change (torusBase.1 0 * (torusBase.1 0 * v.1 0 + torusBase.1 1 * v.1 1) +
            torusBase.1 1 * (torusBase.1 1 * v.1 0 - torusBase.1 0 * v.1 1)) = v.1 0
        rw [hb0, hb1]; ring
      · change (torusBase.1 1 * (torusBase.1 0 * v.1 0 + torusBase.1 1 * v.1 1) -
            torusBase.1 0 * (torusBase.1 1 * v.1 0 - torusBase.1 0 * v.1 1)) = v.1 1
        rw [hb0, hb1]; ring
    have hinv_bij : Function.Bijective (pullback (n := 1) (torusMulConj.comp torusIota₂)) :=
      cohom_iso_of_homotopyEquiv _ _ (by rw [hinv_invol]) (by rw [hinv_invol])
    have hinv_gen : pullback (torusMulConj.comp torusIota₂) (sphereGen 1) = sphereGen 1 := by
      rcases sphere_cohom_dichotomy (by omega : 1 ≤ 1)
          (pullback (torusMulConj.comp torusIota₂) (sphereGen 1)) with h | h
      · exact absurd (hinv_bij.1 (by simpa using h)) (sphere_gen_ne_zero (by omega : 1 ≤ 1))
      · exact h
    simp only [δ, map_add, ← pullback_comp, hcomp1, hcomp2, pullback_id, hinv_gen]
    have hconst : pullback (ContinuousMap.const (Sphere 1) torusBase) (sphereGen 1) = 0 := by
      let c₁ : C(Sphere 1, PUnit) := ContinuousMap.const _ PUnit.unit
      let c₂ : C(PUnit, Sphere 1) := ContinuousMap.const _ torusBase
      have : ContinuousMap.const (Sphere 1) torusBase = c₂.comp c₁ := rfl
      rw [this, pullback_comp, cohom_eq_zero_of_punit (pullback c₂ (sphereGen 1)), map_zero]
    rw [hconst, add_zero, cohom_add_self]
  have hK1 : pullback (inclSub torusK₁) δ = 0 := by
    haveI : CompactSpace ↥torusK₁ := isCompact_iff_compactSpace.mp isClosed_torusK₁.isCompact
    haveI := pathConnected_of_contractible _ (capPos_contractible 0)
    obtain ⟨H⟩ := capPos_contractible 0
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (⟨northPole 0, northPole_mem_capPos 0⟩ : ↥(capPos 0))
      (⟨torusBase, (inclEq 0 spherePos0).2.1⟩ : ↥(capPos 0))
    let r₁ : C(↥torusK₁, Sphere 1) := ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
    have hhom1 : ContinuousMap.Homotopic (inclSub torusK₁) (torusIota₂.comp r₁) := by
      have hA : ContinuousMap.Homotopic (inclSub torusK₁)
          (⟨fun p => (northPole 0, p.1.2), continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)⟩ :
            C(↥torusK₁, Torus)) := ⟨{
        toContinuousMap := ⟨fun x => ((H (x.1, ⟨x.2.1.1, x.2.2⟩)).1, x.2.1.2),
          (continuous_subtype_val.comp (H.continuous.comp
            (continuous_fst.prodMk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
        map_zero_left := fun p => Prod.ext (congrArg Subtype.val (H.apply_zero ⟨p.1.1, p.2⟩)) rfl
        map_one_left := fun p => Prod.ext (congrArg Subtype.val (H.apply_one ⟨p.1.1, p.2⟩)) rfl }⟩
      have hB : ContinuousMap.Homotopic
          (⟨fun p => (northPole 0, p.1.2), continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)⟩ :
            C(↥torusK₁, Torus)) (torusIota₂.comp r₁) := ⟨{
        toContinuousMap := ⟨fun x => ((γ x.1).1, x.2.1.2),
          (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
        map_zero_left := fun p => Prod.ext (congrArg Subtype.val γ.source) rfl
        map_one_left := fun p => Prod.ext (congrArg Subtype.val γ.target) rfl }⟩
      exact hA.trans hB
    rw [pullback_eq_of_homotopic hhom1, pullback_comp, hι2, map_zero]
  have hK2 : pullback (inclSub torusK₂) δ = 0 := by
    haveI : CompactSpace ↥torusK₂ := isCompact_iff_compactSpace.mp isClosed_torusK₂.isCompact
    haveI := pathConnected_of_contractible _ (capNeg_contractible 0)
    obtain ⟨H⟩ := capNeg_contractible 0
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (⟨southPole 0, southPole_mem_capNeg 0⟩ : ↥(capNeg 0))
      (⟨torusBase, (inclEq 0 spherePos0).2.2⟩ : ↥(capNeg 0))
    let r₂ : C(↥torusK₂, Sphere 1) := ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
    have hhom2 : ContinuousMap.Homotopic (inclSub torusK₂) (torusIota₂.comp r₂) := by
      have hA : ContinuousMap.Homotopic (inclSub torusK₂)
          (⟨fun p => (southPole 0, p.1.2), continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)⟩ :
            C(↥torusK₂, Torus)) := ⟨{
        toContinuousMap := ⟨fun x => ((H (x.1, ⟨x.2.1.1, x.2.2⟩)).1, x.2.1.2),
          (continuous_subtype_val.comp (H.continuous.comp
            (continuous_fst.prodMk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
        map_zero_left := fun p => Prod.ext (congrArg Subtype.val (H.apply_zero ⟨p.1.1, p.2⟩)) rfl
        map_one_left := fun p => Prod.ext (congrArg Subtype.val (H.apply_one ⟨p.1.1, p.2⟩)) rfl }⟩
      have hB : ContinuousMap.Homotopic
          (⟨fun p => (southPole 0, p.1.2), continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)⟩ :
            C(↥torusK₂, Torus)) (torusIota₂.comp r₂) := ⟨{
        toContinuousMap := ⟨fun x => ((γ x.1).1, x.2.1.2),
          (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
        map_zero_left := fun p => Prod.ext (congrArg Subtype.val γ.source) rfl
        map_one_left := fun p => Prod.ext (congrArg Subtype.val γ.target) rfl }⟩
      exact hA.trans hB
    rw [pullback_eq_of_homotopic hhom2, pullback_comp, hι2, map_zero]
  obtain ⟨β, hβ⟩ := mv_exact_at_X isClosed_torusK₁ isClosed_torusK₂ interior_torusK_union δ hK1 hK2
  let f₁₂ : C(↥(torusK₁ ∩ torusK₂), ↥(capPos 0 ∩ capNeg 0)) :=
    ⟨fun p => ⟨p.1.1, p.2.1, p.2.2⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let s₁₂ : C(↥(capPos 0 ∩ capNeg 0), ↥(torusK₁ ∩ torusK₂)) :=
    ⟨fun q => ⟨(q.1, torusBase), q.2.1, q.2.2⟩,
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)⟩
  have hβ_factor : β = pullback f₁₂ (pullback s₁₂ β) := by
    haveI : CompactSpace ↥(torusK₁ ∩ torusK₂) :=
      isCompact_iff_compactSpace.mp (isClosed_torusK₁.inter isClosed_torusK₂).isCompact
    haveI := pathConnected_sphere_succ 0
    induction β using Quotient.inductionOn with | _ b =>
    rw [cohom_eq_iff_add_eq_zero]
    change mkCohom (b.1 + pullbackCochain f₁₂ (pullbackCochain s₁₂ b.1)) _ = 0
    rw [cohom_eq_zero_iff]
    refine ⟨{Set.univ}, by simp, by simp, fun x _ => ?_⟩
    have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
    rw [hx]
    simp only [Pi.add_apply, pullbackCochain]
    have hjoin : Joined (x 0) (s₁₂ (f₁₂ (x 0))) := by
      obtain ⟨γ⟩ := PathConnectedSpace.joined (x 0).1.2 torusBase
      exact ⟨{
        toFun := fun t => ⟨((x 0).1.1, γ t), (x 0).2.1, (x 0).2.2⟩
        continuous_toFun := (continuous_const.prodMk γ.continuous).subtype_mk _
        source' := Subtype.ext (Prod.ext rfl γ.source)
        target' := Subtype.ext (Prod.ext rfl γ.target) }⟩
    obtain ⟨γ⟩ := hjoin
    have hev := evalPt_eq_of_joined γ (mkCohom b.1 b.2)
    change b.1 (fun _ => x 0) = b.1 (fun _ => s₁₂ (f₁₂ (x 0))) at hev
    have hcomp : (s₁₂ ∘ f₁₂ ∘ fun _ : Fin 1 => x 0) = fun _ => s₁₂ (f₁₂ (x 0)) := rfl
    rw [hcomp, ← hev]
    exact zmod2_add_self _
  have hδ_pr1 : δ = pullback torusPr₁ (mv_delta (isClosed_capPos 0) (isClosed_capNeg 0)
      (interior_capPos_union_capNeg 0) (pullback s₁₂ β)) := by
    have hnat := mv_delta_natural isClosed_torusK₁ isClosed_torusK₂ interior_torusK_union
      (isClosed_capPos 0) (isClosed_capNeg 0) (interior_capPos_union_capNeg 0)
      torusPr₁ (fun _ h => h) (fun _ h => h) (pullback s₁₂ β)
    have hf12 : (⟨fun p => ⟨torusPr₁ p.1, p.2.1, p.2.2⟩,
        (torusPr₁.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        C(↥(torusK₁ ∩ torusK₂), ↥(capPos 0 ∩ capNeg 0))) = f₁₂ := rfl
    rw [hf12] at hnat
    calc δ = mv_delta isClosed_torusK₁ isClosed_torusK₂ interior_torusK_union β := hβ.symm
      _ = mv_delta isClosed_torusK₁ isClosed_torusK₂ interior_torusK_union (pullback f₁₂ (pullback s₁₂ β)) := by
          rw [← hβ_factor]
      _ = pullback torusPr₁ (mv_delta (isClosed_capPos 0) (isClosed_capNeg 0)
            (interior_capPos_union_capNeg 0) (pullback s₁₂ β)) := hnat.symm
  have hι1 : pullback torusIota₁ δ = 0 := by
    have hcomp1 : torusPr₁.comp torusIota₁ = ContinuousMap.id (Sphere 1) := rfl
    have hcomp2 : torusPr₂.comp torusIota₁ = ContinuousMap.const (Sphere 1) torusBase := rfl
    have hcompM : torusMulConj.comp torusIota₁ = ContinuousMap.id (Sphere 1) := by
      ext u i
      have hb0 : torusBase.1 0 = 1 := by
        change Fin.snoc (α := fun _ => ℝ) spherePos0.1 (0 : ℝ) (0 : Fin 1).castSucc = 1
        rw [Fin.snoc_castSucc]; simp [spherePos0]
      have hb1 : torusBase.1 1 = 0 := by
        change Fin.snoc (α := fun _ => ℝ) spherePos0.1 (0 : ℝ) (Fin.last 1) = 0
        rw [Fin.snoc_last]
      fin_cases i
      · change u.1 0 * torusBase.1 0 + u.1 1 * torusBase.1 1 = u.1 0
        rw [hb0, hb1]; ring
      · change u.1 1 * torusBase.1 0 - u.1 0 * torusBase.1 1 = u.1 1
        rw [hb0, hb1]; ring
    simp only [δ, map_add, ← pullback_comp, hcomp1, hcomp2, hcompM, pullback_id]
    have hconst : pullback (ContinuousMap.const (Sphere 1) torusBase) (sphereGen 1) = 0 := by
      let c₁ : C(Sphere 1, PUnit) := ContinuousMap.const _ PUnit.unit
      let c₂ : C(PUnit, Sphere 1) := ContinuousMap.const _ torusBase
      have : ContinuousMap.const (Sphere 1) torusBase = c₂.comp c₁ := rfl
      rw [this, pullback_comp, cohom_eq_zero_of_punit (pullback c₂ (sphereGen 1)), map_zero]
    rw [hconst, add_zero, cohom_add_self]
  have hγ0 : mv_delta (isClosed_capPos 0) (isClosed_capNeg 0) (interior_capPos_union_capNeg 0)
      (pullback s₁₂ β) = 0 := by
    have h1 := congrArg (pullback torusIota₁) hδ_pr1
    rw [hι1, ← pullback_comp] at h1
    have hcomp1 : torusPr₁.comp torusIota₁ = ContinuousMap.id (Sphere 1) := rfl
    rw [hcomp1, pullback_id] at h1
    exact h1.symm
  rw [hδ_pr1, hγ0, map_zero]

end SpheresAndTorus

/- ============================================================================
   PART 6: HOPF MAP, MAPPING CONE, SUSPENSION, STEENROD SQUARE & π₄(S³) ≠ 0
   ============================================================================ -/

section HopfAndCone

open OMA.S_mo_257665 (Sphere)
open scoped Topology unitInterval

/- 6A. Hopf map S³ → S² and Heegaard splitting S³ = T₁ ∪ T₂ -/

lemma sphere1_sq_sum (u : Sphere 1) : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  have h : ‖u.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma sphere3_sq_sum (p : Sphere 3) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
  have h : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

noncomputable def hopf : C(Sphere 3, Sphere 2) where
  toFun p :=
    let v : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![2 * (p.1 0 * p.1 2 + p.1 1 * p.1 3),
          2 * (p.1 1 * p.1 2 - p.1 0 * p.1 3),
          (p.1 0 ^ 2 + p.1 1 ^ 2) - (p.1 2 ^ 2 + p.1 3 ^ 2)]
    ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hp := sphere3_sq_sum p
        simp only [v, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        nlinarith
      nlinarith [norm_nonneg v]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have c0 : Continuous fun p : Sphere 3 => p.1 0 := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have c1 : Continuous fun p : Sphere 3 => p.1 1 := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have c2 : Continuous fun p : Sphere 3 => p.1 2 := (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
    have c3 : Continuous fun p : Sphere 3 => p.1 3 := (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val
    fin_cases i
    · exact continuous_const.mul ((c0.mul c2).add (c1.mul c3))
    · exact continuous_const.mul ((c1.mul c2).sub (c0.mul c3))
    · exact ((c0.pow 2).add (c1.pow 2)).sub ((c2.pow 2).add (c3.pow 2))

def hopfT₁ : Set (Sphere 3) := hopf ⁻¹' capPos 1
def hopfT₂ : Set (Sphere 3) := hopf ⁻¹' capNeg 1

lemma isClosed_hopfT₁ : IsClosed hopfT₁ := (isClosed_capPos 1).preimage hopf.continuous
lemma isClosed_hopfT₂ : IsClosed hopfT₂ := (isClosed_capNeg 1).preimage hopf.continuous

lemma compact_hopfT₁ : CompactSpace ↥hopfT₁ :=
  isCompact_iff_compactSpace.mp isClosed_hopfT₁.isCompact
lemma compact_hopfT₂ : CompactSpace ↥hopfT₂ :=
  isCompact_iff_compactSpace.mp isClosed_hopfT₂.isCompact
lemma compact_hopfT₁₂ : CompactSpace ↥(hopfT₁ ∩ hopfT₂) :=
  isCompact_iff_compactSpace.mp (isClosed_hopfT₁.inter isClosed_hopfT₂).isCompact

lemma interior_hopfT_union : interior hopfT₁ ∪ interior hopfT₂ = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hp : hopf p ∈ interior (capPos 1) ∪ interior (capNeg 1) := by
    rw [interior_capPos_union_capNeg]; trivial
  rcases hp with h1 | h2
  · left; rw [mem_interior]
    exact ⟨hopf ⁻¹' interior (capPos 1), fun q hq => interior_subset (s := capPos 1) hq,
      isOpen_interior.preimage hopf.continuous, h1⟩
  · right; rw [mem_interior]
    exact ⟨hopf ⁻¹' interior (capNeg 1), fun q hq => interior_subset (s := capNeg 1) hq,
      isOpen_interior.preimage hopf.continuous, h2⟩

lemma hopfT₁_norm1_ge (p : ↥hopfT₁) : (1 / 4 : ℝ) ≤ p.1.1 0 ^ 2 + p.1.1 1 ^ 2 := by
  have h1 : -(1 / 2 : ℝ) ≤ (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) - (p.1.1 2 ^ 2 + p.1.1 3 ^ 2) := p.2
  have h2 := sphere3_sq_sum p.1
  linarith

lemma hopfT₂_norm2_ge (p : ↥hopfT₂) : (1 / 4 : ℝ) ≤ p.1.1 2 ^ 2 + p.1.1 3 ^ 2 := by
  have h1 : (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) - (p.1.1 2 ^ 2 + p.1.1 3 ^ 2) ≤ 1 / 2 := p.2
  have h2 := sphere3_sq_sum p.1
  linarith

noncomputable def core₁ : C(Sphere 1, ↥hopfT₁) where
  toFun u :=
    let v : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hu := sphere1_sq_sum u
        simp only [v, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        linarith
      nlinarith [norm_nonneg v]
    ⟨⟨v, hv⟩, by
      change -(1 / 2 : ℝ) ≤ (v 0 ^ 2 + v 1 ^ 2) - (v 2 ^ 2 + v 3 ^ 2)
      have hu := sphere1_sq_sum u
      simp only [v, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    · exact continuous_const
    · exact continuous_const

noncomputable def retract₁ : C(↥hopfT₁, Sphere 1) where
  toFun p :=
    let r := Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by linarith [hopfT₁_norm1_ge p])
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1.1 0 / r, p.1.1 1 / r]
    ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hrsq : r ^ 2 = p.1.1 0 ^ 2 + p.1.1 1 ^ 2 :=
          Real.sq_sqrt (by linarith [hopfT₁_norm1_ge p])
        simp only [v, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow, div_pow, ← add_div, ← hrsq, div_self (pow_ne_zero 2 hr.ne')]
      nlinarith [norm_nonneg v]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have c0 : Continuous fun p : ↥hopfT₁ => p.1.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_subtype_val)
    have c1 : Continuous fun p : ↥hopfT₁ => p.1.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)
    have cr : Continuous fun p : ↥hopfT₁ => Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) :=
      Real.continuous_sqrt.comp ((c0.pow 2).add (c1.pow 2))
    have hne : ∀ p : ↥hopfT₁, Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) ≠ 0 :=
      fun p => (Real.sqrt_pos.mpr (by linarith [hopfT₁_norm1_ge p])).ne'
    fin_cases i
    · exact c0.div cr hne
    · exact c1.div cr hne

lemma retract₁_comp_core₁ : retract₁.comp core₁ = ContinuousMap.id (Sphere 1) := by
  ext u i
  have hu := sphere1_sq_sum u
  have hsr : Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) = 1 := by rw [hu, Real.sqrt_one]
  fin_cases i
  · change u.1 0 / Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) = u.1 0; rw [hsr, div_one]
  · change u.1 1 / Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) = u.1 1; rw [hsr, div_one]

lemma core₁_comp_retract₁_homotopic :
    ContinuousMap.Homotopic (core₁.comp retract₁) (ContinuousMap.id ↥hopfT₁) := by
  let raw : I × ↥hopfT₁ → EuclideanSpace ℝ (Fin 4) := fun x =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![x.2.1.1 0, x.2.1.1 1, (x.1 : ℝ) * x.2.1.1 2, (x.1 : ℝ) * x.2.1.1 3]
  have hraw_cont : Continuous raw := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have ct : Continuous fun x : I × ↥hopfT₁ => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cp : ∀ j : Fin 4, Continuous fun x : I × ↥hopfT₁ => x.2.1.1 j := fun j =>
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    fin_cases i
    · exact cp 0
    · exact cp 1
    · exact ct.mul (cp 2)
    · exact ct.mul (cp 3)
  have hraw_sq : ∀ x : I × ↥hopfT₁, ‖raw x‖ ^ 2 =
      (x.2.1.1 0 ^ 2 + x.2.1.1 1 ^ 2) + (x.1 : ℝ) ^ 2 * (x.2.1.1 2 ^ 2 + x.2.1.1 3 ^ 2) := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [raw, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hraw_pos : ∀ x, 0 < ‖raw x‖ := fun x => by
    have hge := hopfT₁_norm1_ge x.2
    have hsq := hraw_sq x
    have hpos : 0 < ‖raw x‖ ^ 2 := by nlinarith [sq_nonneg (x.1 : ℝ), sq_nonneg (x.2.1.1 2), sq_nonneg (x.2.1.1 3)]
    nlinarith [norm_nonneg (raw x)]
  have hmem_s : ∀ x, ‖raw x‖⁻¹ • raw x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hraw_pos x).ne']
  have hmem_T : ∀ x, (⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩ : Sphere 3) ∈ hopfT₁ := fun x => by
    change -(1 / 2 : ℝ) ≤ ((‖raw x‖⁻¹ • raw x) 0 ^ 2 + (‖raw x‖⁻¹ • raw x) 1 ^ 2) -
      ((‖raw x‖⁻¹ • raw x) 2 ^ 2 + (‖raw x‖⁻¹ • raw x) 3 ^ 2)
    have hsum := sphere3_sq_sum ⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩
    have hle1 : ‖raw x‖ ^ 2 ≤ 1 := by
      have hp := sphere3_sq_sum x.2.1
      have ht : (x.1 : ℝ) ^ 2 ≤ 1 := by nlinarith [x.1.2.1, x.1.2.2]
      rw [hraw_sq x]; nlinarith [sq_nonneg (x.2.1.1 2), sq_nonneg (x.2.1.1 3)]
    have h01 : (‖raw x‖⁻¹ • raw x) 0 ^ 2 + (‖raw x‖⁻¹ • raw x) 1 ^ 2 =
        (x.2.1.1 0 ^ 2 + x.2.1.1 1 ^ 2) / ‖raw x‖ ^ 2 := by
      simp only [raw, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, mul_pow, inv_pow, ← mul_add, inv_mul_eq_div]
    have hge14 : (1 / 4 : ℝ) ≤ (x.2.1.1 0 ^ 2 + x.2.1.1 1 ^ 2) / ‖raw x‖ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (hraw_pos x))]
      nlinarith [hopfT₁_norm1_ge x.2]
    linarith
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩, hmem_T x⟩,
      (((hraw_cont.norm.inv₀ fun x => (hraw_pos x).ne').smul hraw_cont).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext; ext i
      have hsq : ‖raw (0, p)‖ ^ 2 = p.1.1 0 ^ 2 + p.1.1 1 ^ 2 := by
        rw [hraw_sq (0, p)]; simp
      have hnorm : ‖raw (0, p)‖ = Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      fin_cases i
      · change ‖raw (0, p)‖⁻¹ * p.1.1 0 = p.1.1 0 / Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2)
        rw [hnorm, inv_mul_eq_div]
      · change ‖raw (0, p)‖⁻¹ * p.1.1 1 = p.1.1 1 / Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2)
        rw [hnorm, inv_mul_eq_div]
      · change ‖raw (0, p)‖⁻¹ * ((0 : ℝ) * p.1.1 2) = 0; ring
      · change ‖raw (0, p)‖⁻¹ * ((0 : ℝ) * p.1.1 3) = 0; ring
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      have h1 : raw (1, p) = p.1.1 := by
        ext i; fin_cases i <;> simp [raw]
      change ‖raw (1, p)‖⁻¹ • raw (1, p) = p.1.1
      rw [h1, mem_sphere_zero_iff_norm.mp p.1.2, inv_one, one_smul] }⟩

noncomputable def core₂ : C(Sphere 1, ↥hopfT₂) where
  toFun v :=
    let w : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, v.1 0, v.1 1]
    have hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hv := sphere1_sq_sum v
        simp only [w, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        linarith
      nlinarith [norm_nonneg w]
    ⟨⟨w, hw⟩, by
      change (w 0 ^ 2 + w 1 ^ 2) - (w 2 ^ 2 + w 3 ^ 2) ≤ 1 / 2
      have hv := sphere1_sq_sum v
      simp only [w, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val

noncomputable def retract₂ : C(↥hopfT₂, Sphere 1) where
  toFun p :=
    let r := Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by linarith [hopfT₂_norm2_ge p])
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1.1 2 / r, p.1.1 3 / r]
    ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hrsq : r ^ 2 = p.1.1 2 ^ 2 + p.1.1 3 ^ 2 :=
          Real.sq_sqrt (by linarith [hopfT₂_norm2_ge p])
        simp only [v, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow, div_pow, ← add_div, ← hrsq, div_self (pow_ne_zero 2 hr.ne')]
      nlinarith [norm_nonneg v]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have c2 : Continuous fun p : ↥hopfT₂ => p.1.1 2 :=
      (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_subtype_val)
    have c3 : Continuous fun p : ↥hopfT₂ => p.1.1 3 :=
      (PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp continuous_subtype_val)
    have cr : Continuous fun p : ↥hopfT₂ => Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2) :=
      Real.continuous_sqrt.comp ((c2.pow 2).add (c3.pow 2))
    have hne : ∀ p : ↥hopfT₂, Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2) ≠ 0 :=
      fun p => (Real.sqrt_pos.mpr (by linarith [hopfT₂_norm2_ge p])).ne'
    fin_cases i
    · exact c2.div cr hne
    · exact c3.div cr hne

lemma retract₂_comp_core₂ : retract₂.comp core₂ = ContinuousMap.id (Sphere 1) := by
  ext v i
  have hv := sphere1_sq_sum v
  have hsr : Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2) = 1 := by rw [hv, Real.sqrt_one]
  fin_cases i
  · change v.1 0 / Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2) = v.1 0; rw [hsr, div_one]
  · change v.1 1 / Real.sqrt (v.1 0 ^ 2 + v.1 1 ^ 2) = v.1 1; rw [hsr, div_one]

lemma core₂_comp_retract₂_homotopic :
    ContinuousMap.Homotopic (core₂.comp retract₂) (ContinuousMap.id ↥hopfT₂) := by
  let raw : I × ↥hopfT₂ → EuclideanSpace ℝ (Fin 4) := fun x =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![(x.1 : ℝ) * x.2.1.1 0, (x.1 : ℝ) * x.2.1.1 1, x.2.1.1 2, x.2.1.1 3]
  have hraw_cont : Continuous raw := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have ct : Continuous fun x : I × ↥hopfT₂ => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cp : ∀ j : Fin 4, Continuous fun x : I × ↥hopfT₂ => x.2.1.1 j := fun j =>
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    fin_cases i
    · exact ct.mul (cp 0)
    · exact ct.mul (cp 1)
    · exact cp 2
    · exact cp 3
  have hraw_sq : ∀ x : I × ↥hopfT₂, ‖raw x‖ ^ 2 =
      (x.1 : ℝ) ^ 2 * (x.2.1.1 0 ^ 2 + x.2.1.1 1 ^ 2) + (x.2.1.1 2 ^ 2 + x.2.1.1 3 ^ 2) := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [raw, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hraw_pos : ∀ x, 0 < ‖raw x‖ := fun x => by
    have hge := hopfT₂_norm2_ge x.2
    have hsq := hraw_sq x
    have hpos : 0 < ‖raw x‖ ^ 2 := by nlinarith [sq_nonneg (x.1 : ℝ), sq_nonneg (x.2.1.1 0), sq_nonneg (x.2.1.1 1)]
    nlinarith [norm_nonneg (raw x)]
  have hmem_s : ∀ x, ‖raw x‖⁻¹ • raw x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hraw_pos x).ne']
  have hmem_T : ∀ x, (⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩ : Sphere 3) ∈ hopfT₂ := fun x => by
    change ((‖raw x‖⁻¹ • raw x) 0 ^ 2 + (‖raw x‖⁻¹ • raw x) 1 ^ 2) -
      ((‖raw x‖⁻¹ • raw x) 2 ^ 2 + (‖raw x‖⁻¹ • raw x) 3 ^ 2) ≤ 1 / 2
    have hsum := sphere3_sq_sum ⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩
    have hle1 : ‖raw x‖ ^ 2 ≤ 1 := by
      have hp := sphere3_sq_sum x.2.1
      have ht : (x.1 : ℝ) ^ 2 ≤ 1 := by nlinarith [x.1.2.1, x.1.2.2]
      rw [hraw_sq x]; nlinarith [sq_nonneg (x.2.1.1 0), sq_nonneg (x.2.1.1 1)]
    have h23 : (‖raw x‖⁻¹ • raw x) 2 ^ 2 + (‖raw x‖⁻¹ • raw x) 3 ^ 2 =
        (x.2.1.1 2 ^ 2 + x.2.1.1 3 ^ 2) / ‖raw x‖ ^ 2 := by
      simp only [raw, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [mul_pow, mul_pow, inv_pow, ← mul_add, inv_mul_eq_div]
    have hge14 : (1 / 4 : ℝ) ≤ (x.2.1.1 2 ^ 2 + x.2.1.1 3 ^ 2) / ‖raw x‖ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (hraw_pos x))]
      nlinarith [hopfT₂_norm2_ge x.2]
    linarith
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩, hmem_T x⟩,
      (((hraw_cont.norm.inv₀ fun x => (hraw_pos x).ne').smul hraw_cont).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext; ext i
      have hsq : ‖raw (0, p)‖ ^ 2 = p.1.1 2 ^ 2 + p.1.1 3 ^ 2 := by
        rw [hraw_sq (0, p)]; simp
      have hnorm : ‖raw (0, p)‖ = Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      fin_cases i
      · change ‖raw (0, p)‖⁻¹ * ((0 : ℝ) * p.1.1 0) = 0; ring
      · change ‖raw (0, p)‖⁻¹ * ((0 : ℝ) * p.1.1 1) = 0; ring
      · change ‖raw (0, p)‖⁻¹ * p.1.1 2 = p.1.1 2 / Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2)
        rw [hnorm, inv_mul_eq_div]
      · change ‖raw (0, p)‖⁻¹ * p.1.1 3 = p.1.1 3 / Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2)
        rw [hnorm, inv_mul_eq_div]
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext
      have h1 : raw (1, p) = p.1.1 := by
        ext i; fin_cases i <;> simp [raw]
      change ‖raw (1, p)‖⁻¹ • raw (1, p) = p.1.1
      rw [h1, mem_sphere_zero_iff_norm.mp p.1.2, inv_one, one_smul] }⟩

lemma cohom_hopfT₁_eq_zero {k : ℕ} (hk : 2 ≤ k) (x : Cohom k ↥hopfT₁) : x = 0 := by
  haveI := compact_hopfT₁
  have hbij := cohom_iso_of_homotopyEquiv (n := k) core₁ retract₁
    core₁_comp_retract₁_homotopic (by rw [retract₁_comp_core₁])
  apply hbij.1
  rw [map_zero]
  exact (sphere_cohom_all 1).1 k (by omega) (by omega) _

lemma cohom_hopfT₂_eq_zero {k : ℕ} (hk : 2 ≤ k) (x : Cohom k ↥hopfT₂) : x = 0 := by
  haveI := compact_hopfT₂
  have hbij := cohom_iso_of_homotopyEquiv (n := k) core₂ retract₂
    core₂_comp_retract₂_homotopic (by rw [retract₂_comp_core₂])
  apply hbij.1
  rw [map_zero]
  exact (sphere_cohom_all 1).1 k (by omega) (by omega) _

noncomputable def clifford : C(Torus, ↥(hopfT₁ ∩ hopfT₂)) where
  toFun uv :=
    let s := Real.sqrt 2
    have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let v : EuclideanSpace ℝ (Fin 4) :=
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![uv.1.1 0 / s, uv.1.1 1 / s, uv.2.1 0 / s, uv.2.1 1 / s]
    have h01 : v 0 ^ 2 + v 1 ^ 2 = 1 / 2 := by
      have hu := sphere1_sq_sum uv.1
      simp only [v, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_pow, div_pow, ← add_div, hu, hs2]
    have h23 : v 2 ^ 2 + v 3 ^ 2 = 1 / 2 := by
      have hv := sphere1_sq_sum uv.2
      simp only [v, WithLp.equiv_symm_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [div_pow, div_pow, ← add_div, hv, hs2]
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]; linarith
      nlinarith [norm_nonneg v]
    ⟨⟨v, hv⟩,
      by change -(1 / 2 : ℝ) ≤ (v 0 ^ 2 + v 1 ^ 2) - (v 2 ^ 2 + v 3 ^ 2); linarith,
      by change (v 0 ^ 2 + v 1 ^ 2) - (v 2 ^ 2 + v 3 ^ 2) ≤ 1 / 2; linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have u0 : Continuous fun uv : Torus => uv.1.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
    have u1 : Continuous fun uv : Torus => uv.1.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)
    have v0 : Continuous fun uv : Torus => uv.2.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    have v1 : Continuous fun uv : Torus => uv.2.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    · exact u0.div_const _
    · exact u1.div_const _
    · exact v0.div_const _
    · exact v1.div_const _

noncomputable def retract₁₂ : C(↥(hopfT₁ ∩ hopfT₂), Torus) :=
  ⟨fun p => (retract₁ ⟨p.1, p.2.1⟩, retract₂ ⟨p.1, p.2.2⟩),
    (retract₁.continuous.comp (interToLeft hopfT₁ hopfT₂).continuous).prodMk
      (retract₂.continuous.comp (interToRight hopfT₁ hopfT₂).continuous)⟩

lemma retract₁₂_comp_clifford : retract₁₂.comp clifford = ContinuousMap.id Torus := by
  ext uv i
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hu := sphere1_sq_sum uv.1
    have hsum : (uv.1.1 0 / Real.sqrt 2) ^ 2 + (uv.1.1 1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, div_pow, ← add_div, hu, div_pow, one_pow]
    have hsr : Real.sqrt ((uv.1.1 0 / Real.sqrt 2) ^ 2 + (uv.1.1 1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
      rw [hsum, Real.sqrt_sq (by positivity)]
    fin_cases i
    · change (uv.1.1 0 / Real.sqrt 2) / Real.sqrt ((uv.1.1 0 / Real.sqrt 2) ^ 2 + (uv.1.1 1 / Real.sqrt 2) ^ 2) = uv.1.1 0
      rw [hsr, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hs.ne']
    · change (uv.1.1 1 / Real.sqrt 2) / Real.sqrt ((uv.1.1 0 / Real.sqrt 2) ^ 2 + (uv.1.1 1 / Real.sqrt 2) ^ 2) = uv.1.1 1
      rw [hsr, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hs.ne']
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hv := sphere1_sq_sum uv.2
    have hsum : (uv.2.1 0 / Real.sqrt 2) ^ 2 + (uv.2.1 1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, div_pow, ← add_div, hv, div_pow, one_pow]
    have hsr : Real.sqrt ((uv.2.1 0 / Real.sqrt 2) ^ 2 + (uv.2.1 1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
      rw [hsum, Real.sqrt_sq (by positivity)]
    fin_cases i
    · change (uv.2.1 0 / Real.sqrt 2) / Real.sqrt ((uv.2.1 0 / Real.sqrt 2) ^ 2 + (uv.2.1 1 / Real.sqrt 2) ^ 2) = uv.2.1 0
      rw [hsr, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hs.ne']
    · change (uv.2.1 1 / Real.sqrt 2) / Real.sqrt ((uv.2.1 0 / Real.sqrt 2) ^ 2 + (uv.2.1 1 / Real.sqrt 2) ^ 2) = uv.2.1 1
      rw [hsr, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hs.ne']

lemma clifford_comp_retract₁₂_homotopic :
    ContinuousMap.Homotopic (clifford.comp retract₁₂) (ContinuousMap.id ↥(hopfT₁ ∩ hopfT₂)) := by
  let rz : ↥(hopfT₁ ∩ hopfT₂) → ℝ := fun p => Real.sqrt (p.1.1 0 ^ 2 + p.1.1 1 ^ 2)
  let rw_ : ↥(hopfT₁ ∩ hopfT₂) → ℝ := fun p => Real.sqrt (p.1.1 2 ^ 2 + p.1.1 3 ^ 2)
  let a : I × ↥(hopfT₁ ∩ hopfT₂) → ℝ := fun x => (1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rz x.2
  let b : I × ↥(hopfT₁ ∩ hopfT₂) → ℝ := fun x => (1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rw_ x.2
  have hrz_pos : ∀ p, 0 < rz p := fun p => Real.sqrt_pos.mpr (by linarith [hopfT₁_norm1_ge ⟨p.1, p.2.1⟩])
  have hrw_pos : ∀ p, 0 < rw_ p := fun p => Real.sqrt_pos.mpr (by linarith [hopfT₂_norm2_ge ⟨p.1, p.2.2⟩])
  have hrz_sq : ∀ p, rz p ^ 2 = p.1.1 0 ^ 2 + p.1.1 1 ^ 2 := fun p =>
    Real.sq_sqrt (by linarith [hopfT₁_norm1_ge ⟨p.1, p.2.1⟩])
  have hrw_sq : ∀ p, rw_ p ^ 2 = p.1.1 2 ^ 2 + p.1.1 3 ^ 2 := fun p =>
    Real.sq_sqrt (by linarith [hopfT₂_norm2_ge ⟨p.1, p.2.2⟩])
  have hrz_le : ∀ p, rz p ≤ Real.sqrt 3 * rw_ p := fun p => by
    have h1 := hopfT₁_norm1_ge ⟨p.1, p.2.1⟩
    have h2 := hopfT₂_norm2_ge ⟨p.1, p.2.2⟩
    have hp := sphere3_sq_sum p.1
    have hsq : rz p ^ 2 ≤ (Real.sqrt 3 * rw_ p) ^ 2 := by
      rw [hrz_sq, mul_pow, Real.sq_sqrt (by norm_num), hrw_sq]; linarith
    have hnn : 0 ≤ Real.sqrt 3 * rw_ p := mul_nonneg (Real.sqrt_nonneg 3) (hrw_pos p).le
    nlinarith [hrz_pos p, hnn]
  have hrw_le : ∀ p, rw_ p ≤ Real.sqrt 3 * rz p := fun p => by
    have h1 := hopfT₁_norm1_ge ⟨p.1, p.2.1⟩
    have h2 := hopfT₂_norm2_ge ⟨p.1, p.2.2⟩
    have hp := sphere3_sq_sum p.1
    have hsq : rw_ p ^ 2 ≤ (Real.sqrt 3 * rz p) ^ 2 := by
      rw [hrw_sq, mul_pow, Real.sq_sqrt (by norm_num), hrz_sq]; linarith
    have hnn : 0 ≤ Real.sqrt 3 * rz p := mul_nonneg (Real.sqrt_nonneg 3) (hrz_pos p).le
    nlinarith [hrw_pos p, hnn]
  have ha_pos : ∀ x, 0 < a x := fun x => by
    have hrz := hrz_pos x.2
    have ht0 := x.1.2.1; have ht1 := x.1.2.2
    change 0 < (1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rz x.2
    by_cases h0 : (x.1 : ℝ) = 0
    · rw [h0]; simp
    · have hpos : 0 < (x.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1 : 0 ≤ (1 - (x.1 : ℝ)) / Real.sqrt 2 := div_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg 2)
      nlinarith
  have hb_pos : ∀ x, 0 < b x := fun x => by
    have hrw := hrw_pos x.2
    have ht0 := x.1.2.1; have ht1 := x.1.2.2
    change 0 < (1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rw_ x.2
    by_cases h0 : (x.1 : ℝ) = 0
    · rw [h0]; simp
    · have hpos : 0 < (x.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1 : 0 ≤ (1 - (x.1 : ℝ)) / Real.sqrt 2 := div_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg 2)
      nlinarith
  let raw : I × ↥(hopfT₁ ∩ hopfT₂) → EuclideanSpace ℝ (Fin 4) := fun x =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![a x / rz x.2 * x.2.1.1 0, a x / rz x.2 * x.2.1.1 1,
        b x / rw_ x.2 * x.2.1.1 2, b x / rw_ x.2 * x.2.1.1 3]
  have hraw_cont : Continuous raw := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have ct : Continuous fun x : I × ↥(hopfT₁ ∩ hopfT₂) => (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have cp : ∀ j : Fin 4, Continuous fun x : I × ↥(hopfT₁ ∩ hopfT₂) => x.2.1.1 j := fun j =>
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have crz : Continuous fun x : I × ↥(hopfT₁ ∩ hopfT₂) => rz x.2 :=
      Real.continuous_sqrt.comp (((cp 0).pow 2).add ((cp 1).pow 2))
    have crw : Continuous fun x : I × ↥(hopfT₁ ∩ hopfT₂) => rw_ x.2 :=
      Real.continuous_sqrt.comp (((cp 2).pow 2).add ((cp 3).pow 2))
    have ca : Continuous a := ((continuous_const.sub ct).div_const _).add (ct.mul crz)
    have cb : Continuous b := ((continuous_const.sub ct).div_const _).add (ct.mul crw)
    fin_cases i
    · exact (ca.div crz fun x => (hrz_pos x.2).ne').mul (cp 0)
    · exact (ca.div crz fun x => (hrz_pos x.2).ne').mul (cp 1)
    · exact (cb.div crw fun x => (hrw_pos x.2).ne').mul (cp 2)
    · exact (cb.div crw fun x => (hrw_pos x.2).ne').mul (cp 3)
  have h01 : ∀ x, raw x 0 ^ 2 + raw x 1 ^ 2 = a x ^ 2 := fun x => by
    simp only [raw, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (a x / rz x.2 * x.2.1.1 0) ^ 2 + (a x / rz x.2 * x.2.1.1 1) ^ 2 =
        a x ^ 2 / rz x.2 ^ 2 * (x.2.1.1 0 ^ 2 + x.2.1.1 1 ^ 2) := by ring
    rw [this, ← hrz_sq x.2, div_mul_cancel₀ _ (pow_ne_zero 2 (hrz_pos x.2).ne')]
  have h23 : ∀ x, raw x 2 ^ 2 + raw x 3 ^ 2 = b x ^ 2 := fun x => by
    simp only [raw, WithLp.equiv_symm_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have : (b x / rw_ x.2 * x.2.1.1 2) ^ 2 + (b x / rw_ x.2 * x.2.1.1 3) ^ 2 =
        b x ^ 2 / rw_ x.2 ^ 2 * (x.2.1.1 2 ^ 2 + x.2.1.1 3 ^ 2) := by ring
    rw [this, ← hrw_sq x.2, div_mul_cancel₀ _ (pow_ne_zero 2 (hrw_pos x.2).ne')]
  have hraw_sq : ∀ x, ‖raw x‖ ^ 2 = a x ^ 2 + b x ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h01 x, h23 x]
  have hraw_pos : ∀ x, 0 < ‖raw x‖ := fun x => by
    have hpos : 0 < ‖raw x‖ ^ 2 := by
      rw [hraw_sq x]; exact add_pos (sq_pos_of_pos (ha_pos x)) (sq_pos_of_pos (hb_pos x))
    nlinarith [norm_nonneg (raw x)]
  have hmem_s : ∀ x, ‖raw x‖⁻¹ • raw x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hraw_pos x).ne']
  have hmem_T : ∀ x, (⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩ : Sphere 3) ∈ hopfT₁ ∩ hopfT₂ := fun x => by
    have hsq3 : Real.sqrt 3 ≥ 1 := by
      have : (1 : ℝ) ≤ 3 := by norm_num
      have h := Real.sqrt_le_sqrt this; simpa using h
    have ha_le : a x ≤ Real.sqrt 3 * b x := by
      have ht0 := x.1.2.1; have ht1 := x.1.2.2
      have h1 : (1 - (x.1 : ℝ)) / Real.sqrt 2 ≤ Real.sqrt 3 * ((1 - (x.1 : ℝ)) / Real.sqrt 2) := by
        have hnn : 0 ≤ (1 - (x.1 : ℝ)) / Real.sqrt 2 := div_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg 2)
        nlinarith
      have h2 : (x.1 : ℝ) * rz x.2 ≤ Real.sqrt 3 * ((x.1 : ℝ) * rw_ x.2) := by
        have := mul_le_mul_of_nonneg_left (hrz_le x.2) ht0; linarith
      change (1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rz x.2 ≤
        Real.sqrt 3 * ((1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rw_ x.2)
      linarith
    have hb_le : b x ≤ Real.sqrt 3 * a x := by
      have ht0 := x.1.2.1; have ht1 := x.1.2.2
      have h1 : (1 - (x.1 : ℝ)) / Real.sqrt 2 ≤ Real.sqrt 3 * ((1 - (x.1 : ℝ)) / Real.sqrt 2) := by
        have hnn : 0 ≤ (1 - (x.1 : ℝ)) / Real.sqrt 2 := div_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg 2)
        nlinarith
      have h2 : (x.1 : ℝ) * rw_ x.2 ≤ Real.sqrt 3 * ((x.1 : ℝ) * rz x.2) := by
        have := mul_le_mul_of_nonneg_left (hrw_le x.2) ht0; linarith
      change (1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rw_ x.2 ≤
        Real.sqrt 3 * ((1 - (x.1 : ℝ)) / Real.sqrt 2 + (x.1 : ℝ) * rz x.2)
      linarith
    have ha2_le : a x ^ 2 ≤ 3 * b x ^ 2 := by
      have h := mul_self_le_mul_self (ha_pos x).le ha_le
      have h3 : (Real.sqrt 3 * b x) ^ 2 = 3 * b x ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hb2_le : b x ^ 2 ≤ 3 * a x ^ 2 := by
      have h := mul_self_le_mul_self (hb_pos x).le hb_le
      have h3 : (Real.sqrt 3 * a x) ^ 2 = 3 * a x ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hdiff : ((‖raw x‖⁻¹ • raw x) 0 ^ 2 + (‖raw x‖⁻¹ • raw x) 1 ^ 2) -
        ((‖raw x‖⁻¹ • raw x) 2 ^ 2 + (‖raw x‖⁻¹ • raw x) 3 ^ 2) =
        (a x ^ 2 - b x ^ 2) / (a x ^ 2 + b x ^ 2) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hlhs : (‖raw x‖⁻¹ * raw x 0) ^ 2 + (‖raw x‖⁻¹ * raw x 1) ^ 2 -
          ((‖raw x‖⁻¹ * raw x 2) ^ 2 + (‖raw x‖⁻¹ * raw x 3) ^ 2) =
          ‖raw x‖⁻¹ ^ 2 * ((raw x 0 ^ 2 + raw x 1 ^ 2) - (raw x 2 ^ 2 + raw x 3 ^ 2)) := by ring
      rw [hlhs, h01 x, h23 x, inv_pow, hraw_sq x, inv_mul_eq_div]
    have hab_pos : 0 < a x ^ 2 + b x ^ 2 := add_pos (sq_pos_of_pos (ha_pos x)) (sq_pos_of_pos (hb_pos x))
    constructor
    · change -(1 / 2 : ℝ) ≤ ((‖raw x‖⁻¹ • raw x) 0 ^ 2 + (‖raw x‖⁻¹ • raw x) 1 ^ 2) -
        ((‖raw x‖⁻¹ • raw x) 2 ^ 2 + (‖raw x‖⁻¹ • raw x) 3 ^ 2)
      rw [hdiff, le_div_iff₀ hab_pos]; linarith
    · change ((‖raw x‖⁻¹ • raw x) 0 ^ 2 + (‖raw x‖⁻¹ • raw x) 1 ^ 2) -
        ((‖raw x‖⁻¹ • raw x) 2 ^ 2 + (‖raw x‖⁻¹ • raw x) 3 ^ 2) ≤ 1 / 2
      rw [hdiff, div_le_iff₀ hab_pos]; linarith
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨⟨‖raw x‖⁻¹ • raw x, hmem_s x⟩, hmem_T x⟩,
      (((hraw_cont.norm.inv₀ fun x => (hraw_pos x).ne').smul hraw_cont).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext; ext i
      have ha0 : a (0, p) = 1 / Real.sqrt 2 := by simp [a]
      have hb0 : b (0, p) = 1 / Real.sqrt 2 := by simp [b]
      have hnorm : ‖raw (0, p)‖ = 1 := by
        have hsq : ‖raw (0, p)‖ ^ 2 = 1 := by
          rw [hraw_sq (0, p), ha0, hb0, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [norm_nonneg (raw (0, p))]
      fin_cases i
      · change ‖raw (0, p)‖⁻¹ * (a (0, p) / rz p * p.1.1 0) = (p.1.1 0 / rz p) / Real.sqrt 2
        rw [hnorm, inv_one, one_mul, ha0]; ring
      · change ‖raw (0, p)‖⁻¹ * (a (0, p) / rz p * p.1.1 1) = (p.1.1 1 / rz p) / Real.sqrt 2
        rw [hnorm, inv_one, one_mul, ha0]; ring
      · change ‖raw (0, p)‖⁻¹ * (b (0, p) / rw_ p * p.1.1 2) = (p.1.1 2 / rw_ p) / Real.sqrt 2
        rw [hnorm, inv_one, one_mul, hb0]; ring
      · change ‖raw (0, p)‖⁻¹ * (b (0, p) / rw_ p * p.1.1 3) = (p.1.1 3 / rw_ p) / Real.sqrt 2
        rw [hnorm, inv_one, one_mul, hb0]; ring
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext; ext i
      have ha1 : a (1, p) = rz p := by simp [a]
      have hb1 : b (1, p) = rw_ p := by simp [b]
      have hnorm : ‖raw (1, p)‖ = 1 := by
        have hsq : ‖raw (1, p)‖ ^ 2 = 1 := by
          rw [hraw_sq (1, p), ha1, hb1, hrz_sq p, hrw_sq p]; linarith [sphere3_sq_sum p.1]
        nlinarith [norm_nonneg (raw (1, p))]
      fin_cases i
      · change ‖raw (1, p)‖⁻¹ * (a (1, p) / rz p * p.1.1 0) = p.1.1 0
        rw [hnorm, inv_one, one_mul, ha1, div_self (hrz_pos p).ne', one_mul]
      · change ‖raw (1, p)‖⁻¹ * (a (1, p) / rz p * p.1.1 1) = p.1.1 1
        rw [hnorm, inv_one, one_mul, ha1, div_self (hrz_pos p).ne', one_mul]
      · change ‖raw (1, p)‖⁻¹ * (b (1, p) / rw_ p * p.1.1 2) = p.1.1 2
        rw [hnorm, inv_one, one_mul, hb1, div_self (hrw_pos p).ne', one_mul]
      · change ‖raw (1, p)‖⁻¹ * (b (1, p) / rw_ p * p.1.1 3) = p.1.1 3
        rw [hnorm, inv_one, one_mul, hb1, div_self (hrw_pos p).ne', one_mul] }⟩

noncomputable def hopf₁ : C(↥hopfT₁, ↥(capPos 1)) :=
  ⟨fun p => ⟨hopf p.1, p.2⟩, (hopf.continuous.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def hopf₂ : C(↥hopfT₂, ↥(capNeg 1)) :=
  ⟨fun p => ⟨hopf p.1, p.2⟩, (hopf.continuous.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def hopf₁₂ : C(↥(hopfT₁ ∩ hopfT₂), ↥(capPos 1 ∩ capNeg 1)) :=
  ⟨fun p => ⟨hopf p.1, p.2.1, p.2.2⟩, (hopf.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma projEq_hopf₁₂_clifford :
    (projEq 1).comp (hopf₁₂.comp clifford) = torusMulConj := by
  ext uv i
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdrop : dropLastVec (hopf (clifford uv).1).1 = (torusMulConj uv).1 := by
    ext j
    fin_cases j
    · change 2 * (uv.1.1 0 / Real.sqrt 2 * (uv.2.1 0 / Real.sqrt 2) +
        uv.1.1 1 / Real.sqrt 2 * (uv.2.1 1 / Real.sqrt 2)) =
        uv.1.1 0 * uv.2.1 0 + uv.1.1 1 * uv.2.1 1
      rw [div_mul_div_comm, div_mul_div_comm, hmul2]; ring
    · change 2 * (uv.1.1 1 / Real.sqrt 2 * (uv.2.1 0 / Real.sqrt 2) -
        uv.1.1 0 / Real.sqrt 2 * (uv.2.1 1 / Real.sqrt 2)) =
        uv.1.1 1 * uv.2.1 0 - uv.1.1 0 * uv.2.1 1
      rw [div_mul_div_comm, div_mul_div_comm, hmul2]; ring
  change (‖dropLastVec (hopf (clifford uv).1).1‖⁻¹ • dropLastVec (hopf (clifford uv).1).1) i = (torusMulConj uv).1 i
  rw [hdrop, mem_sphere_zero_iff_norm.mp (torusMulConj uv).2, inv_one, one_smul]

lemma retract₁_interToLeft_clifford :
    retract₁.comp ((interToLeft hopfT₁ hopfT₂).comp clifford) = torusPr₁ := by
  ext uv i
  have h := congrArg (fun p : Torus => p.1.1 i)
    (congrFun (congrArg DFunLike.coe retract₁₂_comp_clifford) uv)
  exact h

lemma retract₂_interToRight_clifford :
    retract₂.comp ((interToRight hopfT₁ hopfT₂).comp clifford) = torusPr₂ := by
  ext uv i
  have h := congrArg (fun p : Torus => p.2.1 i)
    (congrFun (congrArg DFunLike.coe retract₁₂_comp_clifford) uv)
  exact h

lemma hopf₁₂_pullback_eq :
    pullback hopf₁₂ (pullback (projEq 1) (sphereGen 1)) =
      pullback (interToLeft hopfT₁ hopfT₂) (pullback retract₁ (sphereGen 1)) +
      pullback (interToRight hopfT₁ hopfT₂) (pullback retract₂ (sphereGen 1)) := by
  haveI := compact_hopfT₁₂
  have hbij := cohom_iso_of_homotopyEquiv (n := 1) clifford retract₁₂
    clifford_comp_retract₁₂_homotopic (by rw [retract₁₂_comp_clifford])
  apply hbij.1
  rw [map_add, ← pullback_comp, ← pullback_comp, ← pullback_comp, ← pullback_comp,
      ← pullback_comp, ← pullback_comp, projEq_hopf₁₂_clifford, retract₁_interToLeft_clifford,
      retract₂_interToRight_clifford]
  exact torus_mulConj_pullback

lemma hopf_delta_cup_ne_zero :
    mv_delta isClosed_hopfT₁ isClosed_hopfT₂ interior_hopfT_union
      (cupCohom (pullback (interToLeft hopfT₁ hopfT₂) (pullback retract₁ (sphereGen 1)))
                (pullback hopf₁₂ (pullback (projEq 1) (sphereGen 1)))) ≠ 0 := by
  have heq : mv_delta isClosed_hopfT₁ isClosed_hopfT₂ interior_hopfT_union
      (cupCohom (pullback (interToLeft hopfT₁ hopfT₂) (pullback retract₁ (sphereGen 1)))
                (pullback hopf₁₂ (pullback (projEq 1) (sphereGen 1)))) =
      mv_delta isClosed_hopfT₁ isClosed_hopfT₂ interior_hopfT_union
      (cupCohom (pullback (interToLeft hopfT₁ hopfT₂) (pullback retract₁ (sphereGen 1)))
                (pullback (interToRight hopfT₁ hopfT₂) (pullback retract₂ (sphereGen 1)))) := by
    rw [hopf₁₂_pullback_eq, cupCohom_add_right, map_add, ← pullback_cupCohom,
        mv_delta_comp_left, zero_add]
  rw [heq]
  intro h0
  obtain ⟨α₁, α₂, hα⟩ := (mv_exact_at_inter isClosed_hopfT₁ isClosed_hopfT₂
    interior_hopfT_union _).mp h0
  have h1 : α₁ = 0 := cohom_hopfT₁_eq_zero (by omega) α₁
  have h2 : α₂ = 0 := cohom_hopfT₂_eq_zero (by omega) α₂
  rw [h1, h2, map_zero, map_zero, add_zero] at hα
  have hpb := congrArg (pullback clifford) hα
  rw [map_zero, pullback_cupCohom, ← pullback_comp, ← pullback_comp,
      ← pullback_comp, ← pullback_comp,
      retract₁_interToLeft_clifford, retract₂_interToRight_clifford] at hpb
  exact torus_cup_ne_zero hpb.symm

/- 6B. General quotient-product continuity (Whitehead's theorem for locally compact T) -/

lemma continuous_of_prod_quotient {T X Y : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace X] [TopologicalSpace Y] (s : Setoid X)
    (f : T × Quotient s → Y)
    (hf : Continuous (fun p : T × X => f (p.1, Quotient.mk s p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t₀, q₀⟩ hmem
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q₀
  have hpre : IsOpen ((fun p : T × X => f (p.1, Quotient.mk s p.2)) ⁻¹' U) :=
    hU.preimage hf
  have hslice : {t : T | f (t, Quotient.mk s x₀) ∈ U} ∈ 𝓝 t₀ := by
    have hopen : IsOpen {t : T | f (t, Quotient.mk s x₀) ∈ U} :=
      hU.preimage (hf.comp (continuous_id.prodMk continuous_const))
    exact hopen.mem_nhds hmem
  obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ := LocallyCompactSpace.local_compact_nhds t₀ _ hslice
  let W : Set (Quotient s) := {q | ∀ t ∈ K, f (t, q) ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_mem_nhds]
    intro x hx
    have htube : K ×ˢ ({x} : Set X) ⊆ (fun p : T × X => f (p.1, Quotient.mk s p.2)) ⁻¹' U := by
      rintro ⟨t, x'⟩ ⟨htK, rfl⟩; exact hx t htK
    obtain ⟨u, v, _, hv_open, hKu, hxv, huv⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton hpre htube
    refine Filter.mem_of_superset (hv_open.mem_nhds (hxv rfl)) (fun x' hx' t htK => ?_)
    exact huv (Set.mk_mem_prod (hKu htK) hx')
  have hqW : Quotient.mk s x₀ ∈ W := fun t htK => hK_sub htK
  refine Filter.mem_of_superset (prod_mem_nhds hK_nhds (hW_open.mem_nhds hqW)) ?_
  rintro ⟨t, q⟩ ⟨htK, hqW⟩
  exact hqW t htK

/- 6C. Compact Mapping Cone `MapCone f` and Hopf Invariant `x ∪ x ≠ 0` -/

def coneRel {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    B ⊕ (I × A) → B ⊕ (I × A) → Prop
  | Sum.inl b₁, Sum.inl b₂ => b₁ = b₂
  | Sum.inl b, Sum.inr (u, a) => u = 0 ∧ f a = b
  | Sum.inr (u, a), Sum.inl b => u = 0 ∧ f a = b
  | Sum.inr (u₁, a₁), Sum.inr (u₂, a₂) =>
      (u₁ = 1 ∧ u₂ = 1) ∨ (u₁ = 0 ∧ u₂ = 0 ∧ f a₁ = f a₂) ∨ (u₁ = u₂ ∧ a₁ = a₂)

def coneSetoid {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    Setoid (B ⊕ (I × A)) where
  r := coneRel f
  iseqv := {
    refl := fun x => by cases x with
      | inl b => rfl
      | inr p => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    symm := fun {x y} h => by
      cases x <;> cases y <;> simp only [coneRel] at h ⊢
      · exact h.symm
      · exact h
      · exact h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
    trans := fun {x y z} hxy hyz => by
      have h01 : (0 : I) ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num at this
      rcases x with b₁ | ⟨u₁, a₁⟩ <;> rcases y with b₂ | ⟨u₂, a₂⟩ <;> rcases z with b₃ | ⟨u₃, a₃⟩ <;>
        simp only [coneRel] at hxy hyz ⊢
      · exact hxy.trans hyz
      · subst hxy; exact hyz
      · rcases hxy with ⟨h1, h2⟩; rcases hyz with ⟨h3, h4⟩; exact h2.symm.trans h4
      · rcases hxy with ⟨h1, h2⟩
        rcases hyz with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
        · exact absurd (h1.symm.trans h3) h01
        · exact ⟨h4, h5.symm.trans h2⟩
        · subst h3; subst h4; exact ⟨h1, h2⟩
      · subst hyz; exact hxy
      · rcases hxy with ⟨h1, h2⟩; rcases hyz with ⟨h3, h4⟩
        exact Or.inr (Or.inl ⟨h1, h3, h2.trans h4.symm⟩)
      · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact absurd (hyz.1.symm.trans h2) h01
        · exact ⟨h1, h3.trans hyz.2⟩
        · subst h1; subst h2; exact hyz
      · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · rcases hyz with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
          · exact Or.inl ⟨h1, h4⟩
          · exact absurd (h3.symm.trans h2) h01
          · subst h3; exact Or.inl ⟨h1, h2⟩
        · rcases hyz with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
          · exact absurd (h2.symm.trans h4) h01
          · exact Or.inr (Or.inl ⟨h1, h5, h3.trans h6⟩)
          · subst h4; subst h5; exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
        · subst h1; subst h2; exact hyz }

abbrev MapCone {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Type :=
  Quotient (coneSetoid f)

instance compact_mapCone {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (f : C(A, B)) : CompactSpace (MapCone f) :=
  Quotient.compactSpace

def coneInl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(B, MapCone f) :=
  ⟨fun b => Quotient.mk (coneSetoid f) (Sum.inl b),
    continuous_quot_mk.comp continuous_inl⟩

def coneInr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(I × A, MapCone f) :=
  ⟨fun p => Quotient.mk (coneSetoid f) (Sum.inr p),
    continuous_quot_mk.comp continuous_inr⟩

def coneHeight {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(MapCone f, I) where
  toFun := Quotient.lift (fun x : B ⊕ (I × A) => match x with | Sum.inl _ => 0 | Sum.inr p => p.1)
    (fun x y h => by
      rcases x with b₁ | ⟨u₁, a₁⟩ <;> rcases y with b₂ | ⟨u₂, a₂⟩
      · rfl
      · exact h.1.symm
      · exact h.1
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, _⟩
        · rw [h1, h2]
        · rw [h1, h2]
        · rw [h1])
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sum_dom.mpr
    exact ⟨continuous_const, continuous_fst⟩

def coneBot {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Set (MapCone f) :=
  {x | (coneHeight f x : ℝ) ≤ 2 / 3}

def coneTop {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Set (MapCone f) :=
  {x | 1 / 3 ≤ (coneHeight f x : ℝ)}

def coneMid {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Set (MapCone f) :=
  coneBot f ∩ coneTop f

lemma isClosed_coneBot {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    IsClosed (coneBot f) :=
  isClosed_Iic.preimage (continuous_subtype_val.comp (coneHeight f).continuous)

lemma isClosed_coneTop {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    IsClosed (coneTop f) :=
  isClosed_Ici.preimage (continuous_subtype_val.comp (coneHeight f).continuous)

lemma interior_cone_union {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    interior (coneBot f) ∪ interior (coneTop f) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : (coneHeight f x : ℝ) < 2 / 3
  · left; rw [mem_interior]
    exact ⟨{y | (coneHeight f y : ℝ) < 2 / 3}, fun y hy => le_of_lt (show (coneHeight f y : ℝ) < 2 / 3 from hy),
      isOpen_Iio.preimage (continuous_subtype_val.comp (coneHeight f).continuous), h⟩
  · right; rw [mem_interior]
    have hgt : (1 / 3 : ℝ) < (coneHeight f x : ℝ) := by linarith
    exact ⟨{y | (1 / 3 : ℝ) < (coneHeight f y : ℝ)}, fun y hy => le_of_lt (show (1 / 3 : ℝ) < (coneHeight f y : ℝ) from hy),
      isOpen_Ioi.preimage (continuous_subtype_val.comp (coneHeight f).continuous), hgt⟩

lemma compact_coneBot {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (f : C(A, B)) : CompactSpace ↥(coneBot f) :=
  isCompact_iff_compactSpace.mp (isClosed_coneBot f).isCompact

lemma compact_coneTop {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (f : C(A, B)) : CompactSpace ↥(coneTop f) :=
  isCompact_iff_compactSpace.mp (isClosed_coneTop f).isCompact

lemma compact_coneMid {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (f : C(A, B)) : CompactSpace ↥(coneMid f) :=
  isCompact_iff_compactSpace.mp ((isClosed_coneBot f).inter (isClosed_coneTop f)).isCompact

def coneBotIncl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(B, ↥(coneBot f)) :=
  ⟨fun b => ⟨coneInl f b, by change (0 : ℝ) ≤ 2 / 3; norm_num⟩,
    (coneInl f).continuous.subtype_mk _⟩

noncomputable def coneBotRetract {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(↥(coneBot f), B) where
  toFun x :=
    match Classical.choose (Quotient.exists_rep x.1) with
    | Sum.inl b => b
    | Sum.inr (_, a) => f a
  continuous_toFun := by
    have hval : ∀ (y : B ⊕ (I × A)) (hy : Quotient.mk (coneSetoid f) y ∈ coneBot f),
        (match Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) y)) with
          | Sum.inl b => b | Sum.inr (_, a) => f a) =
        (match y with | Sum.inl b => b | Sum.inr (_, a) => f a) := by
      intro y hy
      have hrel : coneRel f (Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) y))) y :=
        Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (coneSetoid f) y)))
      rcases hc : Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) y)) with b₁ | ⟨u₁, a₁⟩ <;>
        rcases y with b₂ | ⟨u₂, a₂⟩ <;> rw [hc] at hrel <;> simp only [coneRel] at hrel ⊢
      · exact hrel
      · exact hrel.2.symm
      · exact hrel.2
      · rcases hrel with ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, h2⟩
        · exfalso
          have hu2 : (u₂ : ℝ) ≤ 2 / 3 := hy
          rw [h2] at hu2; norm_num at hu2
        · exact h3
        · rw [h2]
    rw [continuous_def]
    intro U hU
    let P : B ⊕ (I × A) → Prop := fun y =>
      match y with | Sum.inl b => b ∈ U | Sum.inr (u, a) => (u : ℝ) < 3 / 4 ∧ f a ∈ U
    have hP_resp : ∀ y₁ y₂, coneRel f y₁ y₂ → (P y₁ ↔ P y₂) := by
      intro y₁ y₂ h
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;> simp only [coneRel, P] at h ⊢
      · rw [h]
      · rcases h with ⟨rfl, rfl⟩; norm_num
      · rcases h with ⟨rfl, rfl⟩; norm_num
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
        · norm_num
        · rw [h3]
        · rfl
    let W : Set (MapCone f) := {x | Quotient.lift P (fun a b h => propext (hP_resp a b h)) x}
    have hW_open : IsOpen W := by
      rw [isOpen_coinduced]
      change IsOpen {y | P y}
      apply isOpen_sum_iff.mpr
      constructor
      · exact hU
      · exact (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)).inter
          (hU.preimage (f.continuous.comp continuous_snd))
    have hpre_eq : (fun x : ↥(coneBot f) =>
        match Classical.choose (Quotient.exists_rep x.1) with
        | Sum.inl b => b | Sum.inr (_, a) => f a) ⁻¹' U = Subtype.val ⁻¹' W := by
      ext ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      simp only [Set.mem_preimage, hval y hx, W, Set.mem_setOf_eq, Quotient.lift_mk]
      cases y with
      | inl b => rfl
      | inr p =>
        simp only [P]
        have hlt : (p.1 : ℝ) < 3 / 4 := by
          have : (p.1 : ℝ) ≤ 2 / 3 := hx
          linarith
        exact ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩
    rw [hpre_eq]
    exact hW_open.preimage continuous_subtype_val

lemma coneBotRetract_inl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (b : B) :
    coneBotRetract f (coneBotIncl f b) = b := by
  change (match Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inl b))) with
    | Sum.inl b' => b' | Sum.inr (_, a) => f a) = b
  have hrel : coneRel f (Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inl b)))) (Sum.inl b) :=
    Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inl b))))
  cases hc : Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inl b))) <;>
    rw [hc] at hrel
  · exact hrel
  · exact hrel.2

lemma coneBotRetract_inr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (u : I) (hu : (u : ℝ) ≤ 2 / 3) (a : A) :
    coneBotRetract f ⟨coneInr f (u, a), hu⟩ = f a := by
  change (match Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inr (u, a)))) with
    | Sum.inl b' => b' | Sum.inr (_, a') => f a') = f a
  have hrel : coneRel f (Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inr (u, a)))))
      (Sum.inr (u, a)) :=
    Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inr (u, a)))))
  rcases hc : Classical.choose (Quotient.exists_rep (Quotient.mk (coneSetoid f) (Sum.inr (u, a)))) with b' | ⟨u', a'⟩ <;>
    rw [hc] at hrel
  · exact hrel.2.symm
  · rcases hrel with ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, h2⟩
    · exfalso; rw [h2] at hu; norm_num at hu
    · exact h3
    · rw [h2]

lemma coneBotRetract_comp_incl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    (coneBotRetract f).comp (coneBotIncl f) = ContinuousMap.id B := by
  ext b; exact coneBotRetract_inl f b

lemma coneBot_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    ContinuousMap.Homotopic ((coneBotIncl f).comp (coneBotRetract f)) (ContinuousMap.id ↥(coneBot f)) := by
  let φ : I × I → I := fun p =>
    ⟨if (p.2 : ℝ) ≤ 2 / 3 then (p.1 : ℝ) * (p.2 : ℝ)
     else (2 / 3 : ℝ) * (p.1 : ℝ) + (1 - (2 / 3 : ℝ) * (p.1 : ℝ)) * (3 * (p.2 : ℝ) - 2),
      by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2; have hu0 := p.2.2.1; have hu1 := p.2.2.2
        split_ifs with h <;> constructor <;> nlinarith⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have ct : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le (ct.mul cu)
      ((continuous_const.mul ct).add ((continuous_const.sub (continuous_const.mul ct)).mul
        ((continuous_const.mul cu).sub continuous_const))) cu continuous_const ?_
    intro p hp; rw [hp]; ring
  have hφ0 : ∀ t : I, φ (t, 0) = 0 := fun t => by
    apply Subtype.ext; change (if (0 : ℝ) ≤ 2 / 3 then (t : ℝ) * 0 else _) = 0
    rw [if_pos (by norm_num), mul_zero]
  have hφ1 : ∀ t : I, φ (t, 1) = 1 := fun t => by
    apply Subtype.ext; change (if (1 : ℝ) ≤ 2 / 3 then _ else (2 / 3 : ℝ) * (t : ℝ) + (1 - (2 / 3 : ℝ) * (t : ℝ)) * (3 * 1 - 2)) = 1
    rw [if_neg (by norm_num)]; ring
  let G : I × MapCone f → MapCone f := fun p =>
    Quotient.liftOn p.2 (fun y => match y with
      | Sum.inl b => coneInl f b
      | Sum.inr (u, a) => coneInr f (φ (p.1, u), a))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;> simp only [coneRel] at h ⊢
        · rw [h]
        · rcases h with ⟨rfl, rfl⟩; rw [hφ0]; exact Quotient.sound ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩; rw [hφ0]; exact Quotient.sound ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · rw [hφ1]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
          · rw [hφ0]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, h3⟩))
          · rfl)
  have hG_cont : Continuous G := by
    apply continuous_of_prod_quotient (coneSetoid f) G
    let e : I × (B ⊕ (I × A)) ≃ₜ (I × B) ⊕ (I × (I × A)) := Homeomorph.prodSumDistrib
    let g₁ : I × B → MapCone f := fun q => coneInl f q.2
    let g₂ : I × (I × A) → MapCone f := fun q => coneInr f (φ (q.1, q.2.1), q.2.2)
    have hsum : (fun p : I × (B ⊕ (I × A)) => G (p.1, Quotient.mk (coneSetoid f) p.2)) =
        Sum.elim g₁ g₂ ∘ e := by
      ext ⟨t, y⟩; cases y <;> rfl
    rw [hsum]
    have hg₁ : Continuous g₁ := (coneInl f).continuous.comp continuous_snd
    have hg₂ : Continuous g₂ := (coneInr f).continuous.comp
      ((hφ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
    exact (hg₁.sumElim hg₂).comp e.continuous
  have hG_bot : ∀ (t : I) (x : ↥(coneBot f)), G (t, x.1) ∈ coneBot f := fun t ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    cases y with
    | inl b => change (0 : ℝ) ≤ 2 / 3; norm_num
    | inr p =>
      change (φ (t, p.1) : ℝ) ≤ 2 / 3
      have hp : (p.1 : ℝ) ≤ 2 / 3 := hx
      change (if (p.1 : ℝ) ≤ 2 / 3 then (t : ℝ) * (p.1 : ℝ) else _) ≤ 2 / 3
      rw [if_pos hp]; nlinarith [t.2.1, t.2.2, p.1.2.1]
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨G (x.1, x.2.1), hG_bot x.1 x.2⟩,
      (hG_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => change coneInl f b = coneInl f (coneBotRetract f (coneBotIncl f b)); rw [coneBotRetract_inl]
      | inr p =>
        have hp : (p.1 : ℝ) ≤ 2 / 3 := hx
        change coneInr f (φ (0, p.1), p.2) = coneInl f (coneBotRetract f ⟨coneInr f p, hx⟩)
        rw [coneBotRetract_inr f p.1 hp p.2]
        have h0 : φ (0, p.1) = 0 := by
          apply Subtype.ext; change (if (p.1 : ℝ) ≤ 2 / 3 then (0 : ℝ) * (p.1 : ℝ) else _) = 0
          rw [if_pos hp, zero_mul]
        rw [h0]; exact Quotient.sound ⟨rfl, rfl⟩
    map_one_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => rfl
      | inr p =>
        have hp : (p.1 : ℝ) ≤ 2 / 3 := hx
        change coneInr f (φ (1, p.1), p.2) = coneInr f p
        have h1 : φ (1, p.1) = p.1 := by
          apply Subtype.ext; change (if (p.1 : ℝ) ≤ 2 / 3 then (1 : ℝ) * (p.1 : ℝ) else _) = p.1
          rw [if_pos hp, one_mul]
        rw [h1] }⟩

lemma coneTop_contractible {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a₀ : A) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥(coneTop f))
      (ContinuousMap.const ↥(coneTop f) ⟨coneInr f (1, a₀), by change (1 / 3 : ℝ) ≤ 1; norm_num⟩) := by
  let ψ : I × I → I := fun p =>
    ⟨if (1 / 3 : ℝ) ≤ (p.2 : ℝ) then (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ)
     else 3 * (p.2 : ℝ) * ((1 - (p.1 : ℝ)) * (1 / 3 : ℝ) + (p.1 : ℝ)),
      by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2; have hu0 := p.2.2.1; have hu1 := p.2.2.2
        split_ifs with h <;> constructor <;> nlinarith⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    have ct : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le
      (((continuous_const.sub ct).mul cu).add ct)
      ((continuous_const.mul cu).mul (((continuous_const.sub ct).mul continuous_const).add ct))
      continuous_const cu ?_
    intro p hp; rw [← hp]; ring
  have hψ0 : ∀ t : I, ψ (t, 0) = 0 := fun t => by
    apply Subtype.ext; change (if (1 / 3 : ℝ) ≤ 0 then _ else 3 * 0 * _) = 0
    rw [if_neg (by norm_num)]; ring
  have hψ1 : ∀ t : I, ψ (t, 1) = 1 := fun t => by
    apply Subtype.ext; change (if (1 / 3 : ℝ) ≤ 1 then (1 - (t : ℝ)) * 1 + (t : ℝ) else _) = 1
    rw [if_pos (by norm_num)]; ring
  let G : I × MapCone f → MapCone f := fun p =>
    Quotient.liftOn p.2 (fun y => match y with
      | Sum.inl b => coneInl f b
      | Sum.inr (u, a) => coneInr f (ψ (p.1, u), a))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;> simp only [coneRel] at h ⊢
        · rw [h]
        · rcases h with ⟨rfl, rfl⟩; rw [hψ0]; exact Quotient.sound ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩; rw [hψ0]; exact Quotient.sound ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · rw [hψ1]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
          · rw [hψ0]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, h3⟩))
          · rfl)
  have hG_cont : Continuous G := by
    apply continuous_of_prod_quotient (coneSetoid f) G
    let e : I × (B ⊕ (I × A)) ≃ₜ (I × B) ⊕ (I × (I × A)) := Homeomorph.prodSumDistrib
    let g₁ : I × B → MapCone f := fun q => coneInl f q.2
    let g₂ : I × (I × A) → MapCone f := fun q => coneInr f (ψ (q.1, q.2.1), q.2.2)
    have hsum : (fun p : I × (B ⊕ (I × A)) => G (p.1, Quotient.mk (coneSetoid f) p.2)) =
        Sum.elim g₁ g₂ ∘ e := by
      ext ⟨t, y⟩; cases y <;> rfl
    rw [hsum]
    have hg₁ : Continuous g₁ := (coneInl f).continuous.comp continuous_snd
    have hg₂ : Continuous g₂ := (coneInr f).continuous.comp
      ((hψ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
    exact (hg₁.sumElim hg₂).comp e.continuous
  have hG_top : ∀ (t : I) (x : ↥(coneTop f)), G (t, x.1) ∈ coneTop f := fun t ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    cases y with
    | inl b => exfalso; change (1 / 3 : ℝ) ≤ 0 at hx; norm_num at hx
    | inr p =>
      have hp : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx
      change (1 / 3 : ℝ) ≤ (if (1 / 3 : ℝ) ≤ (p.1 : ℝ) then (1 - (t : ℝ)) * (p.1 : ℝ) + (t : ℝ) else _)
      rw [if_pos hp]; nlinarith [t.2.1, t.2.2]
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨G (x.1, x.2.1), hG_top x.1 x.2⟩,
      (hG_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => exfalso; change (1 / 3 : ℝ) ≤ 0 at hx; norm_num at hx
      | inr p =>
        have hp : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx
        change coneInr f (ψ (0, p.1), p.2) = coneInr f p
        have h0 : ψ (0, p.1) = p.1 := by
          apply Subtype.ext
          change (if (1 / 3 : ℝ) ≤ (p.1 : ℝ) then (1 - (0 : ℝ)) * (p.1 : ℝ) + (0 : ℝ) else _) = p.1
          rw [if_pos hp]; ring
        rw [h0]
    map_one_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => exfalso; change (1 / 3 : ℝ) ≤ 0 at hx; norm_num at hx
      | inr p =>
        have hp : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx
        change coneInr f (ψ (1, p.1), p.2) = coneInr f (1, a₀)
        have h1 : ψ (1, p.1) = 1 := by
          apply Subtype.ext
          change (if (1 / 3 : ℝ) ≤ (p.1 : ℝ) then (1 - (1 : ℝ)) * (p.1 : ℝ) + (1 : ℝ) else _) = 1
          rw [if_pos hp]; ring
        rw [h1]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩) }⟩

noncomputable def coneMidIncl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(A, ↥(coneMid f)) where
  toFun a := ⟨coneInr f (⟨1 / 2, by norm_num, by norm_num⟩, a),
      by change (1 / 2 : ℝ) ≤ 2 / 3; norm_num,
      by change (1 / 3 : ℝ) ≤ 1 / 2; norm_num⟩
  continuous_toFun :=
    ((coneInr f).continuous.comp ((continuous_const (y := (⟨1 / 2, by norm_num, by norm_num⟩ : I))).prodMk continuous_id)).subtype_mk _

noncomputable def coneMidRetract {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a₀ : A) : C(↥(coneMid f), A) where
  toFun x :=
    match Classical.choose (Quotient.exists_rep x.1) with
    | Sum.inl _ => a₀
    | Sum.inr (_, a) => a
  continuous_toFun := by
    have hval : ∀ (u : I) (a : A) (hu : coneInr f (u, a) ∈ coneMid f),
        (match Classical.choose (Quotient.exists_rep (coneInr f (u, a))) with
          | Sum.inl _ => a₀ | Sum.inr (_, a') => a') = a := by
      intro u a hu
      have hu1 : (u : ℝ) ≤ 2 / 3 := hu.1
      have hu2 : (1 / 3 : ℝ) ≤ (u : ℝ) := hu.2
      have hrel : coneRel f (Classical.choose (Quotient.exists_rep (coneInr f (u, a)))) (Sum.inr (u, a)) :=
        Quotient.exact (Classical.choose_spec (Quotient.exists_rep (coneInr f (u, a))))
      cases hc : Classical.choose (Quotient.exists_rep (coneInr f (u, a))) <;> rw [hc] at hrel
      · exfalso; rw [hrel.1] at hu2; norm_num at hu2
      · rcases hrel with ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩
        · exfalso; rw [h2] at hu1; norm_num at hu1
        · exfalso; rw [h2] at hu2; norm_num at hu2
        · exact h2
    rw [continuous_def]
    intro V hV
    let P : B ⊕ (I × A) → Prop := fun y =>
      match y with | Sum.inl _ => False | Sum.inr (u, a) => (1 / 4 : ℝ) < (u : ℝ) ∧ (u : ℝ) < 3 / 4 ∧ a ∈ V
    have hP_resp : ∀ y₁ y₂, coneRel f y₁ y₂ → (P y₁ ↔ P y₂) := by
      intro y₁ y₂ h
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
      · rfl
      · rcases h with ⟨rfl, _⟩; simp [P]
      · rcases h with ⟨rfl, _⟩; simp [P]
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩
        · simp [P]; norm_num
        · simp [P]
        · rfl
    let W : Set (MapCone f) := {x | Quotient.lift P (fun a b h => propext (hP_resp a b h)) x}
    have hW_open : IsOpen W := by
      rw [isOpen_coinduced]
      change IsOpen {y | P y}
      apply isOpen_sum_iff.mpr
      constructor
      · exact isOpen_empty
      · exact (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_fst)).inter
          ((isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)).inter
            (hV.preimage continuous_snd))
    have hpre_eq : (fun x : ↥(coneMid f) =>
        match Classical.choose (Quotient.exists_rep x.1) with
        | Sum.inl _ => a₀ | Sum.inr (_, a) => a) ⁻¹' V = Subtype.val ⁻¹' W := by
      ext ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => exfalso; have : (1 / 3 : ℝ) ≤ 0 := hx.2; norm_num at this
      | inr p =>
        change (match Classical.choose (Quotient.exists_rep (coneInr f p)) with
          | Sum.inl _ => a₀ | Sum.inr (_, a) => a) ∈ V ↔ P (Sum.inr p)
        rw [hval p.1 p.2 hx]
        simp only [P]
        have h1 : (p.1 : ℝ) ≤ 2 / 3 := hx.1
        have h2 : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx.2
        exact ⟨fun h => ⟨by linarith, by linarith, h⟩, fun h => h.2.2⟩
    rw [hpre_eq]
    exact hW_open.preimage continuous_subtype_val

lemma coneMidRetract_inr {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a₀ : A) (u : I) (hu : coneInr f (u, a₀) ∈ coneMid f → True)
    (a : A) (hmid : coneInr f (u, a) ∈ coneMid f) :
    coneMidRetract f a₀ ⟨coneInr f (u, a), hmid⟩ = a := by
  have hu1 : (u : ℝ) ≤ 2 / 3 := hmid.1
  have hu2 : (1 / 3 : ℝ) ≤ (u : ℝ) := hmid.2
  change (match Classical.choose (Quotient.exists_rep (coneInr f (u, a))) with
    | Sum.inl _ => a₀ | Sum.inr (_, a') => a') = a
  have hrel : coneRel f (Classical.choose (Quotient.exists_rep (coneInr f (u, a)))) (Sum.inr (u, a)) :=
    Quotient.exact (Classical.choose_spec (Quotient.exists_rep (coneInr f (u, a))))
  cases hc : Classical.choose (Quotient.exists_rep (coneInr f (u, a))) <;> rw [hc] at hrel
  · exfalso; rw [hrel.1] at hu2; norm_num at hu2
  · rcases hrel with ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩
    · exfalso; rw [h2] at hu1; norm_num at hu1
    · exfalso; rw [h2] at hu2; norm_num at hu2
    · exact h2

lemma coneMidRetract_comp_incl {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a₀ : A) :
    (coneMidRetract f a₀).comp (coneMidIncl f) = ContinuousMap.id A := by
  ext a; exact coneMidRetract_inr f a₀ _ (fun _ => trivial) a _

lemma coneBotRetract_interToLeft {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a₀ : A) :
    (coneBotRetract f).comp (interToLeft (coneBot f) (coneTop f)) = f.comp (coneMidRetract f a₀) := by
  ext ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  cases y with
  | inl b => exfalso; have : (1 / 3 : ℝ) ≤ 0 := hx.2; norm_num at this
  | inr p =>
    change coneBotRetract f ⟨coneInr f p, hx.1⟩ = f (coneMidRetract f a₀ ⟨coneInr f p, hx⟩)
    rw [coneBotRetract_inr f p.1 hx.1 p.2, coneMidRetract_inr f a₀ p.1 (fun _ => trivial) p.2 hx]

lemma coneMid_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a₀ : A) :
    ContinuousMap.Homotopic ((coneMidIncl f).comp (coneMidRetract f a₀)) (ContinuousMap.id ↥(coneMid f)) := by
  let χ : I × I → I := fun p =>
    ⟨if (p.2 : ℝ) ≤ 1 / 3 then 3 * (p.2 : ℝ) * ((1 - (p.1 : ℝ)) / 2 + (p.1 : ℝ) / 3)
     else if (p.2 : ℝ) ≤ 2 / 3 then (1 - (p.1 : ℝ)) / 2 + (p.1 : ℝ) * (p.2 : ℝ)
     else ((1 - (p.1 : ℝ)) / 2 + 2 * (p.1 : ℝ) / 3) +
          (1 - ((1 - (p.1 : ℝ)) / 2 + 2 * (p.1 : ℝ) / 3)) * (3 * (p.2 : ℝ) - 2),
      by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2; have hu0 := p.2.2.1; have hu1 := p.2.2.2
        split_ifs with h1 h2 <;> constructor <;> nlinarith⟩
  have hχ_cont : Continuous χ := by
    refine Continuous.subtype_mk ?_ _
    have ct : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have hbranch23 : Continuous fun p : I × I =>
        if (p.2 : ℝ) ≤ 2 / 3 then (1 - (p.1 : ℝ)) / 2 + (p.1 : ℝ) * (p.2 : ℝ)
        else ((1 - (p.1 : ℝ)) / 2 + 2 * (p.1 : ℝ) / 3) +
          (1 - ((1 - (p.1 : ℝ)) / 2 + 2 * (p.1 : ℝ) / 3)) * (3 * (p.2 : ℝ) - 2) := by
      refine Continuous.if_le
        (((continuous_const.sub ct).div_const _).add (ct.mul cu))
        ((((continuous_const.sub ct).div_const _).add ((continuous_const.mul ct).div_const _)).add
          ((continuous_const.sub (((continuous_const.sub ct).div_const _).add ((continuous_const.mul ct).div_const _))).mul
            ((continuous_const.mul cu).sub continuous_const)))
        cu continuous_const ?_
      intro p hp; rw [hp]; ring
    refine Continuous.if_le
      ((continuous_const.mul cu).mul (((continuous_const.sub ct).div_const _).add (ct.div_const _)))
      hbranch23 cu continuous_const ?_
    intro p hp; rw [hp, if_pos (by norm_num)]; ring
  have hχ0 : ∀ t : I, χ (t, 0) = 0 := fun t => by
    apply Subtype.ext; change (if (0 : ℝ) ≤ 1 / 3 then 3 * 0 * _ else _) = 0
    rw [if_pos (by norm_num)]; ring
  have hχ1 : ∀ t : I, χ (t, 1) = 1 := fun t => by
    apply Subtype.ext
    change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else _ + _ * (3 * 1 - 2)) = 1
    rw [if_neg (by norm_num), if_neg (by norm_num)]; ring
  let G : I × MapCone f → MapCone f := fun p =>
    Quotient.liftOn p.2 (fun y => match y with
      | Sum.inl b => coneInl f b
      | Sum.inr (u, a) => coneInr f (χ (p.1, u), a))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;> simp only [coneRel] at h ⊢
        · rw [h]
        · rcases h with ⟨rfl, rfl⟩; rw [hχ0]; exact Quotient.sound ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩; rw [hχ0]; exact Quotient.sound ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · rw [hχ1]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
          · rw [hχ0]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, h3⟩))
          · rfl)
  have hG_cont : Continuous G := by
    apply continuous_of_prod_quotient (coneSetoid f) G
    let e : I × (B ⊕ (I × A)) ≃ₜ (I × B) ⊕ (I × (I × A)) := Homeomorph.prodSumDistrib
    let g₁ : I × B → MapCone f := fun q => coneInl f q.2
    let g₂ : I × (I × A) → MapCone f := fun q => coneInr f (χ (q.1, q.2.1), q.2.2)
    have hsum : (fun p : I × (B ⊕ (I × A)) => G (p.1, Quotient.mk (coneSetoid f) p.2)) =
        Sum.elim g₁ g₂ ∘ e := by
      ext ⟨t, y⟩; cases y <;> rfl
    rw [hsum]
    have hg₁ : Continuous g₁ := (coneInl f).continuous.comp continuous_snd
    have hg₂ : Continuous g₂ := (coneInr f).continuous.comp
      ((hχ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
    exact (hg₁.sumElim hg₂).comp e.continuous
  have hG_mid : ∀ (t : I) (x : ↥(coneMid f)), G (t, x.1) ∈ coneMid f := fun t ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    cases y with
    | inl b => exfalso; have : (1 / 3 : ℝ) ≤ 0 := hx.2; norm_num at this
    | inr p =>
      have hp1 : (p.1 : ℝ) ≤ 2 / 3 := hx.1
      have hp2 : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx.2
      have hχ_eq : (χ (t, p.1) : ℝ) = (1 - (t : ℝ)) / 2 + (t : ℝ) * (p.1 : ℝ) := by
        change (if (p.1 : ℝ) ≤ 1 / 3 then _ else if (p.1 : ℝ) ≤ 2 / 3 then _ else _) = _
        by_cases h1 : (p.1 : ℝ) ≤ 1 / 3
        · rw [if_pos h1]
          have : (p.1 : ℝ) = 1 / 3 := le_antisymm h1 hp2
          rw [this]; ring
        · rw [if_neg h1, if_pos hp1]
      constructor
      · change (χ (t, p.1) : ℝ) ≤ 2 / 3; rw [hχ_eq]; nlinarith [t.2.1, t.2.2]
      · change (1 / 3 : ℝ) ≤ (χ (t, p.1) : ℝ); rw [hχ_eq]; nlinarith [t.2.1, t.2.2]
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨G (x.1, x.2.1), hG_mid x.1 x.2⟩,
      (hG_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => exfalso; have : (1 / 3 : ℝ) ≤ 0 := hx.2; norm_num at this
      | inr p =>
        change coneInr f (χ (0, p.1), p.2) = coneInr f (⟨1 / 2, by norm_num, by norm_num⟩, coneMidRetract f a₀ ⟨coneInr f p, hx⟩)
        rw [coneMidRetract_inr f a₀ p.1 (fun _ => trivial) p.2 hx]
        have h0 : χ (0, p.1) = ⟨1 / 2, by norm_num, by norm_num⟩ := by
          apply Subtype.ext
          have hp1 : (p.1 : ℝ) ≤ 2 / 3 := hx.1
          have hp2 : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx.2
          change (if (p.1 : ℝ) ≤ 1 / 3 then _ else if (p.1 : ℝ) ≤ 2 / 3 then _ else _) = (1 / 2 : ℝ)
          by_cases h1 : (p.1 : ℝ) ≤ 1 / 3
          · rw [if_pos h1]
            have : (p.1 : ℝ) = 1 / 3 := le_antisymm h1 hp2; rw [this]; norm_num
          · rw [if_neg h1, if_pos hp1]; norm_num
        rw [h0]
    map_one_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      cases y with
      | inl b => exfalso; have : (1 / 3 : ℝ) ≤ 0 := hx.2; norm_num at this
      | inr p =>
        change coneInr f (χ (1, p.1), p.2) = coneInr f p
        have h1 : χ (1, p.1) = p.1 := by
          apply Subtype.ext
          have hp1 : (p.1 : ℝ) ≤ 2 / 3 := hx.1
          have hp2 : (1 / 3 : ℝ) ≤ (p.1 : ℝ) := hx.2
          change (if (p.1 : ℝ) ≤ 1 / 3 then _ else if (p.1 : ℝ) ≤ 2 / 3 then _ else _) = (p.1 : ℝ)
          by_cases hc : (p.1 : ℝ) ≤ 1 / 3
          · rw [if_pos hc]
            have : (p.1 : ℝ) = 1 / 3 := le_antisymm hc hp2; rw [this]; norm_num
          · rw [if_neg hc, if_pos hp1]
            change (1 - (1 : ℝ)) / 2 + (1 : ℝ) * (p.1 : ℝ) = (p.1 : ℝ); ring
        rw [h1] }⟩

lemma cup_add_left {p q : ℕ} {X : Type} [TopologicalSpace X] (a₁ a₂ : Cochain p X) (b : Cochain q X) :
    cup (a₁ + a₂) b = cup a₁ b + cup a₂ b := by
  ext x; simp only [cup, Pi.add_apply]; ring

lemma cup_add_right {p q : ℕ} {X : Type} [TopologicalSpace X] (a : Cochain p X) (b₁ b₂ : Cochain q X) :
    cup a (b₁ + b₂) = cup a b₁ + cup a b₂ := by
  ext x; simp only [cup, Pi.add_apply]; ring

lemma cup_zero_left {p q : ℕ} {X : Type} [TopologicalSpace X] (b : Cochain q X) :
    cup (0 : Cochain p X) b = 0 := by
  ext x; simp only [cup, Pi.zero_apply, zero_mul]

lemma cup_zero_right {p q : ℕ} {X : Type} [TopologicalSpace X] (a : Cochain p X) :
    cup a (0 : Cochain q X) = 0 := by
  ext x; simp only [cup, Pi.zero_apply, mul_zero]

lemma d_cup_11 {X : Type} [TopologicalSpace X] (a : Cochain 1 X) (b : Cochain 1 X) :
    d (cup a b) = cup (d a) b + cup a (d b) := by ext t; rw [d_cup]; rfl

lemma d_cup_12 {X : Type} [TopologicalSpace X] (a : Cochain 1 X) (b : Cochain 2 X) :
    d (cup a b) = cup (d a) b + cup a (d b) := by ext t; rw [d_cup]; rfl

lemma d_cup_21 {X : Type} [TopologicalSpace X] (a : Cochain 2 X) (b : Cochain 1 X) :
    d (cup a b) = cup (d a) b + cup a (d b) := by ext t; rw [d_cup]; rfl

/- Hopf Invariant Theorem: ∃ x : Cohom 2 (MapCone hopf), cupCohom x x ≠ 0 -/

lemma hopf_cone_cup_ne_zero :
    ∃ x : Cohom 2 (MapCone hopf), cupCohom x x ≠ 0 := by
  haveI := compact_hopfT₁
  haveI := compact_hopfT₂
  haveI := compact_hopfT₁₂
  haveI := compact_capPos 1
  haveI := compact_capNeg 1
  haveI := compact_capInter 1
  haveI := compact_coneBot hopf
  haveI := compact_coneTop hopf
  haveI := compact_coneMid hopf
  -- Pick cocycle representatives for sphereGen 1, α₁, α₂
  obtain ⟨γ₁, hγ₁⟩ := Quotient.exists_rep (sphereGen 1)
  let sig : Cochain 1 ↥(capPos 1 ∩ capNeg 1) := pullbackCochain (projEq 1) γ₁.1
  have hsig : IsCocycle sig := by rw [IsCocycle, ← pullbackCochain_d]; exact γ₁.2.pullback (projEq 1)
  let e₁ : Cochain 1 ↥(capPos 1) := extCochain₁₂ (capPos 1) (capNeg 1) sig
  let z₂ : Cochain 2 (Sphere 2) := extCochain₁ (capPos 1) (d e₁)
  have hz₂ : IsCocycle z₂ := by
    rw [IsCocycle]
    apply locallyZero_of_closed_cover (interior_capPos_union_capNeg 1)
    · rw [pullbackCochain_d, pullback_extCochain₁, d_comp_d]; exact LocallyZero.zero
    · rw [pullbackCochain_d]; apply LocallyZero.d
      apply locallyZero_extCochain₁_right (isClosed_capPos 1)
      rw [pullbackCochain_d, pullback_extCochain₁₂]; exact hsig
  let c₂ : Cochain 3 (Sphere 2) := extCochain₁ (capPos 1) (cup e₁ (d e₁))
  have hc₂ : LocallyZero (cup z₂ z₂ + d c₂) := by
    apply locallyZero_of_closed_cover (interior_capPos_union_capNeg 1)
    · have hzero : pullbackCochain (inclSub (capPos 1)) (cup z₂ z₂ + d c₂) = 0 := by
        ext t
        have hcup : pullbackCochain (inclSub (capPos 1)) (cup z₂ z₂) = cup (d e₁) (d e₁) := by
          rw [pullbackCochain_cup, pullback_extCochain₁]
        change (pullbackCochain (inclSub (capPos 1)) (cup z₂ z₂)) t +
          (d (pullbackCochain (inclSub (capPos 1)) c₂)) t = 0
        rw [hcup, pullback_extCochain₁, d_cup_12, d_comp_d, cup_zero_right, add_zero]
        exact zmod2_add_self _
      rw [hzero]; exact LocallyZero.zero
    · have hz₂_neg : LocallyZero (pullbackCochain (inclSub (capNeg 1)) z₂) := by
        apply locallyZero_extCochain₁_right (isClosed_capPos 1)
        rw [pullbackCochain_d, pullback_extCochain₁₂]; exact hsig
      have h1 : LocallyZero (pullbackCochain (inclSub (capNeg 1)) (cup z₂ z₂)) := by
        rw [pullbackCochain_cup]; exact hz₂_neg.cup_left _
      have h2 : LocallyZero (pullbackCochain (inclSub (capNeg 1)) (d c₂)) := by
        rw [pullbackCochain_d]; apply LocallyZero.d
        apply locallyZero_extCochain₁_right (isClosed_capPos 1)
        rw [pullbackCochain_cup, pullback_extCochain₁₂, pullbackCochain_d, pullback_extCochain₁₂]
        exact hsig.cup_right sig
      exact h1.add h2
  -- Cocycle representatives on hopfT₁ and hopfT₂
  let a₁0 : Cochain 1 ↥hopfT₁ := pullbackCochain retract₁ γ₁.1
  have ha₁0 : IsCocycle a₁0 := by rw [IsCocycle, ← pullbackCochain_d]; exact γ₁.2.pullback retract₁
  let a₂ : Cochain 1 ↥hopfT₂ := pullbackCochain retract₂ γ₁.1
  have ha₂ : IsCocycle a₂ := by rw [IsCocycle, ← pullbackCochain_d]; exact γ₁.2.pullback retract₂
  have hrel_cohom : mkCohom (pullbackCochain hopf₁₂ sig) (by rw [IsCocycle, ← pullbackCochain_d]; exact hsig.pullback hopf₁₂) =
      mkCohom (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁0) (by rw [IsCocycle, ← pullbackCochain_d]; exact ha₁0.pullback _) +
      mkCohom (pullbackCochain (interToRight hopfT₁ hopfT₂) a₂) (by rw [IsCocycle, ← pullbackCochain_d]; exact ha₂.pullback _) := by
    have h1 : mkCohom γ₁.1 γ₁.2 = sphereGen 1 := hγ₁
    have := hopf₁₂_pullback_eq
    rw [← h1] at this
    exact this
  have hcb_inter : IsCoboundary 1 (pullbackCochain hopf₁₂ sig +
      (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁0 + pullbackCochain (interToRight hopfT₁ hopfT₂) a₂)) :=
    Quotient.exact hrel_cohom
  obtain ⟨v, hv⟩ := hcb_inter
  let a₁ : Cochain 1 ↥hopfT₁ := a₁0 + d (extCochain₁₂ hopfT₁ hopfT₂ v)
  have ha₁ : IsCocycle a₁ := by
    rw [IsCocycle, d_add, d_comp_d, add_zero]; exact ha₁0
  have ha₁_class : mkCohom a₁ ha₁ = pullback retract₁ (sphereGen 1) := by
    rw [← hγ₁]
    apply Quotient.sound
    change IsCoboundary 1 (a₁ + a₁0)
    refine ⟨extCochain₁₂ hopfT₁ hopfT₂ v, ?_⟩
    have : a₁ + a₁0 + d (extCochain₁₂ hopfT₁ hopfT₂ v) = 0 := by
      ext t; simp only [a₁, Pi.add_apply, Pi.zero_apply]; ring_nf; rw [zmod2_two]; ring
    rw [this]; exact LocallyZero.zero
  have hagree : LocallyZero (pullbackCochain hopf₁₂ sig +
      pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁ + pullbackCochain (interToRight hopfT₁ hopfT₂) a₂) := by
    have heq : pullbackCochain hopf₁₂ sig + pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁ +
        pullbackCochain (interToRight hopfT₁ hopfT₂) a₂ =
        pullbackCochain hopf₁₂ sig +
          (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁0 + pullbackCochain (interToRight hopfT₁ hopfT₂) a₂) + d v := by
      ext t
      have hp : (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁) t =
          (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁0) t + d v t := by
        change (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁0) t +
          (pullbackCochain (interToLeft hopfT₁ hopfT₂) (d (extCochain₁₂ hopfT₁ hopfT₂ v))) t = _
        rw [pullbackCochain_d, pullback_extCochain₁₂]
      simp only [Pi.add_apply, hp]; ring
    rw [heq]; exact hv
  -- Build b : Cochain 1 (Sphere 3) with d b + hopf* z₂ locally zero
  let e₁H : Cochain 1 ↥hopfT₁ := pullbackCochain hopf₁ e₁
  have he₁H_inter : pullbackCochain (interToLeft hopfT₁ hopfT₂) e₁H = pullbackCochain hopf₁₂ sig := by
    ext t
    change (pullbackCochain (interToLeft (capPos 1) (capNeg 1)) e₁) (hopf₁₂ ∘ t) = _
    rw [pullback_extCochain₁₂]; rfl
  let b : Cochain 1 (Sphere 3) := patchCochain hopfT₁ hopfT₂ (e₁H + a₁) a₂
  have hb_right : LocallyZero (pullbackCochain (inclSub hopfT₂) b + a₂) := by
    apply locallyZero_patchCochain_right isClosed_hopfT₁
    have heq : pullbackCochain (interToLeft hopfT₁ hopfT₂) (e₁H + a₁) +
        pullbackCochain (interToRight hopfT₁ hopfT₂) a₂ =
        pullbackCochain hopf₁₂ sig + pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁ +
        pullbackCochain (interToRight hopfT₁ hopfT₂) a₂ := by
      ext t
      have : (pullbackCochain (interToLeft hopfT₁ hopfT₂) (e₁H + a₁)) t =
          (pullbackCochain hopf₁₂ sig) t + (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁) t := by
        change (pullbackCochain (interToLeft hopfT₁ hopfT₂) e₁H) t +
          (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁) t = _
        rw [he₁H_inter]
      change (pullbackCochain (interToLeft hopfT₁ hopfT₂) (e₁H + a₁)) t +
        (pullbackCochain (interToRight hopfT₁ hopfT₂) a₂) t = _
      rw [this]; rfl
    rw [heq]; exact hagree
  have hz₂H_left : pullbackCochain (inclSub hopfT₁) (pullbackCochain hopf z₂) = d e₁H := by
    ext t
    rw [← pullbackCochain_d]
    change (pullbackCochain (inclSub (capPos 1)) z₂) (hopf₁ ∘ t) = _
    rw [pullback_extCochain₁]; rfl
  have hz₂H_right : LocallyZero (pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf z₂)) := by
    have hpb : pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf z₂) =
        pullbackCochain hopf₂ (pullbackCochain (inclSub (capNeg 1)) z₂) := rfl
    rw [hpb]
    apply LocallyZero.pullback hopf₂
    apply locallyZero_extCochain₁_right (isClosed_capPos 1)
    rw [pullbackCochain_d, pullback_extCochain₁₂]; exact hsig
  have hdb : LocallyZero (pullbackCochain hopf z₂ + d b) := by
    apply locallyZero_of_closed_cover interior_hopfT_union
    · have heq : pullbackCochain (inclSub hopfT₁) (pullbackCochain hopf z₂ + d b) = d a₁ := by
        ext t
        change (pullbackCochain (inclSub hopfT₁) (pullbackCochain hopf z₂)) t +
          (d (pullbackCochain (inclSub hopfT₁) b)) t = _
        rw [hz₂H_left, pullback_patchCochain_left, d_add]
        simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
      rw [heq]; exact ha₁
    · have heq : pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf z₂ + d b) =
          pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf z₂) +
          (d (pullbackCochain (inclSub hopfT₂) b + a₂) + d a₂) := by
        ext t
        rw [d_add]
        change (pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf z₂)) t +
          (d (pullbackCochain (inclSub hopfT₂) b)) t = _
        simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
      rw [heq]; exact hz₂H_right.add (hb_right.d.add ha₂)
  -- Check β_S3 := hopf* c₂ + cup b (hopf* z₂) is a 3-cocycle on S³ representing hopf_delta_cup ≠ 0
  let β_S3 : Cochain 3 (Sphere 3) := pullbackCochain hopf c₂ + cup b (pullbackCochain hopf z₂)
  have hβ_S3 : IsCocycle β_S3 := by
    rw [IsCocycle, d_add, d_cup_12]
    have h1 : LocallyZero (d (pullbackCochain hopf c₂) + cup (d b) (pullbackCochain hopf z₂)) := by
      have heq : d (pullbackCochain hopf c₂) + cup (d b) (pullbackCochain hopf z₂) =
          pullbackCochain hopf (cup z₂ z₂ + d c₂) +
          cup (pullbackCochain hopf z₂ + d b) (pullbackCochain hopf z₂) := by
        ext t
        have hc : (pullbackCochain hopf (cup z₂ z₂ + d c₂)) t =
            cup (pullbackCochain hopf z₂) (pullbackCochain hopf z₂) t + (d (pullbackCochain hopf c₂)) t := by
          simp only [pullbackCochain, Pi.add_apply, pullbackCochain_d]; rfl
        rw [cup_add_left]
        simp only [Pi.add_apply, hc]; ring_nf; rw [zmod2_two]; ring
      rw [heq]; exact (hc₂.pullback hopf).add (hdb.cup_left _)
    have h2 : LocallyZero (cup b (d (pullbackCochain hopf z₂))) := by
      rw [← pullbackCochain_d]; exact (hz₂.pullback hopf).cup_right b
    have heq : d (pullbackCochain hopf c₂) + (cup (d b) (pullbackCochain hopf z₂) +
        cup b (d (pullbackCochain hopf z₂))) =
        (d (pullbackCochain hopf c₂) + cup (d b) (pullbackCochain hopf z₂)) +
        cup b (d (pullbackCochain hopf z₂)) := by ext t; simp only [Pi.add_apply]; ring
    rw [heq]; exact h1.add h2
  have hβ_S3_ne : mkCohom β_S3 hβ_S3 ≠ 0 := by
    have hclass : mkCohom β_S3 hβ_S3 =
        mv_delta isClosed_hopfT₁ isClosed_hopfT₂ interior_hopfT_union
          (cupCohom (pullback (interToLeft hopfT₁ hopfT₂) (pullback retract₁ (sphereGen 1)))
                    (pullback hopf₁₂ (pullback (projEq 1) (sphereGen 1)))) := by
      rw [← ha₁_class, ← hγ₁]
      apply Quotient.sound
      let s12 : Cochain 2 ↥(hopfT₁ ∩ hopfT₂) :=
        cup (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁) (pullbackCochain hopf₁₂ sig)
      change IsCoboundary 3 (β_S3 + extCochain₁ hopfT₁ (d (extCochain₁₂ hopfT₁ hopfT₂ s12)))
      let q : Cochain 2 (Sphere 3) :=
        extCochain₁ hopfT₁ (cup a₁ e₁H + extCochain₁₂ hopfT₁ hopfT₂ s12)
      refine ⟨q, ?_⟩
      apply locallyZero_of_closed_cover interior_hopfT_union
      · have heq : pullbackCochain (inclSub hopfT₁)
            (β_S3 + extCochain₁ hopfT₁ (d (extCochain₁₂ hopfT₁ hopfT₂ s12)) + d q) =
            cup (d a₁) e₁H := by
          ext t
          have hc2_pb : pullbackCochain (inclSub hopfT₁) (pullbackCochain hopf c₂) = cup e₁H (d e₁H) := by
            ext u
            change (pullbackCochain (inclSub (capPos 1)) c₂) (hopf₁ ∘ u) = _
            rw [pullback_extCochain₁]
            simp only [pullbackCochain, cup, e₁H, pullbackCochain_d]; rfl
          have hcup_pb : pullbackCochain (inclSub hopfT₁) (cup b (pullbackCochain hopf z₂)) =
              cup (e₁H + a₁) (d e₁H) := by
            rw [pullbackCochain_cup, pullback_patchCochain_left, hz₂H_left]
          change (pullbackCochain (inclSub hopfT₁) (pullbackCochain hopf c₂)) t +
            (pullbackCochain (inclSub hopfT₁) (cup b (pullbackCochain hopf z₂))) t +
            (pullbackCochain (inclSub hopfT₁) (extCochain₁ hopfT₁ (d (extCochain₁₂ hopfT₁ hopfT₂ s12)))) t +
            (d (pullbackCochain (inclSub hopfT₁) q)) t = _
          rw [hc2_pb, hcup_pb, pullback_extCochain₁, pullback_extCochain₁, d_add, d_cup_11, cup_add_left]
          simp only [Pi.add_apply]; ring_nf; rw [zmod2_two]; ring
        rw [heq]; exact ha₁.cup_left e₁H
      · have h1 : LocallyZero (pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf c₂)) := by
          have hpb : pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf c₂) =
              pullbackCochain hopf₂ (pullbackCochain (inclSub (capNeg 1)) c₂) := rfl
          rw [hpb]; apply LocallyZero.pullback hopf₂
          apply locallyZero_extCochain₁_right (isClosed_capPos 1)
          rw [pullbackCochain_cup, pullback_extCochain₁₂, pullbackCochain_d, pullback_extCochain₁₂]
          exact hsig.cup_right sig
        have h2 : LocallyZero (pullbackCochain (inclSub hopfT₂) (cup b (pullbackCochain hopf z₂))) := by
          rw [pullbackCochain_cup]; exact hz₂H_right.cup_right _
        have h3 : LocallyZero (pullbackCochain (inclSub hopfT₂)
            (extCochain₁ hopfT₁ (d (extCochain₁₂ hopfT₁ hopfT₂ s12)))) := by
          apply locallyZero_extCochain₁_right isClosed_hopfT₁
          rw [pullbackCochain_d, pullback_extCochain₁₂, d_cup_11]
          have ha : LocallyZero (cup (d (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁)) (pullbackCochain hopf₁₂ sig)) := by
            rw [← pullbackCochain_d]; exact (ha₁.pullback _).cup_left _
          have hb : LocallyZero (cup (pullbackCochain (interToLeft hopfT₁ hopfT₂) a₁) (d (pullbackCochain hopf₁₂ sig))) := by
            rw [← pullbackCochain_d]; exact (hsig.pullback _).cup_right _
          exact ha.add hb
        have h4 : LocallyZero (pullbackCochain (inclSub hopfT₂) (d q)) := by
          rw [pullbackCochain_d]; apply LocallyZero.d
          apply locallyZero_extCochain₁_right isClosed_hopfT₁
          have hq0 : pullbackCochain (interToLeft hopfT₁ hopfT₂)
              (cup a₁ e₁H + extCochain₁₂ hopfT₁ hopfT₂ s12) = 0 := by
            ext t
            have hc : pullbackCochain (interToLeft hopfT₁ hopfT₂) (cup a₁ e₁H) = s12 := by
              rw [pullbackCochain_cup, he₁H_inter]
            change (pullbackCochain (interToLeft hopfT₁ hopfT₂) (cup a₁ e₁H)) t +
              (pullbackCochain (interToLeft hopfT₁ hopfT₂) (extCochain₁₂ hopfT₁ hopfT₂ s12)) t = 0
            rw [hc, pullback_extCochain₁₂]; exact zmod2_add_self _
          rw [hq0]; exact LocallyZero.zero
        have hadd : pullbackCochain (inclSub hopfT₂)
            (β_S3 + extCochain₁ hopfT₁ (d (extCochain₁₂ hopfT₁ hopfT₂ s12)) + d q) =
            (pullbackCochain (inclSub hopfT₂) (pullbackCochain hopf c₂) +
             pullbackCochain (inclSub hopfT₂) (cup b (pullbackCochain hopf z₂))) +
            pullbackCochain (inclSub hopfT₂) (extCochain₁ hopfT₁ (d (extCochain₁₂ hopfT₁ hopfT₂ s12))) +
            pullbackCochain (inclSub hopfT₂) (d q) := rfl
        rw [hadd]; exact ((h1.add h2).add h3).add h4
    rw [hclass]; exact hopf_delta_cup_ne_zero
  -- Now construct x ∈ Cohom 2 (MapCone hopf) and prove cupCohom x x = mv_delta_cone (r₁₂* [β_S3]) ≠ 0!
  let a₀ : Sphere 3 := northPole 2
  let K₁ := coneBot hopf
  let K₂ := coneTop hopf
  let r₁ := coneBotRetract hopf
  let r₁₂ : C(↥(K₁ ∩ K₂), Sphere 3) := coneMidRetract hopf a₀
  have hr_comm : r₁.comp (interToLeft K₁ K₂) = hopf.comp r₁₂ := coneBotRetract_interToLeft hopf a₀
  let eB : Cochain 1 ↥K₁ := extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ b)
  let ξ : Cochain 2 (MapCone hopf) := extCochain₁ K₁ (pullbackCochain r₁ z₂ + d eB)
  have hξ_inter : LocallyZero (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ z₂ + d eB)) := by
    have heq : pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ z₂ + d eB) =
        pullbackCochain r₁₂ (pullbackCochain hopf z₂ + d b) := by
      ext t
      have h1 : (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ z₂)) t =
          (pullbackCochain r₁₂ (pullbackCochain hopf z₂)) t :=
        congrArg (fun g : C(↥(K₁ ∩ K₂), Sphere 2) => z₂ (g ∘ t)) hr_comm
      have h2 : (pullbackCochain (interToLeft K₁ K₂) (d eB)) t =
          (pullbackCochain r₁₂ (d b)) t := by
        rw [pullbackCochain_d, pullback_extCochain₁₂, ← pullbackCochain_d]
      change (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ z₂)) t +
        (pullbackCochain (interToLeft K₁ K₂) (d eB)) t = _
      rw [h1, h2]; rfl
    rw [heq]; exact hdb.pullback r₁₂
  have hξ_K₂ : LocallyZero (pullbackCochain (inclSub K₂) ξ) :=
    locallyZero_extCochain₁_right (isClosed_coneBot hopf) hξ_inter
  have hξ : IsCocycle ξ := by
    rw [IsCocycle]
    apply locallyZero_of_closed_cover (interior_cone_union hopf)
    · rw [pullbackCochain_d, pullback_extCochain₁, d_add, d_comp_d, add_zero, ← pullbackCochain_d]
      exact hz₂.pullback r₁
    · rw [pullbackCochain_d]; exact hξ_K₂.d
  refine ⟨mkCohom ξ hξ, ?_⟩
  have hcup_eq : cupCohom (mkCohom ξ hξ) (mkCohom ξ hξ) =
      mv_delta (isClosed_coneBot hopf) (isClosed_coneTop hopf) (interior_cone_union hopf)
        (pullback r₁₂ (mkCohom β_S3 hβ_S3)) := by
    apply Quotient.sound
    change IsCoboundary 4
      (cup ξ ξ + extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))))
    let w : Cochain 3 (MapCone hopf) := extCochain₁ K₁
      (pullbackCochain r₁ c₂ + cup eB (pullbackCochain r₁ z₂) +
       cup (pullbackCochain r₁ z₂ + d eB) eB +
       extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))
    refine ⟨w, ?_⟩
    apply locallyZero_of_closed_cover (interior_cone_union hopf)
    · have heq : pullbackCochain (inclSub K₁)
          (cup ξ ξ + extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))) + d w) =
          pullbackCochain r₁ (cup z₂ z₂ + d c₂) +
          cup eB (d (pullbackCochain r₁ z₂)) +
          cup (d (pullbackCochain r₁ z₂)) eB := by
        ext t
        have hcup_ξ : pullbackCochain (inclSub K₁) (cup ξ ξ) =
            cup (pullbackCochain r₁ z₂ + d eB) (pullbackCochain r₁ z₂ + d eB) := by
          rw [pullbackCochain_cup, pullback_extCochain₁]
        change (pullbackCochain (inclSub K₁) (cup ξ ξ)) t +
          (pullbackCochain (inclSub K₁) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))))) t +
          (d (pullbackCochain (inclSub K₁) w)) t = _
        rw [hcup_ξ, pullback_extCochain₁, pullback_extCochain₁]
        simp only [d_add, d_cup_12, d_cup_21, d_comp_d, add_zero, zero_add, cup_add_left, cup_add_right,
          cup_zero_left, cup_zero_right]
        have hrc : (pullbackCochain r₁ (cup z₂ z₂ + d c₂)) t =
            cup (pullbackCochain r₁ z₂) (pullbackCochain r₁ z₂) t + (d (pullbackCochain r₁ c₂)) t := by
          change (pullbackCochain r₁ (cup z₂ z₂)) t + (pullbackCochain r₁ (d c₂)) t = _
          rw [pullbackCochain_cup, pullbackCochain_d]
        simp only [Pi.add_apply, hrc]
        ring_nf; simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add]
      rw [heq]
      have hdz1 : LocallyZero (d (pullbackCochain r₁ z₂)) := by
        rw [← pullbackCochain_d]; exact hz₂.pullback r₁
      exact ((hc₂.pullback r₁).add (hdz1.cup_right eB)).add (hdz1.cup_left eB)
    · have h1 : LocallyZero (pullbackCochain (inclSub K₂) (cup ξ ξ)) := by
        rw [pullbackCochain_cup]; exact hξ_K₂.cup_left _
      have h2 : LocallyZero (pullbackCochain (inclSub K₂)
          (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))))) := by
        apply locallyZero_extCochain₁_right (isClosed_coneBot hopf)
        rw [pullbackCochain_d, pullback_extCochain₁₂, ← pullbackCochain_d]
        exact hβ_S3.pullback r₁₂
      have h3 : LocallyZero (pullbackCochain (inclSub K₂) (d w)) := by
        rw [pullbackCochain_d]; apply LocallyZero.d
        apply locallyZero_extCochain₁_right (isClosed_coneBot hopf)
        have hw_inter : pullbackCochain (interToLeft K₁ K₂)
            (pullbackCochain r₁ c₂ + cup eB (pullbackCochain r₁ z₂) +
             cup (pullbackCochain r₁ z₂ + d eB) eB +
             extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3)) =
            cup (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ z₂ + d eB))
                (pullbackCochain r₁₂ b) := by
          ext t
          have hc2 : (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ c₂)) t =
              (pullbackCochain r₁₂ (pullbackCochain hopf c₂)) t :=
            congrArg (fun g : C(↥(K₁ ∩ K₂), Sphere 2) => c₂ (g ∘ t)) hr_comm
          have hcup1 : pullbackCochain (interToLeft K₁ K₂) (cup eB (pullbackCochain r₁ z₂)) =
              pullbackCochain r₁₂ (cup b (pullbackCochain hopf z₂)) := by
            rw [pullbackCochain_cup, pullbackCochain_cup, pullback_extCochain₁₂]
            congr 1
            ext u
            exact congrArg (fun g : C(↥(K₁ ∩ K₂), Sphere 2) => z₂ (g ∘ u)) hr_comm
          have hcup2 : pullbackCochain (interToLeft K₁ K₂) (cup (pullbackCochain r₁ z₂ + d eB) eB) =
              cup (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ z₂ + d eB))
                  (pullbackCochain r₁₂ b) := by
            rw [pullbackCochain_cup, pullback_extCochain₁₂]
          change (pullbackCochain (interToLeft K₁ K₂) (pullbackCochain r₁ c₂)) t +
            (pullbackCochain (interToLeft K₁ K₂) (cup eB (pullbackCochain r₁ z₂))) t +
            (pullbackCochain (interToLeft K₁ K₂) (cup (pullbackCochain r₁ z₂ + d eB) eB)) t +
            (pullbackCochain (interToLeft K₁ K₂) (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))) t = _
          rw [hc2, hcup1, hcup2, pullback_extCochain₁₂]
          have hβt : (pullbackCochain r₁₂ β_S3) t =
              (pullbackCochain r₁₂ (pullbackCochain hopf c₂)) t +
              (pullbackCochain r₁₂ (cup b (pullbackCochain hopf z₂))) t := rfl
          rw [hβt]; ring_nf; rw [zmod2_two]; ring
        rw [hw_inter]; exact hξ_inter.cup_left _
      have hadd : pullbackCochain (inclSub K₂)
          (cup ξ ξ + extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3))) + d w) =
          pullbackCochain (inclSub K₂) (cup ξ ξ) +
          pullbackCochain (inclSub K₂) (extCochain₁ K₁ (d (extCochain₁₂ K₁ K₂ (pullbackCochain r₁₂ β_S3)))) +
          pullbackCochain (inclSub K₂) (d w) := rfl
      rw [hadd]; exact (h1.add h2).add h3
  rw [hcup_eq]
  intro h0
  obtain ⟨α₁, α₂, hα⟩ := (mv_exact_at_inter (isClosed_coneBot hopf) (isClosed_coneTop hopf)
    (interior_cone_union hopf) _).mp h0
  have hα₁ : α₁ = 0 := by
    have hbij := cohom_iso_of_homotopyEquiv (n := 3) (coneBotIncl hopf) (coneBotRetract hopf)
      (coneBot_homotopic hopf) (by rw [coneBotRetract_comp_incl])
    apply hbij.1; rw [map_zero]
    exact (sphere_cohom_all 2).1 3 (by omega) (by omega) _
  have hα₂ : α₂ = 0 :=
    cohom_eq_zero_of_contractible _ (coneTop_contractible hopf a₀) α₂
  rw [hα₁, hα₂, map_zero, map_zero, add_zero] at hα
  let i₁₂ : C(Sphere 3, ↥(K₁ ∩ K₂)) := coneMidIncl hopf
  have hpb := congrArg (pullback i₁₂) hα
  rw [map_zero, ← pullback_comp, show r₁₂.comp i₁₂ = ContinuousMap.id (Sphere 3) from coneMidRetract_comp_incl hopf a₀,
      pullback_id] at hpb
  exact hβ_S3_ne hpb.symm

end HopfAndCone

section SuspensionAndFinal

open OMA.S_mo_257665 (Sphere)
open scoped Topology Quaternion unitInterval

/- 6D. Compact Suspension `Susp Y`, `Sq2 ≠ 0` on `Susp (MapCone hopf)` and `MapCone (suspMap hopf)` -/

def suspRel (Y : Type) : I × Y → I × Y → Prop
  | (u₁, y₁), (u₂, y₂) => (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 1 ∧ u₂ = 1) ∨ (u₁ = u₂ ∧ y₁ = y₂)

def suspSetoid (Y : Type) : Setoid (I × Y) where
  r := suspRel Y
  iseqv := {
    refl := fun ⟨_, _⟩ => Or.inr (Or.inr ⟨rfl, rfl⟩)
    symm := fun {x y} h => by
      rcases x with ⟨u₁, y₁⟩; rcases y with ⟨u₂, y₂⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
    trans := fun {x y z} hxy hyz => by
      have h01 : (0 : I) ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num at this
      rcases x with ⟨u₁, y₁⟩; rcases y with ⟨u₂, y₂⟩; rcases z with ⟨u₃, y₃⟩
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩
      · rcases hyz with ⟨_, h4⟩ | ⟨h3, _⟩ | ⟨rfl, _⟩
        · exact Or.inl ⟨h1, h4⟩
        · exact absurd (h2.symm.trans h3) h01
        · exact Or.inl ⟨h1, h2⟩
      · rcases hyz with ⟨h3, _⟩ | ⟨_, h4⟩ | ⟨rfl, _⟩
        · exact absurd (h3.symm.trans h2) h01
        · exact Or.inr (Or.inl ⟨h1, h4⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact hyz }

abbrev Susp (Y : Type) [TopologicalSpace Y] : Type := Quotient (suspSetoid Y)

instance compact_susp (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : CompactSpace (Susp Y) :=
  Quotient.compactSpace

def suspMk (Y : Type) [TopologicalSpace Y] : C(I × Y, Susp Y) :=
  ⟨fun p => Quotient.mk (suspSetoid Y) p, continuous_quot_mk⟩

def suspHeight (Y : Type) [TopologicalSpace Y] : C(Susp Y, I) where
  toFun := Quotient.lift (fun p : I × Y => p.1)
    (fun x y h => by
      rcases x with ⟨u₁, y₁⟩; rcases y with ⟨u₂, y₂⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
      · rw [h1, h2]
      · rw [h1, h2]
      · exact h1)
  continuous_toFun := continuous_quot_lift _ continuous_fst

def suspBot (Y : Type) [TopologicalSpace Y] : Set (Susp Y) :=
  {x | (suspHeight Y x : ℝ) ≤ 2 / 3}

def suspTop (Y : Type) [TopologicalSpace Y] : Set (Susp Y) :=
  {x | 1 / 3 ≤ (suspHeight Y x : ℝ)}

def suspMid (Y : Type) [TopologicalSpace Y] : Set (Susp Y) :=
  suspBot Y ∩ suspTop Y

lemma isClosed_suspBot (Y : Type) [TopologicalSpace Y] : IsClosed (suspBot Y) :=
  isClosed_Iic.preimage (continuous_subtype_val.comp (suspHeight Y).continuous)

lemma isClosed_suspTop (Y : Type) [TopologicalSpace Y] : IsClosed (suspTop Y) :=
  isClosed_Ici.preimage (continuous_subtype_val.comp (suspHeight Y).continuous)

lemma interior_susp_union (Y : Type) [TopologicalSpace Y] :
    interior (suspBot Y) ∪ interior (suspTop Y) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : (suspHeight Y x : ℝ) < 2 / 3
  · left; rw [mem_interior]
    exact ⟨{y | (suspHeight Y y : ℝ) < 2 / 3}, fun y hy => le_of_lt (show (suspHeight Y y : ℝ) < 2 / 3 from hy),
      isOpen_Iio.preimage (continuous_subtype_val.comp (suspHeight Y).continuous), h⟩
  · right; rw [mem_interior]
    have hgt : (1 / 3 : ℝ) < (suspHeight Y x : ℝ) := by linarith
    exact ⟨{y | (1 / 3 : ℝ) < (suspHeight Y y : ℝ)}, fun y hy => le_of_lt (show (1 / 3 : ℝ) < (suspHeight Y y : ℝ) from hy),
      isOpen_Ioi.preimage (continuous_subtype_val.comp (suspHeight Y).continuous), hgt⟩

lemma compact_suspBot (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : CompactSpace ↥(suspBot Y) :=
  isCompact_iff_compactSpace.mp (isClosed_suspBot Y).isCompact

lemma compact_suspTop (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : CompactSpace ↥(suspTop Y) :=
  isCompact_iff_compactSpace.mp (isClosed_suspTop Y).isCompact

lemma compact_suspMid (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : CompactSpace ↥(suspMid Y) :=
  isCompact_iff_compactSpace.mp ((isClosed_suspBot Y).inter (isClosed_suspTop Y)).isCompact

lemma suspBot_contractible {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥(suspBot Y))
      (ContinuousMap.const ↥(suspBot Y) ⟨suspMk Y (0, y₀), by change (0 : ℝ) ≤ 2 / 3; norm_num⟩) := by
  let φ : I × I → I := fun p =>
    ⟨if (p.2 : ℝ) ≤ 2 / 3 then (1 - (p.1 : ℝ)) * (p.2 : ℝ)
     else (2 / 3 : ℝ) * (1 - (p.1 : ℝ)) + (1 - (2 / 3 : ℝ) * (1 - (p.1 : ℝ))) * (3 * (p.2 : ℝ) - 2),
      by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2; have hu0 := p.2.2.1; have hu1 := p.2.2.2
        split_ifs with h <;> constructor <;> nlinarith⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have ct : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le ((continuous_const.sub ct).mul cu)
      ((continuous_const.mul (continuous_const.sub ct)).add
        ((continuous_const.sub (continuous_const.mul (continuous_const.sub ct))).mul
          ((continuous_const.mul cu).sub continuous_const)))
      cu continuous_const ?_
    intro p hp; rw [hp]; ring
  have hφ0 : ∀ t : I, φ (t, 0) = 0 := fun t => by
    apply Subtype.ext; change (if (0 : ℝ) ≤ 2 / 3 then (1 - (t : ℝ)) * 0 else _) = 0
    rw [if_pos (by norm_num), mul_zero]
  have hφ1 : ∀ t : I, φ (t, 1) = 1 := fun t => by
    apply Subtype.ext
    change (if (1 : ℝ) ≤ 2 / 3 then _ else (2 / 3 : ℝ) * (1 - (t : ℝ)) + (1 - (2 / 3 : ℝ) * (1 - (t : ℝ))) * (3 * 1 - 2)) = 1
    rw [if_neg (by norm_num)]; ring
  let G : I × Susp Y → Susp Y := fun p =>
    Quotient.liftOn p.2 (fun q => suspMk Y (φ (p.1, q.1), q.2))
      (fun q₁ q₂ h => by
        rcases q₁ with ⟨u₁, y₁⟩; rcases q₂ with ⟨u₂, y₂⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ0]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
        · rw [hφ1]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rfl)
  have hG_cont : Continuous G := by
    apply continuous_of_prod_quotient (suspSetoid Y) G
    exact (suspMk Y).continuous.comp
      ((hφ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have hG_bot : ∀ (t : I) (x : ↥(suspBot Y)), G (t, x.1) ∈ suspBot Y := fun t ⟨x, hx⟩ => by
    obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
    have hu : (u : ℝ) ≤ 2 / 3 := hx
    change (if (u : ℝ) ≤ 2 / 3 then (1 - (t : ℝ)) * (u : ℝ) else _) ≤ 2 / 3
    rw [if_pos hu]; nlinarith [t.2.1, t.2.2, u.2.1]
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨G (x.1, x.2.1), hG_bot x.1 x.2⟩,
      (hG_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
      have hu : (u : ℝ) ≤ 2 / 3 := hx
      change suspMk Y (φ (0, u), y) = suspMk Y (u, y)
      have h0 : φ (0, u) = u := by
        apply Subtype.ext
        change (if (u : ℝ) ≤ 2 / 3 then (1 - (0 : ℝ)) * (u : ℝ) else _) = (u : ℝ)
        rw [if_pos hu]; ring
      rw [h0]
    map_one_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
      have hu : (u : ℝ) ≤ 2 / 3 := hx
      change suspMk Y (φ (1, u), y) = suspMk Y (0, y₀)
      have h1 : φ (1, u) = 0 := by
        apply Subtype.ext
        change (if (u : ℝ) ≤ 2 / 3 then (1 - (1 : ℝ)) * (u : ℝ) else _) = 0
        rw [if_pos hu]; ring
      rw [h1]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩) }⟩

lemma suspTop_contractible {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥(suspTop Y))
      (ContinuousMap.const ↥(suspTop Y) ⟨suspMk Y (1, y₀), by change (1 / 3 : ℝ) ≤ 1; norm_num⟩) := by
  let ψ : I × I → I := fun p =>
    ⟨if (1 / 3 : ℝ) ≤ (p.2 : ℝ) then (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ)
     else 3 * (p.2 : ℝ) * ((1 - (p.1 : ℝ)) * (1 / 3 : ℝ) + (p.1 : ℝ)),
      by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2; have hu0 := p.2.2.1; have hu1 := p.2.2.2
        split_ifs with h <;> constructor <;> nlinarith⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    have ct : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le
      (((continuous_const.sub ct).mul cu).add ct)
      ((continuous_const.mul cu).mul (((continuous_const.sub ct).mul continuous_const).add ct))
      continuous_const cu ?_
    intro p hp; rw [← hp]; ring
  have hψ0 : ∀ t : I, ψ (t, 0) = 0 := fun t => by
    apply Subtype.ext; change (if (1 / 3 : ℝ) ≤ 0 then _ else 3 * 0 * _) = 0
    rw [if_neg (by norm_num)]; ring
  have hψ1 : ∀ t : I, ψ (t, 1) = 1 := fun t => by
    apply Subtype.ext; change (if (1 / 3 : ℝ) ≤ 1 then (1 - (t : ℝ)) * 1 + (t : ℝ) else _) = 1
    rw [if_pos (by norm_num)]; ring
  let G : I × Susp Y → Susp Y := fun p =>
    Quotient.liftOn p.2 (fun q => suspMk Y (ψ (p.1, q.1), q.2))
      (fun q₁ q₂ h => by
        rcases q₁ with ⟨u₁, y₁⟩; rcases q₂ with ⟨u₂, y₂⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hψ0]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
        · rw [hψ1]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rfl)
  have hG_cont : Continuous G := by
    apply continuous_of_prod_quotient (suspSetoid Y) G
    exact (suspMk Y).continuous.comp
      ((hψ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have hG_top : ∀ (t : I) (x : ↥(suspTop Y)), G (t, x.1) ∈ suspTop Y := fun t ⟨x, hx⟩ => by
    obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
    have hu : (1 / 3 : ℝ) ≤ (u : ℝ) := hx
    change (1 / 3 : ℝ) ≤ (if (1 / 3 : ℝ) ≤ (u : ℝ) then (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) else _)
    rw [if_pos hu]; nlinarith [t.2.1, t.2.2]
  refine ⟨{
    toContinuousMap := ⟨fun x => ⟨G (x.1, x.2.1), hG_top x.1 x.2⟩,
      (hG_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
      have hu : (1 / 3 : ℝ) ≤ (u : ℝ) := hx
      change suspMk Y (ψ (0, u), y) = suspMk Y (u, y)
      have h0 : ψ (0, u) = u := by
        apply Subtype.ext
        change (if (1 / 3 : ℝ) ≤ (u : ℝ) then (1 - (0 : ℝ)) * (u : ℝ) + (0 : ℝ) else _) = (u : ℝ)
        rw [if_pos hu]; ring
      rw [h0]
    map_one_left := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
      have hu : (1 / 3 : ℝ) ≤ (u : ℝ) := hx
      change suspMk Y (ψ (1, u), y) = suspMk Y (1, y₀)
      have h1 : ψ (1, u) = 1 := by
        apply Subtype.ext
        change (if (1 / 3 : ℝ) ≤ (u : ℝ) then (1 - (1 : ℝ)) * (u : ℝ) + (1 : ℝ) else _) = 1
        rw [if_pos hu]; ring
      rw [h1]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩)) }⟩

noncomputable def suspMidIncl (Y : Type) [TopologicalSpace Y] : C(Y, ↥(suspMid Y)) where
  toFun y := ⟨suspMk Y (⟨1 / 2, by norm_num, by norm_num⟩, y),
    by change (1 / 2 : ℝ) ≤ 2 / 3; norm_num,
    by change (1 / 3 : ℝ) ≤ 1 / 2; norm_num⟩
  continuous_toFun :=
    ((suspMk Y).continuous.comp
      ((continuous_const (y := (⟨1 / 2, by norm_num, by norm_num⟩ : I))).prodMk continuous_id)).subtype_mk _

noncomputable def suspMidRetract (Y : Type) [TopologicalSpace Y] : C(↥(suspMid Y), Y) where
  toFun x := (Classical.choose (Quotient.exists_rep x.1)).2
  continuous_toFun := by
    have hval : ∀ (u : I) (y : Y) (hu : suspMk Y (u, y) ∈ suspMid Y),
        (Classical.choose (Quotient.exists_rep (suspMk Y (u, y)))).2 = y := by
      intro u y hu
      have hu1 : (u : ℝ) ≤ 2 / 3 := hu.1
      have hu2 : (1 / 3 : ℝ) ≤ (u : ℝ) := hu.2
      have hrel : suspRel Y (Classical.choose (Quotient.exists_rep (suspMk Y (u, y)))) (u, y) :=
        Quotient.exact (Classical.choose_spec (Quotient.exists_rep (suspMk Y (u, y))))
      rcases hrel with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exfalso; rw [h2] at hu2; norm_num at hu2
      · exfalso; rw [h2] at hu1; norm_num at hu1
      · exact h2
    rw [continuous_def]
    intro V hV
    let P : I × Y → Prop := fun p => (1 / 4 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 3 / 4 ∧ p.2 ∈ V
    have hP_resp : ∀ p₁ p₂, suspRel Y p₁ p₂ → (P p₁ ↔ P p₂) := by
      intro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [P]
      · simp [P]; norm_num
      · rfl
    let W : Set (Susp Y) := {x | Quotient.lift P (fun a b h => propext (hP_resp a b h)) x}
    have hW_open : IsOpen W := by
      rw [isOpen_coinduced]
      change IsOpen {p : I × Y | P p}
      exact (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_fst)).inter
        ((isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)).inter
          (hV.preimage continuous_snd))
    have hpre : (fun x : ↥(suspMid Y) => (Classical.choose (Quotient.exists_rep x.1)).2) ⁻¹' V =
        Subtype.val ⁻¹' W := by
      ext ⟨x, hx⟩
      obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
      change (Classical.choose (Quotient.exists_rep (suspMk Y (u, y)))).2 ∈ V ↔ P (u, y)
      rw [hval u y hx]
      simp only [P]
      have h1 : (u : ℝ) ≤ 2 / 3 := hx.1
      have h2 : (1 / 3 : ℝ) ≤ (u : ℝ) := hx.2
      exact ⟨fun h => ⟨by linarith, by linarith, h⟩, fun h => h.2.2⟩
    rw [hpre]
    exact hW_open.preimage continuous_subtype_val

lemma suspMidRetract_comp_incl (Y : Type) [TopologicalSpace Y] :
    (suspMidRetract Y).comp (suspMidIncl Y) = ContinuousMap.id Y := by
  ext y
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  change (Classical.choose (Quotient.exists_rep (suspMk Y (half, y)))).2 = y
  have hrel : suspRel Y (Classical.choose (Quotient.exists_rep (suspMk Y (half, y)))) (half, y) :=
    Quotient.exact (Classical.choose_spec (Quotient.exists_rep (suspMk Y (half, y))))
  rcases hrel with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · exfalso; have := congrArg Subtype.val h2; norm_num [half] at this
  · exfalso; have := congrArg Subtype.val h2; norm_num [half] at this
  · exact h2

lemma susp_cone_hopf_sq2_ne_zero :
    ∃ y : Cohom 3 (Susp (MapCone hopf)), Sq2 y ≠ 0 := by
  haveI := compact_suspBot (MapCone hopf)
  haveI := compact_suspTop (MapCone hopf)
  haveI := compact_suspMid (MapCone hopf)
  obtain ⟨x, hx⟩ := hopf_cone_cup_ne_zero
  let y₀ : MapCone hopf := coneInl hopf (northPole 1)
  let r : C(↥(suspBot (MapCone hopf) ∩ suspTop (MapCone hopf)), MapCone hopf) := suspMidRetract (MapCone hopf)
  let iM : C(MapCone hopf, ↥(suspBot (MapCone hopf) ∩ suspTop (MapCone hopf))) := suspMidIncl (MapCone hopf)
  let y : Cohom 3 (Susp (MapCone hopf)) :=
    mv_delta (isClosed_suspBot (MapCone hopf)) (isClosed_suspTop (MapCone hopf))
      (interior_susp_union (MapCone hopf)) (pullback r x)
  refine ⟨y, ?_⟩
  dsimp only [y]
  rw [mv_delta_sq2, ← pullback_cupCohom]
  intro h0
  obtain ⟨α₁, α₂, hα⟩ := (mv_exact_at_inter (isClosed_suspBot (MapCone hopf))
    (isClosed_suspTop (MapCone hopf)) (interior_susp_union (MapCone hopf)) _).mp h0
  have h1 : α₁ = 0 := cohom_eq_zero_of_contractible _ (suspBot_contractible y₀) α₁
  have h2 : α₂ = 0 := cohom_eq_zero_of_contractible _ (suspTop_contractible y₀) α₂
  rw [h1, h2, map_zero, map_zero, add_zero] at hα
  have hpb := congrArg (pullback iM) hα
  rw [map_zero, ← pullback_comp,
      show r.comp iM = ContinuousMap.id (MapCone hopf) from suspMidRetract_comp_incl (MapCone hopf),
      pullback_id] at hpb
  exact hx hpb.symm

def suspMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(Susp A, Susp B) where
  toFun := Quotient.lift (fun p : I × A => suspMk B (p.1, f p.2))
    (fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
      · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rfl)
  continuous_toFun :=
    continuous_quot_lift _ ((suspMk B).continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))

/- Explicit r : MapCone (suspMap hopf) → Susp (MapCone hopf) and q : Susp (MapCone hopf) → MapCone (suspMap hopf)
   with r ∘ q ~ id -/

noncomputable def rU (u : I) : I :=
  ⟨min 1 (2 * (u : ℝ)), le_min (by norm_num) (by linarith [u.2.1]), min_le_left _ _⟩

noncomputable def rS (u s : I) : I :=
  ⟨if (u : ℝ) ≤ 1 / 2 then (s : ℝ) else (2 - 2 * (u : ℝ)) * (s : ℝ) + (2 * (u : ℝ) - 1) / 2,
    by
      have hu0 := u.2.1; have hu1 := u.2.2; have hs0 := s.2.1; have hs1 := s.2.2
      split_ifs with h <;> constructor <;> nlinarith⟩

lemma continuous_rU : Continuous rU :=
  (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _

lemma continuous_rS : Continuous fun p : I × I => rS p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have cu : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have cs : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  refine Continuous.if_le cs
    (((continuous_const.sub (continuous_const.mul cu)).mul cs).add
      (((continuous_const.mul cu).sub continuous_const).div_const _))
    cu continuous_const ?_
  intro p hp; rw [hp]; ring

noncomputable def qS (s : I) : I :=
  ⟨max 0 (min 1 (2 * (s : ℝ) - 1 / 2)), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

noncomputable def qU (s u : I) : I :=
  ⟨if (s : ℝ) ≤ 1 / 4 then 4 * (s : ℝ) * (u : ℝ)
   else if (3 / 4 : ℝ) ≤ (s : ℝ) then (4 - 4 * (s : ℝ)) * (u : ℝ)
   else (u : ℝ),
    by
      have hs0 := s.2.1; have hs1 := s.2.2; have hu0 := u.2.1; have hu1 := u.2.2
      split_ifs with h1 h2 <;> constructor <;> nlinarith⟩

lemma continuous_qS : Continuous qS :=
  (continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))).subtype_mk _

lemma continuous_qU : Continuous fun p : I × I => qU p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have cs : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have cu : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hb2 : Continuous fun p : I × I =>
      if (3 / 4 : ℝ) ≤ (p.1 : ℝ) then (4 - 4 * (p.1 : ℝ)) * (p.2 : ℝ) else (p.2 : ℝ) := by
    refine Continuous.if_le ((continuous_const.sub (continuous_const.mul cs)).mul cu) cu
      continuous_const cs ?_
    intro p hp; rw [← hp]; ring
  refine Continuous.if_le ((continuous_const.mul cs).mul cu) hb2 cs continuous_const ?_
  intro p hp; rw [hp, if_neg (by norm_num)]; ring

lemma rU_zero : rU 0 = 0 := by apply Subtype.ext; change min (1 : ℝ) (2 * 0) = 0; norm_num
lemma rU_one : rU 1 = 1 := by apply Subtype.ext; change min (1 : ℝ) (2 * 1) = 1; norm_num
lemma rS_zero (s : I) : rS 0 s = s := by
  apply Subtype.ext; change (if (0 : ℝ) ≤ 1 / 2 then (s : ℝ) else _) = (s : ℝ); rw [if_pos (by norm_num)]
lemma rS_one (s : I) : rS 1 s = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  apply Subtype.ext
  change (if (1 : ℝ) ≤ 1 / 2 then _ else (2 - 2 * 1) * (s : ℝ) + (2 * 1 - 1) / 2) = 1 / 2
  rw [if_neg (by norm_num)]; ring

lemma qS_zero : qS 0 = 0 := by apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * 0 - 1 / 2)) = 0; norm_num
lemma qS_one : qS 1 = 1 := by apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * 1 - 1 / 2)) = 1; norm_num
lemma qU_zero_left (u : I) : qU 0 u = 0 := by
  apply Subtype.ext; change (if (0 : ℝ) ≤ 1 / 4 then 4 * 0 * (u : ℝ) else _) = 0
  rw [if_pos (by norm_num)]; ring
lemma qU_one_left (u : I) : qU 1 u = 0 := by
  apply Subtype.ext
  change (if (1 : ℝ) ≤ 1 / 4 then _ else if (3 / 4 : ℝ) ≤ 1 then (4 - 4 * 1) * (u : ℝ) else _) = 0
  rw [if_neg (by norm_num), if_pos (by norm_num)]; ring
lemma qU_zero_right (s : I) : qU s 0 = 0 := by
  apply Subtype.ext
  change (if (s : ℝ) ≤ 1 / 4 then 4 * (s : ℝ) * 0 else if (3 / 4 : ℝ) ≤ (s : ℝ) then (4 - 4 * (s : ℝ)) * 0 else 0) = 0
  split_ifs <;> ring

noncomputable def coneSuspToSuspCone {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : C(MapCone (suspMap f), Susp (MapCone f)) where
  toFun := Quotient.lift
    (Sum.elim
      (Quotient.lift (fun p : I × B => suspMk (MapCone f) (p.1, coneInl f p.2))
        (fun ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h => by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
          · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · rfl))
      (fun p : I × Susp A =>
        Quotient.liftOn p.2 (fun q : I × A => suspMk (MapCone f) (rS p.1 q.1, coneInr f (rU p.1, q.2)))
          (fun ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · by_cases hu : (p.1 : ℝ) ≤ 1 / 2
              · have hs0 : rS p.1 0 = 0 := by
                  apply Subtype.ext; change (if (p.1 : ℝ) ≤ 1 / 2 then (0 : ℝ) else _) = 0; rw [if_pos hu]
                rw [hs0]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
              · have hu1 : rU p.1 = 1 := by
                  apply Subtype.ext; change min (1 : ℝ) (2 * (p.1 : ℝ)) = 1; exact min_eq_left (by linarith)
                rw [hu1]; exact congrArg (fun z => suspMk (MapCone f) (rS p.1 0, z))
                  (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
            · by_cases hu : (p.1 : ℝ) ≤ 1 / 2
              · have hs1 : rS p.1 1 = 1 := by
                  apply Subtype.ext; change (if (p.1 : ℝ) ≤ 1 / 2 then (1 : ℝ) else _) = 1; rw [if_pos hu]
                rw [hs1]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · have hu1 : rU p.1 = 1 := by
                  apply Subtype.ext; change min (1 : ℝ) (2 * (p.1 : ℝ)) = 1; exact min_eq_left (by linarith)
                rw [hu1]; exact congrArg (fun z => suspMk (MapCone f) (rS p.1 1, z))
                  (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
            · rfl)))
    (fun y₁ y₂ h => by
      rcases y₁ with sb₁ | ⟨u₁, sa₁⟩ <;> rcases y₂ with sb₂ | ⟨u₂, sa₂⟩
      · change sb₁ = sb₂ at h; subst h; rfl
      · rcases h with ⟨rfl, hfa⟩
        obtain ⟨⟨s, a⟩, rfl⟩ := Quotient.exists_rep sa₂
        rw [← hfa]
        change suspMk (MapCone f) (s, coneInl f (f a)) = suspMk (MapCone f) (rS 0 s, coneInr f (rU 0, a))
        rw [rS_zero, rU_zero]
        exact congrArg (fun z => suspMk (MapCone f) (s, z)) (Quotient.sound ⟨rfl, rfl⟩)
      · rcases h with ⟨rfl, hfa⟩
        obtain ⟨⟨s, a⟩, rfl⟩ := Quotient.exists_rep sa₁
        rw [← hfa]
        change suspMk (MapCone f) (rS 0 s, coneInr f (rU 0, a)) = suspMk (MapCone f) (s, coneInl f (f a))
        rw [rS_zero, rU_zero]
        exact congrArg (fun z => suspMk (MapCone f) (s, z)) (Quotient.sound ⟨rfl, rfl⟩)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hfa⟩ | ⟨rfl, rfl⟩
        · obtain ⟨⟨s₁, a₁⟩, rfl⟩ := Quotient.exists_rep sa₁
          obtain ⟨⟨s₂, a₂⟩, rfl⟩ := Quotient.exists_rep sa₂
          change suspMk (MapCone f) (rS 1 s₁, coneInr f (rU 1, a₁)) =
                 suspMk (MapCone f) (rS 1 s₂, coneInr f (rU 1, a₂))
          rw [rS_one, rS_one, rU_one]
          exact congrArg (fun z => suspMk (MapCone f) (_, z)) (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
        · obtain ⟨⟨s₁, a₁⟩, rfl⟩ := Quotient.exists_rep sa₁
          obtain ⟨⟨s₂, a₂⟩, rfl⟩ := Quotient.exists_rep sa₂
          change suspMk (MapCone f) (rS 0 s₁, coneInr f (rU 0, a₁)) =
                 suspMk (MapCone f) (rS 0 s₂, coneInr f (rU 0, a₂))
          rw [rS_zero, rS_zero, rU_zero]
          have hrel : suspRel B (s₁, f a₁) (s₂, f a₂) := Quotient.exact hfa
          have hc1 : coneInr f (0, a₁) = coneInl f (f a₁) := Quotient.sound ⟨rfl, rfl⟩
          have hc2 : coneInr f (0, a₂) = coneInl f (f a₂) := Quotient.sound ⟨rfl, rfl⟩
          rw [hc1, hc2]
          rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hf⟩
          · exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
          · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · rw [hf]
        · rfl)
  continuous_toFun := by
    apply continuous_quot_lift
    apply Continuous.sumElim
    · exact continuous_quot_lift _ ((suspMk (MapCone f)).continuous.comp
        (continuous_fst.prodMk ((coneInl f).continuous.comp continuous_snd)))
    · apply continuous_of_prod_quotient (suspSetoid A)
      exact (suspMk (MapCone f)).continuous.comp
        ((continuous_rS.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          ((coneInr f).continuous.comp ((continuous_rU.comp continuous_fst).prodMk
            (continuous_snd.comp continuous_snd))))

noncomputable def suspConeToConeSusp {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : C(Susp (MapCone f), MapCone (suspMap f)) where
  toFun := Quotient.lift
    (fun p : I × MapCone f =>
      Quotient.liftOn p.2 (fun y : B ⊕ (I × A) => match y with
        | Sum.inl b => coneInl (suspMap f) (suspMk B (qS p.1, b))
        | Sum.inr (u, a) => coneInr (suspMap f) (qU p.1 u, suspMk A (qS p.1, a)))
        (fun y₁ y₂ h => by
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
          · change b₁ = b₂ at h; rw [h]
          · rcases h with ⟨rfl, rfl⟩
            dsimp only; rw [qU_zero_right]
            exact Quotient.sound ⟨rfl, rfl⟩
          · rcases h with ⟨rfl, rfl⟩
            dsimp only; rw [qU_zero_right]
            exact Quotient.sound ⟨rfl, rfl⟩
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
            · dsimp only
              by_cases hs1 : (p.1 : ℝ) ≤ 1 / 4
              · have hqs : qS p.1 = 0 := by
                  apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * (p.1 : ℝ) - 1 / 2)) = 0
                  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
                rw [hqs]
                exact congrArg (fun z => coneInr (suspMap f) (qU p.1 1, z))
                  (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
              · by_cases hs2 : (3 / 4 : ℝ) ≤ (p.1 : ℝ)
                · have hqs : qS p.1 = 1 := by
                    apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * (p.1 : ℝ) - 1 / 2)) = 1
                    rw [min_eq_left (by linarith)]; norm_num
                  rw [hqs]
                  exact congrArg (fun z => coneInr (suspMap f) (qU p.1 1, z))
                    (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                · have hqu : qU p.1 1 = 1 := by
                    apply Subtype.ext
                    change (if (p.1 : ℝ) ≤ 1 / 4 then _ else if (3 / 4 : ℝ) ≤ (p.1 : ℝ) then _ else (1 : ℝ)) = 1
                    rw [if_neg hs1, if_neg hs2]
                  rw [hqu]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
            · dsimp only; rw [qU_zero_right]
              exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, congrArg (fun b => suspMk B (qS p.1, b)) h3⟩))
            · rfl))
    (fun ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
        have hzero : ∀ y : B ⊕ (I × A),
            (match y with
              | Sum.inl b => coneInl (suspMap f) (suspMk B (qS 0, b))
              | Sum.inr (u, a) => coneInr (suspMap f) (qU 0 u, suspMk A (qS 0, a))) =
            coneInl (suspMap f) (suspMk B (0, match y with | Sum.inl b => b | Sum.inr (_, a) => f a)) := by
          intro y; rcases y with b | ⟨u, a⟩
          · dsimp only; rw [qS_zero]
          · dsimp only; rw [qU_zero_left, qS_zero]; exact Quotient.sound ⟨rfl, rfl⟩
        dsimp only
        rw [Quotient.liftOn_mk, Quotient.liftOn_mk, hzero y₁, hzero y₂]
        exact congrArg (coneInl (suspMap f)) (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
        have hone : ∀ y : B ⊕ (I × A),
            (match y with
              | Sum.inl b => coneInl (suspMap f) (suspMk B (qS 1, b))
              | Sum.inr (u, a) => coneInr (suspMap f) (qU 1 u, suspMk A (qS 1, a))) =
            coneInl (suspMap f) (suspMk B (1, match y with | Sum.inl b => b | Sum.inr (_, a) => f a)) := by
          intro y; rcases y with b | ⟨u, a⟩
          · dsimp only; rw [qS_one]
          · dsimp only; rw [qU_one_left, qS_one]; exact Quotient.sound ⟨rfl, rfl⟩
        dsimp only
        rw [Quotient.liftOn_mk, Quotient.liftOn_mk, hone y₁, hone y₂]
        exact congrArg (coneInl (suspMap f)) (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · rfl)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_of_prod_quotient (coneSetoid f)
    let e : I × (B ⊕ (I × A)) ≃ₜ (I × B) ⊕ (I × (I × A)) := Homeomorph.prodSumDistrib
    let g₁ : I × B → MapCone (suspMap f) := fun p => coneInl (suspMap f) (suspMk B (qS p.1, p.2))
    let g₂ : I × (I × A) → MapCone (suspMap f) := fun p =>
      coneInr (suspMap f) (qU p.1 p.2.1, suspMk A (qS p.1, p.2.2))
    have hg₁ : Continuous g₁ := (coneInl (suspMap f)).continuous.comp
      ((suspMk B).continuous.comp ((continuous_qS.comp continuous_fst).prodMk continuous_snd))
    have hg₂ : Continuous g₂ := (coneInr (suspMap f)).continuous.comp
      ((continuous_qU.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((suspMk A).continuous.comp ((continuous_qS.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))))
    refine ((hg₁.sumElim hg₂).comp e.continuous).congr fun ⟨s, y⟩ => ?_
    rcases y with b | ⟨u, a⟩ <;> rfl

lemma continuous_of_prod_susp_cone {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] (f : C(A, B)) (F : I × Susp (MapCone f) → Y)
    (h1 : Continuous fun p : (I × I) × B => F (p.1.1, suspMk (MapCone f) (p.1.2, coneInl f p.2)))
    (h2 : Continuous fun p : (I × I) × (I × A) => F (p.1.1, suspMk (MapCone f) (p.1.2, coneInr f p.2))) :
    Continuous F := by
  apply continuous_of_prod_quotient (suspSetoid (MapCone f)) F
  let e1 : I × (I × MapCone f) ≃ₜ (I × I) × MapCone f := (Homeomorph.prodAssoc I I (MapCone f)).symm
  let F' : (I × I) × MapCone f → Y := fun p => F (p.1.1, suspMk (MapCone f) (p.1.2, p.2))
  have hF' : Continuous F' := by
    apply continuous_of_prod_quotient (coneSetoid f) F'
    let e2 : (I × I) × (B ⊕ (I × A)) ≃ₜ ((I × I) × B) ⊕ ((I × I) × (I × A)) := Homeomorph.prodSumDistrib
    have hsum : (fun p : (I × I) × (B ⊕ (I × A)) => F' (p.1, Quotient.mk (coneSetoid f) p.2)) =
        Sum.elim (fun p : (I × I) × B => F (p.1.1, suspMk (MapCone f) (p.1.2, coneInl f p.2)))
                 (fun p : (I × I) × (I × A) => F (p.1.1, suspMk (MapCone f) (p.1.2, coneInr f p.2))) ∘ e2 := by
      ext ⟨ts, y⟩; cases y <;> rfl
    rw [hsum]
    exact (h1.sumElim h2).comp e2.continuous
  exact hF'.comp e1.continuous

lemma coneSusp_comp_suspCone_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) :
    ContinuousMap.Homotopic ((coneSuspToSuspCone f).comp (suspConeToConeSusp f))
      (ContinuousMap.id (Susp (MapCone f))) := by
  let S₁ : I × I → I := fun p => rS (qU p.1 p.2) (qS p.1)
  let U₁ : I × I → I := fun p => rU (qU p.1 p.2)
  have hS₁_cont : Continuous S₁ := continuous_rS.comp (continuous_qU.prodMk (continuous_qS.comp continuous_fst))
  have hU₁_cont : Continuous U₁ := continuous_rU.comp continuous_qU
  have hS₁_zero_r : ∀ s : I, S₁ (s, 0) = qS s := fun s => by simp only [S₁, qU_zero_right, rS_zero]
  have hU₁_zero_r : ∀ s : I, U₁ (s, 0) = 0 := fun s => by simp only [U₁, qU_zero_right, rU_zero]
  have hS₁_zero_l : ∀ u : I, S₁ (0, u) = 0 := fun u => by simp only [S₁, qU_zero_left, qS_zero, rS_zero]
  have hS₁_one_l : ∀ u : I, S₁ (1, u) = 1 := fun u => by simp only [S₁, qU_one_left, qS_one, rS_zero]
  have hmid_spec : ∀ s : I, S₁ (s, 1) = 0 ∨ S₁ (s, 1) = 1 ∨ U₁ (s, 1) = 1 := fun s => by
    by_cases hs1 : (s : ℝ) ≤ 1 / 8
    · left
      have hqu : (qU s 1 : ℝ) ≤ 1 / 2 := by
        change (if (s : ℝ) ≤ 1 / 4 then 4 * (s : ℝ) * 1 else _) ≤ 1 / 2
        rw [if_pos (by linarith)]; linarith
      have hqs : qS s = 0 := by
        apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * (s : ℝ) - 1 / 2)) = 0
        exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
      apply Subtype.ext
      change (if (qU s 1 : ℝ) ≤ 1 / 2 then (qS s : ℝ) else _) = 0
      rw [if_pos hqu, hqs]; rfl
    · by_cases hs2 : (7 / 8 : ℝ) ≤ (s : ℝ)
      · right; left
        have hqu : (qU s 1 : ℝ) ≤ 1 / 2 := by
          change (if (s : ℝ) ≤ 1 / 4 then _ else if (3 / 4 : ℝ) ≤ (s : ℝ) then (4 - 4 * (s : ℝ)) * 1 else _) ≤ 1 / 2
          rw [if_neg (by linarith), if_pos (by linarith)]; linarith
        have hqs : qS s = 1 := by
          apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * (s : ℝ) - 1 / 2)) = 1
          rw [min_eq_left (by linarith)]; norm_num
        apply Subtype.ext
        change (if (qU s 1 : ℝ) ≤ 1 / 2 then (qS s : ℝ) else _) = 1
        rw [if_pos hqu, hqs]; rfl
      · right; right
        have hqu : (1 / 2 : ℝ) ≤ (qU s 1 : ℝ) := by
          change (1 / 2 : ℝ) ≤ (if (s : ℝ) ≤ 1 / 4 then 4 * (s : ℝ) * 1
            else if (3 / 4 : ℝ) ≤ (s : ℝ) then (4 - 4 * (s : ℝ)) * 1 else 1)
          split_ifs with ha hb <;> linarith
        apply Subtype.ext
        change min (1 : ℝ) (2 * (qU s 1 : ℝ)) = 1
        exact min_eq_left (by linarith)
  let lerpI : I × I × I → I := fun p =>
    ⟨(1 - (p.1 : ℝ)) * (p.2.1 : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ),
      by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2
        have ha0 := p.2.1.2.1; have ha1 := p.2.1.2.2
        have hb0 := p.2.2.2.1; have hb1 := p.2.2.2.2
        constructor <;> nlinarith⟩
  have hlerp_cont : Continuous lerpI :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).subtype_mk _
  -- Intermediate map M : (s, inl b) ↦ (qS s, inl b), (s, inr (u, a)) ↦ (S₁ (s, u), inr (u, a))
  let M_raw : I × MapCone f → Susp (MapCone f) := fun p =>
    Quotient.liftOn p.2 (fun y => match y with
      | Sum.inl b => suspMk (MapCone f) (qS p.1, coneInl f b)
      | Sum.inr (u, a) => suspMk (MapCone f) (S₁ (p.1, u), coneInr f (u, a)))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
        · change b₁ = b₂ at h; rw [h]
        · rcases h with ⟨rfl, rfl⟩; dsimp only; rw [hS₁_zero_r]
          exact congrArg (fun z => suspMk (MapCone f) (qS p.1, z)) (Quotient.sound ⟨rfl, rfl⟩)
        · rcases h with ⟨rfl, rfl⟩; dsimp only; rw [hS₁_zero_r]
          exact congrArg (fun z => suspMk (MapCone f) (qS p.1, z)) (Quotient.sound ⟨rfl, rfl⟩)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · dsimp only
            exact congrArg (fun z => suspMk (MapCone f) (S₁ (p.1, 1), z)) (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
          · dsimp only; rw [hS₁_zero_r]
            exact congrArg (fun z => suspMk (MapCone f) (qS p.1, z)) (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, h3⟩)))
          · rfl)
  have hM_resp : ∀ p₁ p₂ : I × MapCone f, suspRel (MapCone f) p₁ p₂ → M_raw p₁ = M_raw p₂ := by
    intro ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;>
        change suspMk (MapCone f) _ = suspMk (MapCone f) _ <;>
        simp only [qS_zero, hS₁_zero_l] <;> exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;>
        change suspMk (MapCone f) _ = suspMk (MapCone f) _ <;>
        simp only [qS_one, hS₁_one_l] <;> exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rfl
  let M : C(Susp (MapCone f), Susp (MapCone f)) :=
    ⟨Quotient.lift M_raw hM_resp, by
      apply continuous_quot_lift
      apply continuous_of_prod_quotient (coneSetoid f)
      let e : I × (B ⊕ (I × A)) ≃ₜ (I × B) ⊕ (I × (I × A)) := Homeomorph.prodSumDistrib
      have hsum : (fun p : I × (B ⊕ (I × A)) => M_raw (p.1, Quotient.mk (coneSetoid f) p.2)) =
          Sum.elim (fun p : I × B => suspMk (MapCone f) (qS p.1, coneInl f p.2))
                   (fun p : I × (I × A) => suspMk (MapCone f) (S₁ (p.1, p.2.1), coneInr f p.2)) ∘ e := by
        ext ⟨s, y⟩; cases y <;> rfl
      rw [hsum]
      exact (((suspMk (MapCone f)).continuous.comp ((continuous_qS.comp continuous_fst).prodMk
          ((coneInl f).continuous.comp continuous_snd))).sumElim
        ((suspMk (MapCone f)).continuous.comp ((hS₁_cont.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk ((coneInr f).continuous.comp continuous_snd)))).comp e.continuous⟩
  -- Homotopy 1: (r ∘ q) ~ M
  let H1Fun : I × Susp (MapCone f) → Susp (MapCone f) := fun ⟨t, qx⟩ =>
    Quotient.liftOn qx (fun ⟨s, c⟩ =>
      Quotient.liftOn c (fun y => match y with
        | Sum.inl b => suspMk (MapCone f) (qS s, coneInl f b)
        | Sum.inr (u, a) => suspMk (MapCone f) (S₁ (s, u), coneInr f (lerpI (t, U₁ (s, u), u), a)))
        (fun y₁ y₂ h => by
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
          · change b₁ = b₂ at h; rw [h]
          · rcases h with ⟨rfl, rfl⟩
            have h0 : lerpI (t, U₁ (s, 0), 0) = 0 := by
              apply Subtype.ext; rw [hU₁_zero_r]; change (1 - (t : ℝ)) * 0 + (t : ℝ) * 0 = 0; ring
            dsimp only; rw [hS₁_zero_r, h0]
            exact congrArg (fun z => suspMk (MapCone f) (qS s, z)) (Quotient.sound ⟨rfl, rfl⟩)
          · rcases h with ⟨rfl, rfl⟩
            have h0 : lerpI (t, U₁ (s, 0), 0) = 0 := by
              apply Subtype.ext; rw [hU₁_zero_r]; change (1 - (t : ℝ)) * 0 + (t : ℝ) * 0 = 0; ring
            dsimp only; rw [hS₁_zero_r, h0]
            exact congrArg (fun z => suspMk (MapCone f) (qS s, z)) (Quotient.sound ⟨rfl, rfl⟩)
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
            · dsimp only
              rcases hmid_spec s with h0 | h1 | h1
              · rw [h0]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
              · rw [h1]; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · have hl1 : lerpI (t, U₁ (s, 1), 1) = 1 := by
                  apply Subtype.ext; rw [h1]; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
                rw [hl1]
                exact congrArg (fun z => suspMk (MapCone f) (S₁ (s, 1), z)) (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
            · have h0 : lerpI (t, U₁ (s, 0), 0) = 0 := by
                apply Subtype.ext; rw [hU₁_zero_r]; change (1 - (t : ℝ)) * 0 + (t : ℝ) * 0 = 0; ring
              dsimp only; rw [hS₁_zero_r, h0]
              exact congrArg (fun z => suspMk (MapCone f) (qS s, z)) (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, h3⟩)))
            · rfl))
      (fun ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;>
            change suspMk (MapCone f) _ = suspMk (MapCone f) _ <;>
            simp only [qS_zero, hS₁_zero_l] <;> exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
        · obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;>
            change suspMk (MapCone f) _ = suspMk (MapCone f) _ <;>
            simp only [qS_one, hS₁_one_l] <;> exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rfl)
  have hH1 : ContinuousMap.Homotopic ((coneSuspToSuspCone f).comp (suspConeToConeSusp f)) M := by
    refine ⟨{
      toContinuousMap := ⟨H1Fun, continuous_of_prod_susp_cone f H1Fun
        ((suspMk (MapCone f)).continuous.comp
          ((continuous_qS.comp (continuous_snd.comp continuous_fst)).prodMk
            ((coneInl f).continuous.comp continuous_snd)))
        ((suspMk (MapCone f)).continuous.comp
          ((hS₁_cont.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
            ((coneInr f).continuous.comp
              ((hlerp_cont.comp ((continuous_fst.comp continuous_fst).prodMk
                ((hU₁_cont.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
                  (continuous_fst.comp continuous_snd)))).prodMk
                (continuous_snd.comp continuous_snd)))))⟩
      map_zero_left := fun qx => by
        obtain ⟨⟨s, c⟩, rfl⟩ := Quotient.exists_rep qx
        obtain ⟨y, rfl⟩ := Quotient.exists_rep c
        rcases y with b | ⟨u, a⟩
        · rfl
        · change suspMk (MapCone f) (S₁ (s, u), coneInr f (lerpI (0, U₁ (s, u), u), a)) =
                 suspMk (MapCone f) (S₁ (s, u), coneInr f (U₁ (s, u), a))
          have h0 : lerpI (0, U₁ (s, u), u) = U₁ (s, u) := by
            apply Subtype.ext; change (1 - (0 : ℝ)) * (U₁ (s, u) : ℝ) + (0 : ℝ) * (u : ℝ) = _; ring
          rw [h0]
      map_one_left := fun qx => by
        obtain ⟨⟨s, c⟩, rfl⟩ := Quotient.exists_rep qx
        obtain ⟨y, rfl⟩ := Quotient.exists_rep c
        rcases y with b | ⟨u, a⟩
        · rfl
        · change suspMk (MapCone f) (S₁ (s, u), coneInr f (lerpI (1, U₁ (s, u), u), a)) =
                 suspMk (MapCone f) (S₁ (s, u), coneInr f (u, a))
          have h1 : lerpI (1, U₁ (s, u), u) = u := by
            apply Subtype.ext; change (1 - (1 : ℝ)) * (U₁ (s, u) : ℝ) + (1 : ℝ) * (u : ℝ) = _; ring
          rw [h1] }⟩
  -- Homotopy 2: M ~ id
  let H2Fun : I × Susp (MapCone f) → Susp (MapCone f) := fun ⟨t, qx⟩ =>
    Quotient.liftOn qx (fun ⟨s, c⟩ =>
      Quotient.liftOn c (fun y => match y with
        | Sum.inl b => suspMk (MapCone f) (lerpI (t, qS s, s), coneInl f b)
        | Sum.inr (u, a) => suspMk (MapCone f) (lerpI (t, S₁ (s, u), s), coneInr f (u, a)))
        (fun y₁ y₂ h => by
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
          · change b₁ = b₂ at h; rw [h]
          · rcases h with ⟨rfl, rfl⟩; dsimp only; rw [hS₁_zero_r]
            exact congrArg (fun z => suspMk (MapCone f) (lerpI (t, qS s, s), z)) (Quotient.sound ⟨rfl, rfl⟩)
          · rcases h with ⟨rfl, rfl⟩; dsimp only; rw [hS₁_zero_r]
            exact congrArg (fun z => suspMk (MapCone f) (lerpI (t, qS s, s), z)) (Quotient.sound ⟨rfl, rfl⟩)
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
            · dsimp only
              exact congrArg (fun z => suspMk (MapCone f) (lerpI (t, S₁ (s, 1), s), z))
                (Quotient.sound (Or.inl ⟨rfl, rfl⟩))
            · dsimp only; rw [hS₁_zero_r]
              exact congrArg (fun z => suspMk (MapCone f) (lerpI (t, qS s, s), z))
                (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, h3⟩)))
            · rfl))
      (fun ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hl0 : lerpI (t, 0, 0) = 0 := by
            apply Subtype.ext; change (1 - (t : ℝ)) * 0 + (t : ℝ) * 0 = 0; ring
          obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;>
            change suspMk (MapCone f) _ = suspMk (MapCone f) _ <;>
            simp only [qS_zero, hS₁_zero_l, hl0] <;> exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
        · have hl1 : lerpI (t, 1, 1) = 1 := by
            apply Subtype.ext; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
          obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
          rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩ <;>
            change suspMk (MapCone f) _ = suspMk (MapCone f) _ <;>
            simp only [qS_one, hS₁_one_l, hl1] <;> exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rfl)
  have hH2 : ContinuousMap.Homotopic M (ContinuousMap.id (Susp (MapCone f))) := by
    refine ⟨{
      toContinuousMap := ⟨H2Fun, continuous_of_prod_susp_cone f H2Fun
        ((suspMk (MapCone f)).continuous.comp
          ((hlerp_cont.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_qS.comp (continuous_snd.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_fst)))).prodMk
            ((coneInl f).continuous.comp continuous_snd)))
        ((suspMk (MapCone f)).continuous.comp
          ((hlerp_cont.comp ((continuous_fst.comp continuous_fst).prodMk
            ((hS₁_cont.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
              (continuous_snd.comp continuous_fst)))).prodMk
            ((coneInr f).continuous.comp continuous_snd)))⟩
      map_zero_left := fun qx => by
        obtain ⟨⟨s, c⟩, rfl⟩ := Quotient.exists_rep qx
        obtain ⟨y, rfl⟩ := Quotient.exists_rep c
        rcases y with b | ⟨u, a⟩
        · change suspMk (MapCone f) (lerpI (0, qS s, s), coneInl f b) = suspMk (MapCone f) (qS s, coneInl f b)
          have h0 : lerpI (0, qS s, s) = qS s := by
            apply Subtype.ext; change (1 - (0 : ℝ)) * (qS s : ℝ) + (0 : ℝ) * (s : ℝ) = _; ring
          rw [h0]
        · change suspMk (MapCone f) (lerpI (0, S₁ (s, u), s), coneInr f (u, a)) =
                 suspMk (MapCone f) (S₁ (s, u), coneInr f (u, a))
          have h0 : lerpI (0, S₁ (s, u), s) = S₁ (s, u) := by
            apply Subtype.ext; change (1 - (0 : ℝ)) * (S₁ (s, u) : ℝ) + (0 : ℝ) * (s : ℝ) = _; ring
          rw [h0]
      map_one_left := fun qx => by
        obtain ⟨⟨s, c⟩, rfl⟩ := Quotient.exists_rep qx
        obtain ⟨y, rfl⟩ := Quotient.exists_rep c
        rcases y with b | ⟨u, a⟩
        · change suspMk (MapCone f) (lerpI (1, qS s, s), coneInl f b) = suspMk (MapCone f) (s, coneInl f b)
          have h1 : lerpI (1, qS s, s) = s := by
            apply Subtype.ext; change (1 - (1 : ℝ)) * (qS s : ℝ) + (1 : ℝ) * (s : ℝ) = _; ring
          rw [h1]
        · change suspMk (MapCone f) (lerpI (1, S₁ (s, u), s), coneInr f (u, a)) =
                 suspMk (MapCone f) (s, coneInr f (u, a))
          have h1 : lerpI (1, S₁ (s, u), s) = s := by
            apply Subtype.ext; change (1 - (1 : ℝ)) * (S₁ (s, u) : ℝ) + (1 : ℝ) * (s : ℝ) = _; ring
          rw [h1] }⟩
  exact hH1.trans hH2

lemma cone_susp_hopf_sq2_ne_zero :
    ∃ y : Cohom 3 (MapCone (suspMap hopf)), Sq2 y ≠ 0 := by
  obtain ⟨y, hy⟩ := susp_cone_hopf_sq2_ne_zero
  refine ⟨pullback (coneSuspToSuspCone hopf) y, ?_⟩
  rw [← pullback_Sq2]
  intro h0
  have hpb := congrArg (pullback (suspConeToConeSusp hopf)) h0
  rw [map_zero, ← pullback_comp] at hpb
  have hid := congrFun (congrArg DFunLike.coe
    (pullback_eq_of_homotopic (n := 5) (coneSusp_comp_suspCone_homotopic hopf))) (Sq2 y)
  rw [pullback_id] at hid
  rw [hid] at hpb
  exact hy hpb

/- 6E. Homeomorphisms `Susp (Sphere n) ≃ₜ Sphere (n + 1)`, Cone homotopy invariance,
       Nullhomotopy ⇒ `Sq2 = 0`, Cube Quotient, Quaternion Rotation & `OMA.solution` -/

noncomputable def suspSphereHomeo (n : ℕ) : Susp (Sphere n) ≃ₜ Sphere (n + 1) := by
  let Φ_raw : I × Sphere n → Sphere (n + 1) := fun ⟨s, p⟩ =>
    let z : ℝ := 2 * (s : ℝ) - 1
    let ρ : ℝ := 2 * Real.sqrt ((s : ℝ) * (1 - (s : ℝ)))
    let v : EuclideanSpace ℝ (Fin (n + 2)) :=
      (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (Fin.snoc (α := fun _ => ℝ) (fun i => ρ * p.1 i) z)
    ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hp : ∑ i : Fin (n + 1), (p.1 i) ^ 2 = 1 := by
          have h1 : ∑ i : Fin (n + 1), ‖p.1 i‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
          simpa [Real.norm_eq_abs, sq_abs] using h1
        have hρ2 : ρ ^ 2 = 4 * ((s : ℝ) * (1 - (s : ℝ))) := by
          simp only [ρ, mul_pow, Real.sq_sqrt (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2))]; ring
        have hsum1 : ∑ i : Fin (n + 1), ‖v i.castSucc‖ ^ 2 = ρ ^ 2 := by
          simp only [v, WithLp.equiv_symm_apply, Fin.snoc_castSucc, Real.norm_eq_abs, sq_abs,
            mul_pow, ← Finset.mul_sum, hp, mul_one]
        have hlast : ‖v (Fin.last (n + 1))‖ ^ 2 = z ^ 2 := by
          simp only [v, WithLp.equiv_symm_apply, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
        rw [hsum1, hlast, hρ2]; simp only [z]; ring
      nlinarith [norm_nonneg v]⟩
  have hΦ_cont : Continuous Φ_raw := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have cs : Continuous fun x : I × Sphere n => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cρ : Continuous fun x : I × Sphere n => 2 * Real.sqrt ((x.1 : ℝ) * (1 - (x.1 : ℝ))) :=
      continuous_const.mul (Real.continuous_sqrt.comp (cs.mul (continuous_const.sub cs)))
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun x : I × Sphere n =>
          Fin.snoc (α := fun _ => ℝ) (fun k => 2 * Real.sqrt ((x.1 : ℝ) * (1 - (x.1 : ℝ))) * x.2.1 k)
            (2 * (x.1 : ℝ) - 1) (Fin.last (n + 1))) = fun x => 2 * (x.1 : ℝ) - 1 := by
        funext x; exact Fin.snoc_last _ _
      rw [this]; exact (continuous_const.mul cs).sub continuous_const
    · have : (fun x : I × Sphere n =>
          Fin.snoc (α := fun _ => ℝ) (fun k => 2 * Real.sqrt ((x.1 : ℝ) * (1 - (x.1 : ℝ))) * x.2.1 k)
            (2 * (x.1 : ℝ) - 1) j.castSucc) =
          fun x => 2 * Real.sqrt ((x.1 : ℝ) * (1 - (x.1 : ℝ))) * x.2.1 j := by
        funext x; exact Fin.snoc_castSucc _ _ j
      rw [this]; exact cρ.mul ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp (continuous_subtype_val.comp continuous_snd))
  have hΦ_resp : ∀ x y, suspRel (Sphere n) x y → Φ_raw x = Φ_raw y := by
    intro ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Φ_raw]
      · simp [Φ_raw]
    · apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Φ_raw]
      · simp [Φ_raw]
    · rfl
  let Φ : Susp (Sphere n) → Sphere (n + 1) := Quotient.lift Φ_raw hΦ_resp
  have hΦ_mk : ∀ p : I × Sphere n, Φ (suspMk (Sphere n) p) = Φ_raw p := fun _ => rfl
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨⟨s₁, p₁⟩, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨⟨s₂, p₂⟩, rfl⟩ := Quotient.exists_rep q₂
      have hlast : (Φ_raw (s₁, p₁)).1 (Fin.last (n + 1)) = (Φ_raw (s₂, p₂)).1 (Fin.last (n + 1)) :=
        congrArg (fun q : Sphere (n + 1) => q.1 (Fin.last (n + 1))) h
      simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_last] at hlast
      have hs : s₁ = s₂ := Subtype.ext (by linarith)
      subst hs
      by_cases h0 : (s₁ : ℝ) = 0
      · have hs0 : s₁ = 0 := Subtype.ext h0; subst hs0; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
      · by_cases h1 : (s₁ : ℝ) = 1
        · have hs1 : s₁ = 1 := Subtype.ext h1; subst hs1; exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · have hρ_pos : 0 < 2 * Real.sqrt ((s₁ : ℝ) * (1 - (s₁ : ℝ))) := by
            have hs0' : 0 < (s₁ : ℝ) := lt_of_le_of_ne s₁.2.1 (Ne.symm h0)
            have hs1' : 0 < 1 - (s₁ : ℝ) := sub_pos.mpr (lt_of_le_of_ne s₁.2.2 h1)
            positivity
          have hp : p₁ = p₂ := by
            apply Subtype.ext; ext j
            have hj : 2 * Real.sqrt ((s₁ : ℝ) * (1 - (s₁ : ℝ))) * p₁.1 j =
                2 * Real.sqrt ((s₁ : ℝ) * (1 - (s₁ : ℝ))) * p₂.1 j := by
              have h' := congrArg (fun q : Sphere (n + 1) => q.1 j.castSucc) h
              change (Φ_raw (s₁, p₁)).1 j.castSucc = (Φ_raw (s₁, p₂)).1 j.castSucc at h'
              simpa only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_castSucc] using h'
            exact mul_left_cancel₀ hρ_pos.ne' hj
          subst hp; rfl
    · intro q
      let z := q.1 (Fin.last (n + 1))
      have hz2 : z ^ 2 ≤ 1 := by
        have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
        have hnn : 0 ≤ ∑ i : Fin (n + 1), ‖q.1 i.castSucc‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        simp only [Real.norm_eq_abs, sq_abs] at hsq hnn; linarith
      have hz_lo : -1 ≤ z := by nlinarith
      have hz_hi : z ≤ 1 := by nlinarith
      let s : I := ⟨(z + 1) / 2, by linarith, by linarith⟩
      by_cases h1 : z = 1
      · refine ⟨suspMk (Sphere n) (1, ⟨EuclideanSpace.single 0 1, by simp⟩), ?_⟩
        rw [hΦ_mk]
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_last]; change 2 * (1 : ℝ) - 1 = z; linarith
        · have hsum : ∑ k : Fin (n + 1), (q.1 k.castSucc) ^ 2 = 0 := by
            have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
            simp only [Real.norm_eq_abs, sq_abs] at hsq
            have : z ^ 2 = 1 := by rw [h1]; norm_num
            linarith
          have hj0 : (q.1 j.castSucc) ^ 2 = 0 :=
            le_antisymm (by
              have := Finset.single_le_sum (f := fun k : Fin (n + 1) => (q.1 k.castSucc) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              linarith) (sq_nonneg _)
          have hq0 : q.1 j.castSucc = 0 := sq_eq_zero_iff.mp hj0
          simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_castSucc, hq0]
          change 2 * Real.sqrt ((1 : ℝ) * (1 - 1)) * _ = 0; simp
      · by_cases hm1 : z = -1
        · refine ⟨suspMk (Sphere n) (0, ⟨EuclideanSpace.single 0 1, by simp⟩), ?_⟩
          rw [hΦ_mk]
          apply Subtype.ext; ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_last]; change 2 * (0 : ℝ) - 1 = z; linarith
          · have hsum : ∑ k : Fin (n + 1), (q.1 k.castSucc) ^ 2 = 0 := by
              have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
              simp only [Real.norm_eq_abs, sq_abs] at hsq
              have : z ^ 2 = 1 := by rw [hm1]; norm_num
              linarith
            have hj0 : (q.1 j.castSucc) ^ 2 = 0 :=
              le_antisymm (by
                have := Finset.single_le_sum (f := fun k : Fin (n + 1) => (q.1 k.castSucc) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                linarith) (sq_nonneg _)
            have hq0 : q.1 j.castSucc = 0 := sq_eq_zero_iff.mp hj0
            simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_castSucc, hq0]
            change 2 * Real.sqrt ((0 : ℝ) * (1 - 0)) * _ = 0; simp
        · have hdrop_sq : ‖dropLastVec q.1‖ ^ 2 = 1 - z ^ 2 := by
            have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
            rw [EuclideanSpace.norm_sq_eq]
            simp only [dropLastVec, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs] at hsq ⊢
            linarith
          have h1z : 0 < 1 - z ^ 2 := by nlinarith [lt_of_le_of_ne hz_lo (Ne.symm hm1), lt_of_le_of_ne hz_hi h1]
          have hdrop_pos : 0 < ‖dropLastVec q.1‖ := by
            have : 0 < ‖dropLastVec q.1‖ ^ 2 := by linarith
            nlinarith [norm_nonneg (dropLastVec q.1)]
          let p : Sphere n := ⟨‖dropLastVec q.1‖⁻¹ • dropLastVec q.1, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdrop_pos.ne']⟩
          refine ⟨suspMk (Sphere n) (s, p), ?_⟩
          rw [hΦ_mk]
          have hρ : 2 * Real.sqrt ((s : ℝ) * (1 - (s : ℝ))) = ‖dropLastVec q.1‖ := by
            have h1 : (s : ℝ) * (1 - (s : ℝ)) = (1 - z ^ 2) / 4 := by simp only [s]; ring
            have h2 : (2 * Real.sqrt ((s : ℝ) * (1 - (s : ℝ)))) ^ 2 = ‖dropLastVec q.1‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2)), h1, hdrop_sq]; ring
            nlinarith [Real.sqrt_nonneg ((s : ℝ) * (1 - (s : ℝ))), hdrop_pos]
          apply Subtype.ext; ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_last]; change 2 * ((z + 1) / 2) - 1 = z; ring
          · simp only [Φ_raw, WithLp.equiv_symm_apply, Fin.snoc_castSucc, hρ, p, PiLp.smul_apply, smul_eq_mul]
            rw [← mul_assoc, mul_inv_cancel₀ hdrop_pos.ne', one_mul]; rfl
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ_bij) (continuous_quot_lift _ hΦ_cont)

def homeoToCMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) : C(A, B) :=
  ⟨e, e.continuous⟩

def coneHomeoOfHomeo {A A' B B' : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B']
    (eA : A ≃ₜ A') (eB : B ≃ₜ B') (f : C(A, B)) :
    MapCone f ≃ₜ MapCone ((homeoToCMap eB).comp (f.comp (homeoToCMap eA.symm))) := by
  let f' : C(A', B') := (homeoToCMap eB).comp (f.comp (homeoToCMap eA.symm))
  let toF : MapCone f → MapCone f' := Quotient.lift
    (Sum.elim (fun b => coneInl f' (eB b)) (fun p => coneInr f' (p.1, eA p.2)))
    (fun y₁ y₂ h => by
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
      · change b₁ = b₂ at h; subst h; rfl
      · rcases h with ⟨rfl, rfl⟩
        change coneInl f' (eB (f a₂)) = coneInr f' (0, eA a₂)
        exact Quotient.sound (show coneRel f' (Sum.inl (eB (f a₂))) (Sum.inr (0, eA a₂)) from
          ⟨rfl, by simp [f', homeoToCMap]⟩)
      · rcases h with ⟨rfl, rfl⟩
        change coneInr f' (0, eA a₁) = coneInl f' (eB (f a₁))
        exact Quotient.sound (show coneRel f' (Sum.inr (0, eA a₁)) (Sum.inl (eB (f a₁))) from
          ⟨rfl, by simp [f', homeoToCMap]⟩)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
        · exact Quotient.sound (show coneRel f' _ _ from Or.inl ⟨rfl, rfl⟩)
        · exact Quotient.sound (show coneRel f' _ _ from Or.inr (Or.inl ⟨rfl, rfl, by simp [f', homeoToCMap, h3]⟩))
        · rfl)
  let invF : MapCone f' → MapCone f := Quotient.lift
    (Sum.elim (fun b' => coneInl f (eB.symm b')) (fun p => coneInr f (p.1, eA.symm p.2)))
    (fun y₁ y₂ h => by
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
      · change b₁ = b₂ at h; subst h; rfl
      · rcases h with ⟨rfl, hfa⟩
        have h' : f (eA.symm a₂) = eB.symm b₁ := by rw [← hfa]; simp [f', homeoToCMap]
        exact Quotient.sound (show coneRel f _ _ from ⟨rfl, h'⟩)
      · rcases h with ⟨rfl, hfa⟩
        have h' : f (eA.symm a₁) = eB.symm b₂ := by rw [← hfa]; simp [f', homeoToCMap]
        exact Quotient.sound (show coneRel f _ _ from ⟨rfl, h'⟩)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
        · exact Quotient.sound (show coneRel f _ _ from Or.inl ⟨rfl, rfl⟩)
        · have h' : f (eA.symm a₁) = f (eA.symm a₂) := eB.injective h3
          exact Quotient.sound (show coneRel f _ _ from Or.inr (Or.inl ⟨rfl, rfl, h'⟩))
        · rfl)
  exact {
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      rcases y with b | ⟨u, a⟩
      · change coneInl f (eB.symm (eB b)) = coneInl f b; simp
      · change coneInr f (u, eA.symm (eA a)) = coneInr f (u, a); simp
    right_inv := fun x => by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      rcases y with b' | ⟨u, a'⟩
      · change coneInl f' (eB (eB.symm b')) = coneInl f' b'; simp
      · change coneInr f' (u, eA (eA.symm a')) = coneInr f' (u, a'); simp
    continuous_toFun := continuous_quot_lift _
      (((coneInl f').continuous.comp eB.continuous).sumElim
        ((coneInr f').continuous.comp (continuous_fst.prodMk (eA.continuous.comp continuous_snd))))
    continuous_invFun := continuous_quot_lift _
      (((coneInl f).continuous.comp eB.symm.continuous).sumElim
        ((coneInr f).continuous.comp (continuous_fst.prodMk (eA.symm.continuous.comp continuous_snd)))) }

noncomputable def hopf43 : C(Sphere 4, Sphere 3) :=
  (homeoToCMap (suspSphereHomeo 2)).comp ((suspMap hopf).comp (homeoToCMap (suspSphereHomeo 3).symm))

lemma cone_hopf43_sq2_ne_zero : ∃ y : Cohom 3 (MapCone hopf43), Sq2 y ≠ 0 := by
  let e : MapCone (suspMap hopf) ≃ₜ MapCone hopf43 :=
    coneHomeoOfHomeo (suspSphereHomeo 3) (suspSphereHomeo 2) (suspMap hopf)
  obtain ⟨y, hy⟩ := cone_susp_hopf_sq2_ne_zero
  refine ⟨pullback (homeoToCMap e.symm) y, ?_⟩
  rw [← pullback_Sq2]
  intro h0
  have hpb := congrArg (pullback (homeoToCMap e)) h0
  rw [map_zero, ← pullback_comp] at hpb
  have hid : (homeoToCMap e.symm).comp (homeoToCMap e) = ContinuousMap.id _ := by
    ext x; exact e.left_inv x
  rw [hid, pullback_id] at hpb
  exact hy hpb

/- Homotopy invariance of MapCone (one-sided retraction Ψ ∘ Φ ~ id suffices!) -/

lemma cone_sq2_eq_zero_of_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] {f g : C(A, B)}
    (hH : ContinuousMap.Homotopic f g)
    (hg : ∀ z : Cohom 3 (MapCone g), Sq2 z = 0) :
    ∀ y : Cohom 3 (MapCone f), Sq2 y = 0 := by
  obtain ⟨H⟩ := hH
  let u2 : I → I := fun u => ⟨min 1 (2 * (u : ℝ)), le_min (by norm_num) (by linarith [u.2.1]), min_le_left _ _⟩
  let u2m1 : I → I := fun u => ⟨max 0 (2 * (u : ℝ) - 1), le_max_left _ _, max_le (by norm_num) (by linarith [u.2.2])⟩
  let u1m2 : I → I := fun u => ⟨max 0 (1 - 2 * (u : ℝ)), le_max_left _ _, max_le (by norm_num) (by linarith [u.2.1])⟩
  have hu2_cont : Continuous u2 := (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hu2m1_cont : Continuous u2m1 := (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _
  have hu1m2_cont : Continuous u1m2 := (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_subtype_val))).subtype_mk _
  let Φ : C(MapCone f, MapCone g) :=
    ⟨Quotient.lift
      (Sum.elim (fun b => coneInl g b)
        (fun p : I × A => if (p.1 : ℝ) ≤ 1 / 2 then coneInl g (H (u2 p.1, p.2)) else coneInr g (u2m1 p.1, p.2)))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
        · change b₁ = b₂ at h; subst h; rfl
        · rcases h with ⟨rfl, rfl⟩
          change coneInl g (f a₂) = if (0 : ℝ) ≤ 1 / 2 then coneInl g (H (u2 0, a₂)) else _
          rw [if_pos (by norm_num)]
          have h0 : u2 0 = 0 := by apply Subtype.ext; change min (1 : ℝ) (2 * 0) = 0; norm_num
          rw [h0, H.apply_zero]
        · rcases h with ⟨rfl, rfl⟩
          change (if (0 : ℝ) ≤ 1 / 2 then coneInl g (H (u2 0, a₁)) else _) = coneInl g (f a₁)
          rw [if_pos (by norm_num)]
          have h0 : u2 0 = 0 := by apply Subtype.ext; change min (1 : ℝ) (2 * 0) = 0; norm_num
          rw [h0, H.apply_zero]
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · change (if (1 : ℝ) ≤ 1 / 2 then _ else coneInr g (u2m1 1, a₁)) =
                   (if (1 : ℝ) ≤ 1 / 2 then _ else coneInr g (u2m1 1, a₂))
            rw [if_neg (by norm_num), if_neg (by norm_num)]
            have h1 : u2m1 1 = 1 := by apply Subtype.ext; change max (0 : ℝ) (2 * 1 - 1) = 1; norm_num
            rw [h1]; exact @Quotient.sound _ (coneSetoid g) (Sum.inr (1, a₁)) (Sum.inr (1, a₂)) (Or.inl ⟨rfl, rfl⟩)
          · change (if (0 : ℝ) ≤ 1 / 2 then coneInl g (H (u2 0, a₁)) else _) =
                   (if (0 : ℝ) ≤ 1 / 2 then coneInl g (H (u2 0, a₂)) else _)
            rw [if_pos (by norm_num), if_pos (by norm_num)]
            have h0 : u2 0 = 0 := by apply Subtype.ext; change min (1 : ℝ) (2 * 0) = 0; norm_num
            rw [h0, H.apply_zero, H.apply_zero, h3]
          · rfl),
      by
        apply continuous_quot_lift
        apply Continuous.sumElim (coneInl g).continuous
        refine Continuous.if_le
          ((coneInl g).continuous.comp (H.continuous.comp ((hu2_cont.comp continuous_fst).prodMk continuous_snd)))
          ((coneInr g).continuous.comp ((hu2m1_cont.comp continuous_fst).prodMk continuous_snd))
          (continuous_subtype_val.comp continuous_fst) continuous_const ?_
        intro ⟨u, a⟩ hu
        have hu1 : u2 u = 1 := by apply Subtype.ext; change min (1 : ℝ) (2 * (u : ℝ)) = 1; rw [hu]; norm_num
        have hu0 : u2m1 u = 0 := by apply Subtype.ext; change max (0 : ℝ) (2 * (u : ℝ) - 1) = 0; rw [hu]; norm_num
        rw [hu1, hu0, H.apply_one]; exact Quotient.sound ⟨rfl, rfl⟩⟩
  let Ψ : C(MapCone g, MapCone f) :=
    ⟨Quotient.lift
      (Sum.elim (fun b => coneInl f b)
        (fun p : I × A => if (p.1 : ℝ) ≤ 1 / 2 then coneInl f (H (u1m2 p.1, p.2)) else coneInr f (u2m1 p.1, p.2)))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
        · change b₁ = b₂ at h; subst h; rfl
        · rcases h with ⟨rfl, rfl⟩
          change coneInl f (g a₂) = if (0 : ℝ) ≤ 1 / 2 then coneInl f (H (u1m2 0, a₂)) else _
          rw [if_pos (by norm_num)]
          have h1 : u1m2 0 = 1 := by apply Subtype.ext; change max (0 : ℝ) (1 - 2 * 0) = 1; norm_num
          rw [h1, H.apply_one]
        · rcases h with ⟨rfl, rfl⟩
          change (if (0 : ℝ) ≤ 1 / 2 then coneInl f (H (u1m2 0, a₁)) else _) = coneInl f (g a₁)
          rw [if_pos (by norm_num)]
          have h1 : u1m2 0 = 1 := by apply Subtype.ext; change max (0 : ℝ) (1 - 2 * 0) = 1; norm_num
          rw [h1, H.apply_one]
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · change (if (1 : ℝ) ≤ 1 / 2 then _ else coneInr f (u2m1 1, a₁)) =
                   (if (1 : ℝ) ≤ 1 / 2 then _ else coneInr f (u2m1 1, a₂))
            rw [if_neg (by norm_num), if_neg (by norm_num)]
            have h1 : u2m1 1 = 1 := by apply Subtype.ext; change max (0 : ℝ) (2 * 1 - 1) = 1; norm_num
            rw [h1]; exact @Quotient.sound _ (coneSetoid f) (Sum.inr (1, a₁)) (Sum.inr (1, a₂)) (Or.inl ⟨rfl, rfl⟩)
          · change (if (0 : ℝ) ≤ 1 / 2 then coneInl f (H (u1m2 0, a₁)) else _) =
                   (if (0 : ℝ) ≤ 1 / 2 then coneInl f (H (u1m2 0, a₂)) else _)
            rw [if_pos (by norm_num), if_pos (by norm_num)]
            have h1 : u1m2 0 = 1 := by apply Subtype.ext; change max (0 : ℝ) (1 - 2 * 0) = 1; norm_num
            rw [h1, H.apply_one, H.apply_one, h3]
          · rfl),
      by
        apply continuous_quot_lift
        apply Continuous.sumElim (coneInl f).continuous
        refine Continuous.if_le
          ((coneInl f).continuous.comp (H.continuous.comp ((hu1m2_cont.comp continuous_fst).prodMk continuous_snd)))
          ((coneInr f).continuous.comp ((hu2m1_cont.comp continuous_fst).prodMk continuous_snd))
          (continuous_subtype_val.comp continuous_fst) continuous_const ?_
        intro ⟨u, a⟩ hu
        have hu0 : u1m2 u = 0 := by apply Subtype.ext; change max (0 : ℝ) (1 - 2 * (u : ℝ)) = 0; rw [hu]; norm_num
        have hu0' : u2m1 u = 0 := by apply Subtype.ext; change max (0 : ℝ) (2 * (u : ℝ) - 1) = 0; rw [hu]; norm_num
        rw [hu0, hu0', H.apply_zero]; exact Quotient.sound ⟨rfl, rfl⟩⟩
  -- Homotopy K : Ψ ∘ Φ ~ id_{MapCone f}
  let p1 : I × I → I := fun x =>
    ⟨max 0 (min 1 (2 * (x.2 : ℝ))), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let p2 : I × I → I := fun x =>
    ⟨max 0 (min 1 (3 * (1 - (x.1 : ℝ)) - 4 * (x.2 : ℝ))), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let p3 : I × I → I := fun x =>
    ⟨max 0 (min 1 (((x.2 : ℝ) - (3 / 4 : ℝ) * (1 - (x.1 : ℝ))) / (1 - (3 / 4 : ℝ) * (1 - (x.1 : ℝ))))),
      le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hp1_cont : Continuous p1 :=
    (continuous_const.max (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  have hp2_cont : Continuous p2 :=
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  have hp3_cont : Continuous p3 := by
    have ct : Continuous fun x : I × I => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun x : I × I => (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have hden : ∀ x : I × I, 1 - (3 / 4 : ℝ) * (1 - (x.1 : ℝ)) ≠ 0 := fun x => by linarith [x.1.2.1, x.1.2.2]
    exact (continuous_const.max (continuous_const.min
      ((cu.sub (continuous_const.mul (continuous_const.sub ct))).div
        (continuous_const.sub (continuous_const.mul (continuous_const.sub ct))) hden))).subtype_mk _
  let K_inr : I × (I × A) → MapCone f := fun ⟨t, u, a⟩ =>
    if (u : ℝ) ≤ (1 - (t : ℝ)) / 2 then coneInl f (H (p1 (t, u), a))
    else if (u : ℝ) ≤ (3 / 4 : ℝ) * (1 - (t : ℝ)) then coneInl f (H (p2 (t, u), a))
    else coneInr f (p3 (t, u), a)
  have hK_inr_cont : Continuous K_inr := by
    have ct : Continuous fun x : I × (I × A) => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have cu : Continuous fun x : I × (I × A) => (x.2.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have htu : Continuous fun x : I × (I × A) => (x.1, x.2.1) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have ca : Continuous fun x : I × (I × A) => x.2.2 := continuous_snd.comp continuous_snd
    have hb2 : Continuous fun x : I × (I × A) =>
        if (x.2.1 : ℝ) ≤ (3 / 4 : ℝ) * (1 - (x.1 : ℝ)) then coneInl f (H (p2 (x.1, x.2.1), x.2.2))
        else coneInr f (p3 (x.1, x.2.1), x.2.2) := by
      refine Continuous.if_le
        ((coneInl f).continuous.comp (H.continuous.comp ((hp2_cont.comp htu).prodMk ca)))
        ((coneInr f).continuous.comp ((hp3_cont.comp htu).prodMk ca))
        cu (continuous_const.mul (continuous_const.sub ct)) ?_
      intro ⟨t, u, a⟩ hu
      have hp2_0 : p2 (t, u) = 0 := by
        apply Subtype.ext; change max (0 : ℝ) (min 1 (3 * (1 - (t : ℝ)) - 4 * (u : ℝ))) = 0
        rw [hu]; have : 3 * (1 - (t : ℝ)) - 4 * ((3 / 4 : ℝ) * (1 - (t : ℝ))) = 0 := by ring
        rw [this]; norm_num
      have hp3_0 : p3 (t, u) = 0 := by
        apply Subtype.ext; change max (0 : ℝ) (min 1 (((u : ℝ) - (3 / 4 : ℝ) * (1 - (t : ℝ))) / _)) = 0
        rw [hu]; simp
      rw [hp2_0, hp3_0, H.apply_zero]; exact Quotient.sound ⟨rfl, rfl⟩
    refine Continuous.if_le
      ((coneInl f).continuous.comp (H.continuous.comp ((hp1_cont.comp htu).prodMk ca)))
      hb2 cu ((continuous_const.sub ct).div_const _) ?_
    intro ⟨t, u, a⟩ hu
    have hle : (u : ℝ) ≤ (3 / 4 : ℝ) * (1 - (t : ℝ)) := by linarith [t.2.2]
    rw [if_pos hle]
    have hp12 : p1 (t, u) = p2 (t, u) := by
      apply Subtype.ext
      change max (0 : ℝ) (min 1 (2 * (u : ℝ))) = max (0 : ℝ) (min 1 (3 * (1 - (t : ℝ)) - 4 * (u : ℝ)))
      rw [hu]; ring_nf
    rw [hp12]
  have hK_zero : ∀ (t : I) (a : A), K_inr (t, 0, a) = coneInl f (f a) := fun t a => by
    change (if (0 : ℝ) ≤ (1 - (t : ℝ)) / 2 then coneInl f (H (p1 (t, 0), a)) else _) = coneInl f (f a)
    rw [if_pos (by linarith [t.2.2])]
    have h0 : p1 (t, 0) = 0 := by apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
    rw [h0, H.apply_zero]
  have hK_one : ∀ (t : I) (a : A), K_inr (t, 1, a) = coneInr f (1, a) := fun t a => by
    change (if (1 : ℝ) ≤ (1 - (t : ℝ)) / 2 then _ else if (1 : ℝ) ≤ (3 / 4 : ℝ) * (1 - (t : ℝ)) then _ else coneInr f (p3 (t, 1), a)) = _
    rw [if_neg (by linarith [t.2.1]), if_neg (by linarith [t.2.1])]
    have h1 : p3 (t, 1) = 1 := by
      apply Subtype.ext
      change max (0 : ℝ) (min 1 ((1 - (3 / 4 : ℝ) * (1 - (t : ℝ))) / (1 - (3 / 4 : ℝ) * (1 - (t : ℝ))))) = 1
      rw [div_self (by linarith [t.2.1, t.2.2])]; norm_num
    rw [h1]
  let KFun : I × MapCone f → MapCone f := fun ⟨t, c⟩ =>
    Quotient.liftOn c (fun y => match y with | Sum.inl b => coneInl f b | Sum.inr p => K_inr (t, p))
      (fun y₁ y₂ h => by
        rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
        · rw [h]
        · rcases h with ⟨rfl, rfl⟩; exact (hK_zero t a₂).symm
        · rcases h with ⟨rfl, rfl⟩; exact hK_zero t a₁
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl⟩
          · dsimp only; rw [hK_one, hK_one]; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
          · dsimp only; rw [hK_zero, hK_zero, h3]
          · rfl)
  have hK_hom : ContinuousMap.Homotopic (Ψ.comp Φ) (ContinuousMap.id (MapCone f)) := by
    refine ⟨{
      toContinuousMap := ⟨KFun, by
        apply continuous_of_prod_quotient (coneSetoid f) KFun
        let e : I × (B ⊕ (I × A)) ≃ₜ (I × B) ⊕ (I × (I × A)) := Homeomorph.prodSumDistrib
        have hsum : (fun p : I × (B ⊕ (I × A)) => KFun (p.1, Quotient.mk (coneSetoid f) p.2)) =
            Sum.elim (fun q : I × B => coneInl f q.2) K_inr ∘ e := by
          ext ⟨t, y⟩; cases y <;> rfl
        rw [hsum]
        exact (((coneInl f).continuous.comp continuous_snd).sumElim hK_inr_cont).comp e.continuous⟩
      map_zero_left := fun c => by
        obtain ⟨y, rfl⟩ := Quotient.exists_rep c
        rcases y with b | ⟨u, a⟩
        · rfl
        · change K_inr (0, u, a) = Ψ (Φ (coneInr f (u, a)))
          change (if (u : ℝ) ≤ (1 - (0 : ℝ)) / 2 then coneInl f (H (p1 (0, u), a))
            else if (u : ℝ) ≤ (3 / 4 : ℝ) * (1 - (0 : ℝ)) then coneInl f (H (p2 (0, u), a))
            else coneInr f (p3 (0, u), a)) =
            Ψ (if (u : ℝ) ≤ 1 / 2 then coneInl g (H (u2 u, a)) else coneInr g (u2m1 u, a))
          by_cases hu1 : (u : ℝ) ≤ 1 / 2
          · rw [if_pos (by linarith), if_pos hu1]
            change coneInl f (H (p1 (0, u), a)) = coneInl f (H (u2 u, a))
            have hp : p1 (0, u) = u2 u := by
              apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * (u : ℝ))) = min 1 (2 * (u : ℝ))
              exact max_eq_right (le_min (by norm_num) (by linarith [u.2.1]))
            rw [hp]
          · rw [if_neg (by linarith), if_neg hu1]
            change (if (u : ℝ) ≤ (3 / 4 : ℝ) * (1 - 0) then _ else _) =
              if (u2m1 u : ℝ) ≤ 1 / 2 then coneInl f (H (u1m2 (u2m1 u), a)) else coneInr f (u2m1 (u2m1 u), a)
            have hu2m1_val : (u2m1 u : ℝ) = 2 * (u : ℝ) - 1 := max_eq_right (by linarith)
            by_cases hu2 : (u : ℝ) ≤ 3 / 4
            · rw [if_pos (by linarith), if_pos (by linarith)]
              have hp : p2 (0, u) = u1m2 (u2m1 u) := by
                apply Subtype.ext
                change max (0 : ℝ) (min 1 (3 * (1 - 0) - 4 * (u : ℝ))) = max (0 : ℝ) (1 - 2 * (u2m1 u : ℝ))
                rw [hu2m1_val, min_eq_right (by linarith)]; ring_nf
              rw [hp]
            · rw [if_neg (by linarith), if_neg (by linarith)]
              have hp : p3 (0, u) = u2m1 (u2m1 u) := by
                apply Subtype.ext
                change max (0 : ℝ) (min 1 (((u : ℝ) - (3 / 4 : ℝ) * (1 - 0)) / (1 - (3 / 4 : ℝ) * (1 - 0)))) =
                  max (0 : ℝ) (2 * (u2m1 u : ℝ) - 1)
                have hfrac : ((u : ℝ) - (3 / 4 : ℝ) * (1 - 0)) / (1 - (3 / 4 : ℝ) * (1 - 0)) = 4 * (u : ℝ) - 3 := by ring
                rw [hfrac, hu2m1_val, min_eq_right (by linarith [u.2.2])]; ring_nf
              rw [hp]
      map_one_left := fun c => by
        obtain ⟨y, rfl⟩ := Quotient.exists_rep c
        rcases y with b | ⟨u, a⟩
        · rfl
        · change K_inr (1, u, a) = coneInr f (u, a)
          change (if (u : ℝ) ≤ (1 - (1 : ℝ)) / 2 then coneInl f (H (p1 (1, u), a))
            else if (u : ℝ) ≤ (3 / 4 : ℝ) * (1 - (1 : ℝ)) then coneInl f (H (p2 (1, u), a))
            else coneInr f (p3 (1, u), a)) = coneInr f (u, a)
          by_cases hu0 : (u : ℝ) = 0
          · have hu : u = 0 := Subtype.ext hu0; subst hu
            rw [if_pos (by norm_num)]
            have h0 : p1 (1, 0) = 0 := by apply Subtype.ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
            rw [h0, H.apply_zero]; exact Quotient.sound ⟨rfl, rfl⟩
          · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
            rw [if_neg (by linarith), if_neg (by linarith)]
            have hp : p3 (1, u) = u := by
              apply Subtype.ext
              change max (0 : ℝ) (min 1 (((u : ℝ) - (3 / 4 : ℝ) * (1 - 1)) / (1 - (3 / 4 : ℝ) * (1 - 1)))) = (u : ℝ)
              have hval : ((u : ℝ) - (3 / 4 : ℝ) * (1 - 1)) / (1 - (3 / 4 : ℝ) * (1 - 1)) = (u : ℝ) := by ring
              rw [hval, min_eq_right u.2.2, max_eq_right u.2.1]
            rw [hp] }⟩
  intro y
  have hy : y = pullback Φ (pullback Ψ y) := by
    rw [← pullback_comp]
    have hid := congrFun (congrArg DFunLike.coe (pullback_eq_of_homotopic (n := 3) hK_hom)) y
    rw [pullback_id] at hid
    exact hid.symm
  rw [hy, ← pullback_Sq2, hg (pullback Ψ y), map_zero]

lemma cone_const_sq2_eq_zero (b₀ : Sphere 3) (y : Cohom 3 (MapCone (ContinuousMap.const (Sphere 4) b₀))) :
    Sq2 y = 0 := by
  let f := ContinuousMap.const (Sphere 4) b₀
  haveI := compact_coneBot f
  haveI := compact_coneTop f
  haveI := compact_coneMid f
  let ret : C(MapCone f, Sphere 3) :=
    ⟨Quotient.lift (Sum.elim id (fun _ => b₀)) (fun y₁ y₂ h => by
      rcases y₁ with b₁ | ⟨u₁, a₁⟩ <;> rcases y₂ with b₂ | ⟨u₂, a₂⟩
      · exact h
      · exact h.2.symm
      · exact h.2
      · rfl),
      continuous_quot_lift _ (continuous_id.sumElim continuous_const)⟩
  have hret_inl : ret.comp (coneInl f) = ContinuousMap.id (Sphere 3) := by ext b; rfl
  let y' : Cohom 3 (MapCone f) := y + pullback ret (pullback (coneInl f) y)
  have hy'K₁ : pullback (inclSub (coneBot f)) y' = 0 := by
    have hbij := cohom_iso_of_homotopyEquiv (n := 3) (coneBotIncl f) (coneBotRetract f)
      (coneBot_homotopic f) (by rw [coneBotRetract_comp_incl])
    apply hbij.1
    rw [map_zero, ← pullback_comp]
    have hcomp : (inclSub (coneBot f)).comp (coneBotIncl f) = coneInl f := by ext b; rfl
    rw [hcomp]
    dsimp only [y']
    rw [map_add, ← pullback_comp, hret_inl, pullback_id, cohom_add_self]
  have hy'K₂ : pullback (inclSub (coneTop f)) y' = 0 :=
    cohom_eq_zero_of_contractible _ (coneTop_contractible f (northPole 3)) _
  obtain ⟨β, hβ⟩ := mv_exact_at_X (isClosed_coneBot f) (isClosed_coneTop f) (interior_cone_union f)
    y' hy'K₁ hy'K₂
  have hβ0 : β = 0 := by
    haveI : CompactSpace ↥(coneBot f ∩ coneTop f) := compact_coneMid f
    let iM : C(Sphere 4, ↥(coneBot f ∩ coneTop f)) := coneMidIncl f
    let rM : C(↥(coneBot f ∩ coneTop f), Sphere 4) := coneMidRetract f (northPole 3)
    have hbij := cohom_iso_of_homotopyEquiv (n := 2) iM rM
      (coneMid_homotopic f (northPole 3)) (by rw [show rM.comp iM = ContinuousMap.id (Sphere 4) from coneMidRetract_comp_incl f (northPole 3)])
    apply hbij.1; rw [map_zero]
    exact (sphere_cohom_all 4).1 2 (by omega) (by omega) _
  rw [hβ0, map_zero] at hβ
  have hy_eq : y = pullback ret (pullback (coneInl f) y) := by
    rw [cohom_eq_iff_add_eq_zero]; exact hβ.symm
  rw [hy_eq, ← pullback_Sq2,
      (sphere_cohom_all 3).1 5 (by omega) (by omega) (Sq2 (pullback (coneInl f) y)), map_zero]

lemma hopf43_not_nullhomotopic (b₀ : Sphere 3) :
    ¬ ContinuousMap.Homotopic hopf43 (ContinuousMap.const (Sphere 4) b₀) := by
  intro hH
  obtain ⟨y, hy⟩ := cone_hopf43_sq2_ne_zero
  exact hy (cone_sq2_eq_zero_of_homotopic hH (cone_const_sq2_eq_zero b₀) y)

/- Explicit cube-to-sphere quotient `r₄ : C(I^(Fin 4), Sphere 4)` collapsing `Cube.boundary (Fin 4)` to `southPole 3` -/

noncomputable def cubeToSphere4_exists :
    ∃ r : C(I^(Fin 4), Sphere 4), Function.Surjective r ∧
      (∀ u, r u = southPole 3 ↔ u ∈ Cube.boundary (Fin 4)) ∧
      (∀ u v, r u = r v → u = v ∨ (u ∈ Cube.boundary (Fin 4) ∧ v ∈ Cube.boundary (Fin 4))) := by
  let vec : (Fin 4 → I) → EuclideanSpace ℝ (Fin 4) := fun u =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => 2 * (u i : ℝ) - 1)
  have hvec_cont : Continuous vec :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)
  let m : (Fin 4 → I) → ℝ := fun u =>
    max (max |vec u 0| |vec u 1|) (max |vec u 2| |vec u 3|)
  have hm_cont : Continuous m :=
    ((((PiLp.continuous_apply 2 _ 0).comp hvec_cont).abs.max
      (((PiLp.continuous_apply 2 _ 1).comp hvec_cont).abs)).max
     (((PiLp.continuous_apply 2 _ 2).comp hvec_cont).abs.max
      (((PiLp.continuous_apply 2 _ 3).comp hvec_cont).abs)))
  have hm_ge : ∀ u (i : Fin 4), |vec u i| ≤ m u := fun u i => by
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hvec_apply : ∀ (u : Fin 4 → I) (i : Fin 4), vec u i = 2 * (u i : ℝ) - 1 := fun _ _ => rfl
  have hm_nonneg : ∀ u, 0 ≤ m u := fun u => le_trans (abs_nonneg _) (hm_ge u 0)
  have hm_le1 : ∀ u, m u ≤ 1 := fun u => by
    have h1 : ∀ i : Fin 4, |vec u i| ≤ 1 := fun i => by
      rw [hvec_apply, abs_le]; constructor <;> linarith [(u i).2.1, (u i).2.2]
    exact max_le (max_le (h1 0) (h1 1)) (max_le (h1 2) (h1 3))
  have hm_le_norm : ∀ u, m u ≤ ‖vec u‖ := fun u => by
    have hle : ∀ i : Fin 4, |vec u i| ≤ ‖vec u‖ := fun i => by
      have hsq : |vec u i| ^ 2 ≤ ‖vec u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have := Finset.single_le_sum (f := fun j : Fin 4 => ‖vec u j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        simpa [Real.norm_eq_abs] using this
      nlinarith [abs_nonneg (vec u i), norm_nonneg (vec u)]
    exact max_le (max_le (hle 0) (hle 1)) (max_le (hle 2) (hle 3))
  have hm_eq1_iff : ∀ u, m u = 1 ↔ u ∈ Cube.boundary (Fin 4) := fun u => by
    constructor
    · intro h1
      have hex : ∃ i : Fin 4, |vec u i| = 1 := by
        have h : max |vec u 0| |vec u 1| = 1 ∨ max |vec u 2| |vec u 3| = 1 := by
          rcases max_choice (max |vec u 0| |vec u 1|) (max |vec u 2| |vec u 3|) with he | he <;>
            [left; right] <;> linarith
        rcases h with h01 | h23
        · rcases max_choice |vec u 0| |vec u 1| with h0 | h1'
          · exact ⟨0, by linarith⟩
          · exact ⟨1, by linarith⟩
        · rcases max_choice |vec u 2| |vec u 3| with h2 | h3
          · exact ⟨2, by linarith⟩
          · exact ⟨3, by linarith⟩
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      rw [hvec_apply] at hi
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi with hpos | hneg
      · right; exact Subtype.ext (by change (u i : ℝ) = 1; linarith)
      · left; exact Subtype.ext (by change (u i : ℝ) = 0; linarith)
    · rintro ⟨i, hi | hi⟩
      · apply le_antisymm (hm_le1 u)
        have h : |vec u i| = 1 := by rw [hvec_apply, hi]; norm_num
        linarith [hm_ge u i]
      · apply le_antisymm (hm_le1 u)
        have h : |vec u i| = 1 := by rw [hvec_apply, hi]; norm_num
        linarith [hm_ge u i]
  let w : (Fin 4 → I) → EuclideanSpace ℝ (Fin 4) := fun u =>
    if m u = 0 then 0 else (m u / ‖vec u‖) • vec u
  have hw_norm : ∀ u, ‖w u‖ = m u := fun u => by
    by_cases h0 : m u = 0
    · simp [w, h0]
    · have hm_pos : 0 < m u := lt_of_le_of_ne (hm_nonneg u) (Ne.symm h0)
      have hn_pos : 0 < ‖vec u‖ := lt_of_lt_of_le hm_pos (hm_le_norm u)
      simp only [w, if_neg h0, norm_smul, Real.norm_of_nonneg (div_nonneg hm_pos.le hn_pos.le),
        div_mul_cancel₀ _ hn_pos.ne']
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases h0 : m u = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hm_at : ContinuousAt m u := hm_cont.continuousAt
      rw [Metric.continuousAt_iff] at hm_at
      obtain ⟨δ, hδ, hball⟩ := hm_at ε hε
      refine ⟨δ, hδ, fun u' hu' => ?_⟩
      have hdist : dist (w u') (w u) = m u' := by
        simp only [w, h0, if_true, dist_zero_right]
        exact hw_norm u'
      have hm' : |m u'| < ε := by simpa [h0, Real.dist_eq] using hball hu'
      rw [hdist, ← abs_of_nonneg (hm_nonneg u')]; exact hm'
    · have hm_pos : 0 < m u := lt_of_le_of_ne (hm_nonneg u) (Ne.symm h0)
      have hopen : IsOpen {u' | 0 < m u'} := isOpen_Ioi.preimage hm_cont
      have heq : w =ᶠ[𝓝 u] fun u' => (m u' / ‖vec u'‖) • vec u' := by
        filter_upwards [hopen.mem_nhds hm_pos] with u' hu'
        simp only [w, if_neg (ne_of_gt hu')]
      refine ContinuousAt.congr ?_ heq.symm
      have hn_ne : ‖vec u‖ ≠ 0 := (lt_of_lt_of_le hm_pos (hm_le_norm u)).ne'
      exact ((hm_cont.continuousAt.div hvec_cont.norm.continuousAt hn_ne).smul hvec_cont.continuousAt)
  let rFun : (Fin 4 → I) → Sphere 4 := fun u =>
    let s := 2 * Real.sqrt (1 - m u ^ 2)
    let v5 : EuclideanSpace ℝ (Fin 5) :=
      (WithLp.equiv 2 (Fin 5 → ℝ)).symm (Fin.snoc (α := fun _ => ℝ) (fun i => s * w u i) (1 - 2 * m u ^ 2))
    ⟨v5, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v5‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hwsq : ∑ i : Fin 4, (w u i) ^ 2 = m u ^ 2 := by
          have h1 : ∑ i : Fin 4, ‖w u i‖ ^ 2 = m u ^ 2 := by
            rw [← EuclideanSpace.norm_sq_eq, hw_norm u]
          simpa [Real.norm_eq_abs, sq_abs] using h1
        have hm1 : 0 ≤ 1 - m u ^ 2 := by nlinarith [hm_nonneg u, hm_le1 u]
        have hs2 : s ^ 2 = 4 * (1 - m u ^ 2) := by simp only [s, mul_pow, Real.sq_sqrt hm1]; ring
        have hsum1 : ∑ i : Fin 4, ‖v5 i.castSucc‖ ^ 2 = s ^ 2 * m u ^ 2 := by
          simp only [v5, WithLp.equiv_symm_apply, Fin.snoc_castSucc, Real.norm_eq_abs, sq_abs,
            mul_pow, ← Finset.mul_sum, hwsq]
        have hlast : ‖v5 (Fin.last 4)‖ ^ 2 = (1 - 2 * m u ^ 2) ^ 2 := by
          simp only [v5, WithLp.equiv_symm_apply, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
        rw [hsum1, hlast, hs2]; ring
      nlinarith [norm_nonneg v5]⟩
  have hr_cont : Continuous rFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have cs : Continuous fun u : (Fin 4 → I) => 2 * Real.sqrt (1 - m u ^ 2) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (hm_cont.pow 2)))
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun u : (Fin 4 → I) => Fin.snoc (α := fun _ => ℝ)
          (fun k => 2 * Real.sqrt (1 - m u ^ 2) * w u k) (1 - 2 * m u ^ 2) (Fin.last 4)) =
          fun u => 1 - 2 * m u ^ 2 := by funext u; exact Fin.snoc_last _ _
      rw [this]; exact continuous_const.sub (continuous_const.mul (hm_cont.pow 2))
    · have : (fun u : (Fin 4 → I) => Fin.snoc (α := fun _ => ℝ)
          (fun k => 2 * Real.sqrt (1 - m u ^ 2) * w u k) (1 - 2 * m u ^ 2) j.castSucc) =
          fun u => 2 * Real.sqrt (1 - m u ^ 2) * w u j := by funext u; exact Fin.snoc_castSucc _ _ j
      rw [this]; exact cs.mul ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp hw_cont)
  have hrFun_last : ∀ u, (rFun u).1 (Fin.last 4) = 1 - 2 * m u ^ 2 := fun u => by
    simp only [rFun, WithLp.equiv_symm_apply, Fin.snoc_last]
  have hrFun_cast : ∀ u (j : Fin 4), (rFun u).1 j.castSucc = 2 * Real.sqrt (1 - m u ^ 2) * w u j := fun u j => by
    simp only [rFun, WithLp.equiv_symm_apply, Fin.snoc_castSucc]
  refine ⟨⟨rFun, hr_cont⟩, ?_, ?_, ?_⟩
  · -- Surjective
    intro q
    let z := q.1 (Fin.last 4)
    have hz2 : z ^ 2 ≤ 1 := by
      have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
      have hnn : 0 ≤ ∑ i : Fin 4, ‖q.1 i.castSucc‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [Real.norm_eq_abs, sq_abs] at hsq hnn; linarith
    by_cases hm1 : z = -1
    · refine ⟨fun _ => 0, ?_⟩
      apply Subtype.ext; ext i
      have hm_zero : m (fun _ => 0) = 1 := by
        rw [hm_eq1_iff]; exact ⟨0, Or.inl rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (rFun (fun _ => 0)).1 (Fin.last 4) = z; rw [hrFun_last, hm_zero, hm1]; norm_num
      · have hsum : ∑ k : Fin 4, (q.1 k.castSucc) ^ 2 = 0 := by
          have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          have : z ^ 2 = 1 := by rw [hm1]; norm_num
          linarith
        have hj0 : q.1 j.castSucc = 0 := sq_eq_zero_iff.mp (le_antisymm (by
          have := Finset.single_le_sum (f := fun k : Fin 4 => (q.1 k.castSucc) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          linarith) (sq_nonneg _))
        change (rFun (fun _ => 0)).1 j.castSucc = q.1 j.castSucc
        rw [hrFun_cast, hm_zero, hj0]; simp
    · by_cases hp1 : z = 1
      · let half4 : Fin 4 → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
        refine ⟨half4, ?_⟩
        have hv0 : vec half4 = 0 := by
          ext i; rw [hvec_apply]; change 2 * (1 / 2 : ℝ) - 1 = 0; norm_num
        have hm0 : m half4 = 0 := by
          simp [m, hv0]
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change (rFun half4).1 (Fin.last 4) = z; rw [hrFun_last, hm0, hp1]; norm_num
        · have hsum : ∑ k : Fin 4, (q.1 k.castSucc) ^ 2 = 0 := by
            have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
            simp only [Real.norm_eq_abs, sq_abs] at hsq
            have : z ^ 2 = 1 := by rw [hp1]; norm_num
            linarith
          have hj0 : q.1 j.castSucc = 0 := sq_eq_zero_iff.mp (le_antisymm (by
            have := Finset.single_le_sum (f := fun k : Fin 4 => (q.1 k.castSucc) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            linarith) (sq_nonneg _))
          change (rFun half4).1 j.castSucc = q.1 j.castSucc
          rw [hrFun_cast, hj0]; simp [w, hm0]
      · have hz_lo : -1 < z := lt_of_le_of_ne (by nlinarith) (Ne.symm hm1)
        have hz_hi : z < 1 := lt_of_le_of_ne (by nlinarith) hp1
        let r : ℝ := Real.sqrt ((1 - z) / 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = (1 - z) / 2 := Real.sq_sqrt (by linarith)
        have hr_lt1 : r < 1 := by nlinarith
        have hs_pos : 0 < 2 * Real.sqrt (1 - r ^ 2) := by
          have : 0 < 1 - r ^ 2 := by nlinarith
          positivity
        let w₀ : EuclideanSpace ℝ (Fin 4) := (2 * Real.sqrt (1 - r ^ 2))⁻¹ • dropLastVec q.1
        have hw₀_norm : ‖w₀‖ = r := by
          have hdrop_sq : ‖dropLastVec q.1‖ ^ 2 = 1 - z ^ 2 := by
            have hsq : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
            rw [EuclideanSpace.norm_sq_eq]
            simp only [dropLastVec, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs] at hsq ⊢
            linarith
          have hsq : ‖w₀‖ ^ 2 = r ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow,
                hdrop_sq, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2)]
            have h4 : 4 * (1 - r ^ 2) * r ^ 2 = 1 - z ^ 2 := by rw [hr_sq]; ring
            have hne : (4 * (1 - r ^ 2)) ≠ 0 := by nlinarith
            rw [show (2 : ℝ) ^ 2 * (1 - r ^ 2) = 4 * (1 - r ^ 2) by ring, inv_mul_eq_div,
                div_eq_iff hne]; linarith
          nlinarith [norm_nonneg w₀, hr_pos]
        let M : ℝ := max (max |w₀ 0| |w₀ 1|) (max |w₀ 2| |w₀ 3|)
        have hM_ge : ∀ i : Fin 4, |w₀ i| ≤ M := fun i => by
          fin_cases i
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hM_pos : 0 < M := by
          by_contra hle
          push_neg at hle
          have hw0 : w₀ = 0 := by
            ext i; exact abs_eq_zero.mp (le_antisymm (le_trans (hM_ge i) hle) (abs_nonneg _))
          rw [hw0, norm_zero] at hw₀_norm; linarith
        let u : I^(Fin 4) := fun i =>
          ⟨((r / M) * w₀ i + 1) / 2, by
            have hbi : |(r / M) * w₀ i| ≤ r := by
              rw [abs_mul, abs_of_pos (div_pos hr_pos hM_pos), div_mul_eq_mul_div,
                  div_le_iff₀ hM_pos]
              exact mul_le_mul_of_nonneg_left (hM_ge i) hr_pos.le
            rcases abs_le.mp hbi with ⟨hlo, hhi⟩
            constructor <;> linarith⟩
        have hvec_u : vec u = (r / M) • w₀ := by
          ext i; rw [hvec_apply, PiLp.smul_apply, smul_eq_mul]; change 2 * (((r / M) * w₀ i + 1) / 2) - 1 = _; ring
        have hm_u : m u = r := by
          have h1 : ∀ i : Fin 4, |vec u i| = (r / M) * |w₀ i| := fun i => by
            rw [hvec_u, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hr_pos hM_pos)]
          simp only [m, h1, ← mul_max_of_nonneg _ _ (div_pos hr_pos hM_pos).le]
          change (r / M) * M = r
          exact div_mul_cancel₀ r hM_pos.ne'
        have hw_u : w u = w₀ := by
          simp only [w, if_neg (hm_u ▸ hr_pos.ne'), hm_u, hvec_u, norm_smul,
            Real.norm_of_nonneg (div_pos hr_pos hM_pos).le, hw₀_norm, smul_smul]
          have hc : r / (r / M * r) * (r / M) = 1 := by field_simp [hr_pos.ne', hM_pos.ne']
          rw [hc, one_smul]
        refine ⟨u, ?_⟩
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change (rFun u).1 (Fin.last 4) = z; rw [hrFun_last, hm_u, hr_sq]; ring
        · change (rFun u).1 j.castSucc = q.1 j.castSucc
          rw [hrFun_cast, hm_u, hw_u]
          simp only [w₀, PiLp.smul_apply, smul_eq_mul, dropLastVec, WithLp.equiv_symm_apply]
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  · -- r u = southPole 3 ↔ u ∈ Cube.boundary (Fin 4)
    intro u
    rw [← hm_eq1_iff u]
    constructor
    · intro h
      have hlast : (rFun u).1 (Fin.last 4) = (southPole 3).1 (Fin.last 4) :=
        congrArg (fun q : Sphere 4 => q.1 (Fin.last 4)) h
      rw [hrFun_last] at hlast
      have hsp : (southPole 3).1 (Fin.last 4) = -1 := by simp [southPole]
      rw [hsp] at hlast
      nlinarith [hm_nonneg u]
    · intro hm1
      apply Subtype.ext; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (rFun u).1 (Fin.last 4) = (southPole 3).1 (Fin.last 4)
        rw [hrFun_last]; simp [southPole, hm1]; norm_num
      · change (rFun u).1 j.castSucc = (southPole 3).1 j.castSucc
        rw [hrFun_cast, hm1]
        have hsp : (southPole 3).1 j.castSucc = 0 := by
          simp [southPole]; intro h; have := congrArg Fin.val h; simp at this; omega
        rw [hsp]; simp
  · -- Injectivity off boundary
    intro u v huv
    have hlast : (rFun u).1 (Fin.last 4) = (rFun v).1 (Fin.last 4) :=
      congrArg (fun q : Sphere 4 => q.1 (Fin.last 4)) huv
    rw [hrFun_last, hrFun_last] at hlast
    have hm_eq : m u = m v := by nlinarith [hm_nonneg u, hm_nonneg v]
    by_cases hm1 : m u = 1
    · right; exact ⟨(hm_eq1_iff u).mp hm1, (hm_eq1_iff v).mp (hm_eq ▸ hm1)⟩
    · left
      have hm_lt1 : m u < 1 := lt_of_le_of_ne (hm_le1 u) hm1
      have hs_pos : 0 < 2 * Real.sqrt (1 - m u ^ 2) := by
        have : 0 < 1 - m u ^ 2 := by nlinarith [hm_nonneg u]
        positivity
      have hw_eq : w u = w v := by
        ext j
        have hj := congrArg (fun q : Sphere 4 => q.1 j.castSucc) huv
        change (rFun u).1 j.castSucc = (rFun v).1 j.castSucc at hj
        rw [hrFun_cast, hrFun_cast, ← hm_eq] at hj
        exact mul_left_cancel₀ hs_pos.ne' hj
      by_cases hm0 : m u = 0
      · have hv_u : vec u = 0 := by
          ext i; exact abs_eq_zero.mp (le_antisymm (hm0 ▸ hm_ge u i) (abs_nonneg _))
        have hv_v : vec v = 0 := by
          ext i; exact abs_eq_zero.mp (le_antisymm ((hm_eq.symm.trans hm0) ▸ hm_ge v i) (abs_nonneg _))
        ext i
        have hu' : 2 * (u i : ℝ) - 1 = 0 := congrFun (congrArg WithLp.ofLp hv_u) i
        have hv' : 2 * (v i : ℝ) - 1 = 0 := congrFun (congrArg WithLp.ofLp hv_v) i
        linarith
      · have hm_pos : 0 < m u := lt_of_le_of_ne (hm_nonneg u) (Ne.symm hm0)
        have hm_v_pos : 0 < m v := hm_eq ▸ hm_pos
        have hnu_pos : 0 < ‖vec u‖ := lt_of_lt_of_le hm_pos (hm_le_norm u)
        have hnv_pos : 0 < ‖vec v‖ := lt_of_lt_of_le hm_v_pos (hm_le_norm v)
        have hscale : (m u / ‖vec u‖) • vec u = (m v / ‖vec v‖) • vec v := by
          simpa [w, if_neg hm0, if_neg (hm_eq ▸ hm0)] using hw_eq
        have hvec_prop : vec u = (‖vec u‖ / ‖vec v‖) • vec v := by
          have := congrArg ((‖vec u‖ / m u) • ·) hscale
          simp only [smul_smul, hm_eq] at this
          have h1 : ‖vec u‖ / m v * (m v / ‖vec u‖) = 1 := by field_simp [hm_v_pos.ne', hnu_pos.ne']
          have h2 : ‖vec u‖ / m v * (m v / ‖vec v‖) = ‖vec u‖ / ‖vec v‖ := by field_simp [hm_v_pos.ne', hnv_pos.ne']
          rw [h1, h2, one_smul] at this
          exact this
        have hm_scale : m u = (‖vec u‖ / ‖vec v‖) * m v := by
          have h1 : ∀ i : Fin 4, |vec u i| = (‖vec u‖ / ‖vec v‖) * |vec v i| := fun i => by
            nth_rw 1 [hvec_prop]
            rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hnu_pos hnv_pos)]
          simp only [m, h1, ← mul_max_of_nonneg _ _ (div_pos hnu_pos hnv_pos).le]
        have hratio : ‖vec u‖ / ‖vec v‖ = 1 := by
          rw [hm_eq] at hm_scale
          nlinarith [hm_v_pos]
        rw [hratio, one_smul] at hvec_prop
        ext i
        have hi : 2 * (u i : ℝ) - 1 = 2 * (v i : ℝ) - 1 := congrFun (congrArg WithLp.ofLp hvec_prop) i
        linarith

private lemma null_from_cube_4 {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {x : X} (r : C(I^(Fin 4), X))
    (hr : Function.Surjective r) (hx : ∀ u, r u = x ↔ u ∈ Cube.boundary (Fin 4))
    (hfib : ∀ u v, r u = r v → u = v ∨ (u ∈ Cube.boundary (Fin 4) ∧ v ∈ Cube.boundary (Fin 4)))
    (g : C(X, Y)) (hs : Subsingleton (HomotopyGroup.Pi 4 Y (g x))) :
    g.Homotopic (ContinuousMap.const X (g x)) := by
  let p : GenLoop (Fin 4) Y (g x) := ⟨g.comp r, fun u hu => congrArg g ((hx u).2 hu)⟩
  have he : (Quotient.mk _ p : HomotopyGroup.Pi 4 Y (g x)) = Quotient.mk _ GenLoop.const :=
    hs.elim _ _
  obtain ⟨H⟩ : GenLoop.Homotopic p GenLoop.const := Quotient.exact he
  let R : C(I × I^(Fin 4), I × X) := (ContinuousMap.id I).prodMap r
  have hRsurj : Function.Surjective R := fun ⟨t, y⟩ => by
    obtain ⟨u, hu⟩ := hr y
    exact ⟨(t, u), by change (t, r u) = (t, y); rw [hu]⟩
  have hR : Topology.IsQuotientMap R :=
    Topology.IsQuotientMap.of_surjective_continuous hRsurj R.continuous
  let A : C(I × I^(Fin 4), Y) := ⟨H, H.continuous⟩
  have hA : Function.FactorsThrough A R := by
    intro a b hab
    rcases a with ⟨s, u⟩; rcases b with ⟨t, v⟩
    change (s, r u) = (t, r v) at hab
    have ht : s = t := congrArg Prod.fst hab
    subst t
    rcases hfib u v (congrArg Prod.snd hab) with huv | ⟨hu, hv⟩
    · subst v; rfl
    · exact (H.eq_snd s hu).trans (H.eq_snd s hv).symm
  let B := hR.lift A hA
  have hB (t : I) (u : I^(Fin 4)) : B (t, r u) = H (t, u) :=
    DFunLike.congr_fun (hR.lift_comp A hA) (t, u)
  refine ⟨{
    toContinuousMap := B
    map_zero_left := fun y => by
      obtain ⟨u, rfl⟩ := hr y
      exact (hB 0 u).trans (H.apply_zero u)
    map_one_left := fun y => by
      obtain ⟨u, rfl⟩ := hr y
      exact (hB 1 u).trans (H.apply_one u) }⟩

lemma pi4_sphere3_not_subsingleton (x : Sphere 3) :
    ¬ Subsingleton (HomotopyGroup.Pi 4 (Sphere 3) x) := by
  intro hs
  obtain ⟨r₄, hr_surj, hr_bdy, hr_fib⟩ := cubeToSphere4_exists
  let e := Quaternion.linearIsometryEquivTuple
  let qx : ℍ := e.symm x.val
  let q0 : ℍ := e.symm (hopf43 (southPole 3)).val
  have hqx : ‖qx‖ = 1 := (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property)
  have hq0 : ‖q0‖ = 1 := (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp (hopf43 (southPole 3)).property)
  have hq0_ne : q0 ≠ 0 := fun h => by simp [h] at hq0
  let c : ℍ := qx * q0⁻¹
  have hc : ‖c‖ = 1 := by rw [norm_mul, norm_inv, hqx, hq0, inv_one, mul_one]
  have hc_ne : c ≠ 0 := fun h => by simp [h] at hc
  let rot : C(Sphere 3, Sphere 3) :=
    ⟨fun z => ⟨e (c * e.symm z.val), mem_sphere_zero_iff_norm.mpr (by
      rw [e.norm_map, norm_mul, hc, one_mul, e.symm.norm_map, mem_sphere_zero_iff_norm.mp z.property])⟩,
      (e.continuous.comp (continuous_const.mul (e.symm.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  let rotInv : C(Sphere 3, Sphere 3) :=
    ⟨fun z => ⟨e (c⁻¹ * e.symm z.val), mem_sphere_zero_iff_norm.mpr (by
      rw [e.norm_map, norm_mul, norm_inv, hc, inv_one, one_mul, e.symm.norm_map, mem_sphere_zero_iff_norm.mp z.property])⟩,
      (e.continuous.comp (continuous_const.mul (e.symm.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  have hrot_inv : rotInv.comp rot = ContinuousMap.id (Sphere 3) := by
    ext z i
    change (e (c⁻¹ * e.symm (e (c * e.symm z.val)))) i = z.val i
    rw [e.symm_apply_apply, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, e.apply_symm_apply]
  let g : C(Sphere 4, Sphere 3) := rot.comp hopf43
  have hg_base : g (southPole 3) = x := by
    apply Subtype.ext
    change e (qx * q0⁻¹ * q0) = x.val
    rw [mul_assoc, inv_mul_cancel₀ hq0_ne, mul_one, e.apply_symm_apply]
  have hs' : Subsingleton (HomotopyGroup.Pi 4 (Sphere 3) (g (southPole 3))) := by
    rw [hg_base]; exact hs
  have hg_null : g.Homotopic (ContinuousMap.const (Sphere 4) (g (southPole 3))) :=
    null_from_cube_4 r₄ hr_surj hr_bdy hr_fib g hs'
  have hhopf_null : hopf43.Homotopic (ContinuousMap.const (Sphere 4) (rotInv (g (southPole 3)))) := by
    obtain ⟨H⟩ := hg_null
    refine ⟨{
      toContinuousMap := rotInv.comp H.toContinuousMap
      map_zero_left := fun z => by
        change rotInv (H (0, z)) = hopf43 z
        rw [H.apply_zero]
        exact congrFun (congrArg DFunLike.coe hrot_inv) (hopf43 z)
      map_one_left := fun z => by
        change rotInv (H (1, z)) = rotInv (g (southPole 3))
        rw [H.apply_one]; rfl }⟩
  exact hopf43_not_nullhomotopic (rotInv (g (southPole 3))) hhopf_null

end SuspensionAndFinal

end MO257665H3

theorem OMA.Assembled_mo_257665.sol_H3 : OMA.R_mo_257665_R2.H3 :=
  MO257665H3.pi4_sphere3_not_subsingleton

end PartH3

theorem OMA.solution : type_of% @OMA.S_mo_257665.main :=
  OMA.R_mo_257665_R2.main OMA.Assembled_mo_257665.sol_H1 OMA.Assembled_mo_257665.sol_H2 OMA.Assembled_mo_257665.sol_H3
