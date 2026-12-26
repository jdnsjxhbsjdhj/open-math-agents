import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Contract paired edges by interpolating the angular coordinate on each circle. -/

open Set Topology

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.PolygonData

noncomputable section

abbrev Disk := Metric.closedBall (0 : ℂ) 1
private abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def point (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

def PairRel {n : ℕ} (partner : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧
    v = point (((partner i).val + 1 - t.val) / n)

abbrev Polygon {n : ℕ} (partner : Fin n → Fin n) := Quot (PairRel partner)

def nextIndex {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

def vertexStep {n : ℕ} (hn : 0 < n) (partner : Fin n → Fin n) (i : Fin n) : Fin n :=
  nextIndex hn (partner i)

def edgeImage {n : ℕ} (partner : Fin n → Fin n) (i : Fin n) : Set (Polygon partner) :=
  Set.range (fun t : Icc (0 : ℝ) 1 => Quot.mk (PairRel partner) (point ((i.val + t.val) / n)))

def Collapse {X : Type*} (A : Set X) (x y : X) : Prop := x ∈ A ∧ y ∈ A

def vertex {n : ℕ} (i : Fin n) : Disk := point ((i.val : ℝ) / n)

def side {n : ℕ} (i : Fin n) (t : ℝ) : Disk := point ((i.val + t) / n)

theorem side_zero {n : ℕ} (i : Fin n) : side i 0 = vertex i := by simp [side, vertex]

theorem side_one {n : ℕ} (hn : 0 < n) (i : Fin n) : side i 1 = vertex (nextIndex hn i) := by
  have hi : i.val + 1 ≤ n := i.isLt
  rcases lt_or_eq_of_le hi with h | h
  · simp [side, vertex, nextIndex, Nat.mod_eq_of_lt h]
  · have hc : (i.val : ℝ) + 1 = n := by exact_mod_cast h
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [side, hc, div_self hpos.ne', vertex, nextIndex, h, Nat.mod_self, Nat.cast_zero, zero_div]
    apply Subtype.ext
    change (Real.fourierChar 1 : ℂ) = (Real.fourierChar 0 : ℂ)
    simp [Real.fourierChar_apply']

theorem pair_iff {n : ℕ} (p : Fin n → Fin n) (u v : Disk) :
    PairRel p u v ↔ ∃ (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      u = side i t ∧ v = side (p i) (1-t) := by
  constructor
  · rintro ⟨i,t,rfl,rfl⟩
    refine ⟨i,t,t.2,rfl,?_⟩
    unfold side
    congr 2
    ring
  · rintro ⟨i,t,ht,rfl,rfl⟩
    refine ⟨i,⟨t,ht⟩,rfl,?_⟩
    unfold side
    congr 2
    ring

theorem next_iterate {n : ℕ} (hn : 0 < n) (i : Fin n) (k : ℕ) :
    ((nextIndex hn)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((((nextIndex hn)^[k] i).val + 1) % n) = _
    rw [ih, Nat.mod_add_mod]
    congr 1

theorem next_inj {n : ℕ} (hn : 0 < n) : Function.Injective (nextIndex hn) := by
  have hleft (x : Fin n) : (nextIndex hn)^[n - 1] (nextIndex hn x) = x := by
    rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]
    apply Fin.ext
    rw [next_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  exact Function.LeftInverse.injective hleft

theorem reverse_vertex_step {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (j : Fin n) :
    ∃ k, (vertexStep hn p)^[k] (vertexStep hn p j) = j := by
  have hi : Function.Injective (vertexStep hn p) := (next_inj hn).comp hp.injective
  have he := Function.injective_iff_iterate_factorial_card_eq_id.mp hi
  have hpos : 0 < (Fintype.card (Fin n)).factorial := Nat.factorial_pos _
  refine ⟨(Fintype.card (Fin n)).factorial - 1, ?_⟩
  rw [← Function.iterate_succ_apply,
    show ((Fintype.card (Fin n)).factorial - 1).succ = (Fintype.card (Fin n)).factorial by omega,
    he]
  rfl

def edgeParam {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    Polygon p := Quot.mk (PairRel p) (side i t.val)

def collapsedPoint {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (u : Disk) :
    Quot (Collapse (edgeImage p i)) :=
  Quot.mk _ (Quot.mk (PairRel p) u)

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.PolygonData

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.PolygonDeletion

noncomputable section

def retained {n : ℕ} (p : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase (p i)

theorem retained_mem {n : ℕ} (p : Fin n → Fin n) (i j : Fin n) :
    j ∈ retained p i ↔ j ≠ p i ∧ j ≠ i := by simp [retained]

theorem retained_card {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i) :
    (retained p i).card = n - 2 := by
  rw [retained, Finset.card_erase_of_mem (by simp [hi]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

def restrictPartner {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    (i : Fin n) (j : retained p i) : retained p i :=
  ⟨p j.val, (retained_mem p i _).mpr
    ⟨fun h => ((retained_mem p i _).mp j.property).2 (hp.injective h),
      fun h => ((retained_mem p i _).mp j.property).1
        ((hp j.val).symm.trans (congrArg p h))⟩⟩


def clamp01 (x : ℝ) : ℝ := min (max x 0) 1

def collapseTime {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (x : ℝ) : ℝ :=
  x - clamp01 (x - i.val) - clamp01 (x - (p i).val)

theorem clamp_on {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  rw [clamp01, max_eq_left hx.1, min_eq_left hx.2]

theorem clamp_left {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by simp [clamp01,max_eq_right hx]

theorem clamp_right {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  rw [clamp01, max_eq_left (by linarith), min_eq_right hx]

theorem collapseTime_zero {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    collapseTime p i 0 = 0 := by simp [collapseTime, clamp_left, Nat.cast_nonneg]

theorem collapseTime_end {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    collapseTime p i n = (n : ℝ) - 2 := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : ((p i).val : ℝ) + 1 ≤ n := by exact_mod_cast (p i).isLt
  rw [collapseTime, clamp_right (by linarith), clamp_right (by linarith)]
  ring

theorem clamp_constant_side {n : ℕ} {i j : Fin n} (hij : j ≠ i) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clamp01 (j.val + t - i.val) = clamp01 ((j.val : ℝ) - i.val) := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    rw [clamp_left (by linarith [ht.2]), clamp_left (by linarith)]
  · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    rw [clamp_right (by linarith [ht.1]), clamp_right (by linarith)]

theorem collapseTime_live {n : ℕ} (p : Fin n → Fin n) (i j : Fin n)
    (hj : j ∈ retained p i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    collapseTime p i (j.val + t) = collapseTime p i j.val + t := by
  obtain ⟨h₁,h₂⟩ := (retained_mem p i j).mp hj
  rw [collapseTime, clamp_constant_side h₂ ht, clamp_constant_side h₁ ht, collapseTime]
  ring

theorem collapseTime_dead {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    collapseTime p i (i.val + t) = collapseTime p i i.val ∧
    collapseTime p i ((p i).val + t) = collapseTime p i (p i).val := by
  constructor
  · rw [collapseTime, clamp_constant_side hi.symm ht,
      show (i.val : ℝ) + t - i.val = t by ring, clamp_on ht, collapseTime, sub_self,
      clamp_left le_rfl]
    ring
  · rw [collapseTime, clamp_constant_side hi ht,
      show ((p i).val : ℝ) + t - (p i).val = t by ring, clamp_on ht, collapseTime, sub_self,
      clamp_left le_rfl]
    ring

private theorem one_remove_eq (a x : ℝ) :
    x - clamp01 (x - a) = max (x - 1) (min x a) := by
  by_cases h : x ≤ a
  · rw [clamp_left (sub_nonpos.mpr h), sub_zero, min_eq_left h, max_eq_right (by linarith)]
  rw [min_eq_right (le_of_not_ge h)]
  by_cases h' : a + 1 ≤ x
  · rw [clamp_right (by linarith), max_eq_left (by linarith)]
  · rw [clamp_on (by exact ⟨by linarith [lt_of_not_ge h], by linarith [lt_of_not_ge h']⟩),
      max_eq_right (by linarith [lt_of_not_ge h'])]
    ring

private theorem one_remove_mono (a : ℝ) : Monotone (fun x => x - clamp01 (x-a)) := by
  intro x y h
  change x - clamp01 (x-a) ≤ y - clamp01 (y-a)
  rw [one_remove_eq, one_remove_eq]
  exact max_le_max (by linarith) (min_le_min h le_rfl)

private theorem two_remove_mono {a b : ℝ} (hab : a + 1 ≤ b) :
    Monotone (fun x => x - clamp01 (x-a) - clamp01 (x-b)) := by
  let F := fun x => x - clamp01 (x-a) - clamp01 (x-b)
  have hleft (x : ℝ) (hx : x ≤ a + 1) : F x = x - clamp01 (x-a) := by
    dsimp [F]
    rw [clamp_left (show x-b ≤ 0 by linarith), sub_zero]
  have hright (x : ℝ) (hx : a + 1 ≤ x) : F x = x - clamp01 (x-b) - 1 := by
    dsimp [F]
    rw [clamp_right (show 1 ≤ x-a by linarith)]
    ring
  intro x y hxy
  change F x ≤ F y
  by_cases hx : x ≤ a + 1
  · by_cases hy : y ≤ a + 1
    · rw [hleft x hx, hleft y hy]
      exact one_remove_mono a hxy
    · calc
        F x ≤ F (a + 1) := by
          rw [hleft x hx, hleft _ le_rfl]
          exact one_remove_mono a hx
        _ ≤ F y := by
          rw [hright _ le_rfl, hright y (le_of_not_ge hy)]
          exact sub_le_sub_right (one_remove_mono b (le_of_not_ge hy)) _
  · have hx' := le_of_not_ge hx
    rw [hright x hx', hright y (hx'.trans hxy)]
    exact sub_le_sub_right (one_remove_mono b hxy) _

theorem collapseTime_mono {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i) :
    Monotone (collapseTime p i) := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hx : ((p i).val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    intro x y hxy
    have hh := two_remove_mono hx hxy
    unfold collapseTime
    linarith
  · have hx : (i.val : ℝ) + 1 ≤ (p i).val := by exact_mod_cast h
    exact two_remove_mono hx

def radialTime {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (r t : ℝ) : ℝ :=
  (1-r) * (t / n) + r * (collapseTime p i t / ((n : ℝ)-2))

theorem radialTime_strict {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n)
    (hi : p i ≠ i) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    StrictMono (radialTime p i r) := by
  intro x y h
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h hpos) (sub_pos.mpr hr.2))
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (collapseTime_mono p i hi h.le) (sub_nonneg.mpr hn'.le)) hr.1)

theorem radialTime_zero {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (r : ℝ) :
    radialTime p i r 0 = 0 := by simp [radialTime, collapseTime_zero]

theorem radialTime_end {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n) (r : ℝ) :
    radialTime p i r n = 1 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  rw [radialTime, collapseTime_end, div_self hpos.ne', div_self (sub_pos.mpr hn').ne']
  ring

theorem radialTime_cont {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    Continuous (fun q : ℝ × ℝ => radialTime p i q.1 q.2) := by
  unfold radialTime collapseTime clamp01
  fun_prop


open Set Topology

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev UnitI := Icc (0 : ℝ) 1

def polarDisk (r : UnitI) (a : ℝ) : Disk :=
  ⟨(r.val : ℂ) * (a.fourierChar : ℂ), mem_closedBall_zero_iff.mpr (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.2.1]
    exact r.2.2)⟩

theorem polarDisk_norm (r : UnitI) (a : ℝ) : ‖(polarDisk r a).val‖ = r.val := by
  simp [polarDisk, Circle.norm_coe, abs_of_nonneg r.2.1]

theorem polarDisk_cont : Continuous (fun q : UnitI × ℝ => polarDisk q.1 q.2) := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_snd))

theorem char_surj (z : Circle) : ∃ a : UnitI, a.val.fourierChar = z := by
  let t : ℝ := (z : ℂ).arg / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have ht₀ : -(1/2 : ℝ) ≤ t := by
    apply (le_div_iff₀ hp).mpr
    linarith [Complex.neg_pi_lt_arg (z : ℂ)]
  have ht₁ : t ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    linarith [Complex.arg_le_pi (z : ℂ)]
  have h : 2 * Real.pi * t = (z : ℂ).arg := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
  by_cases ht : 0 ≤ t
  · refine ⟨⟨t,ht,by linarith⟩, ?_⟩
    rw [Real.fourierChar_apply', h, Circle.exp_arg]
  · refine ⟨⟨t+1,by linarith,by linarith⟩, ?_⟩
    change (t+1).fourierChar = z
    rw [Real.fourierChar_apply', mul_add, h, mul_one, Circle.exp_add_two_pi, Circle.exp_arg]

def oldDisk (q : UnitI × UnitI) : Disk := polarDisk q.1 q.2.val

theorem oldDisk_cont : Continuous oldDisk :=
  polarDisk_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem oldDisk_surj : Function.Surjective oldDisk := by
  intro u
  let r : UnitI := ⟨‖u.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp u.property⟩
  by_cases h : ‖u.val‖ = 0
  · refine ⟨(r,⟨0,by norm_num⟩),Subtype.ext ?_⟩
    change ((‖u.val‖ : ℝ) : ℂ) * _ = u.val
    rw [h,norm_eq_zero.mp h]
    simp
  · let c : Circle := ⟨u.val / (‖u.val‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self h])⟩
    obtain ⟨a,ha⟩ := char_surj c
    refine ⟨(r,a),Subtype.ext ?_⟩
    change ((‖u.val‖ : ℝ) : ℂ) * (a.val.fourierChar : ℂ) = u.val
    rw [ha]
    change (‖u.val‖ : ℂ) * (u.val / (‖u.val‖ : ℂ)) = u.val
    field_simp [Complex.ofReal_ne_zero.mpr h]

theorem char_eq_endpoints (a b : UnitI) (h : a.val.fourierChar = b.val.fourierChar) :
    a = b ∨ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by
  rw [Real.fourierChar_apply',Real.fourierChar_apply'] at h
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h
  have he : a.val = b.val + k := by
    have h' : (2 * Real.pi) * a.val = (2 * Real.pi) * (b.val + k) := by
      linarith only [hk, show (2 * Real.pi) * (b.val + k) =
        (2 * Real.pi) * b.val + k * (2 * Real.pi) by ring]
    exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h'
  obtain ⟨ha₀,ha₁⟩ := a.2
  obtain ⟨hb₀,hb₁⟩ := b.2
  have hl : (-1 : ℝ) ≤ k := by linarith
  have hu : (k : ℝ) ≤ 1 := by linarith
  have hl' : -1 ≤ k := by exact_mod_cast hl
  have hu' : k ≤ 1 := by exact_mod_cast hu
  have hk' : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl | rfl
  · right; left
    push_cast at he
    exact ⟨by linarith, by linarith⟩
  · exact Or.inl (Subtype.ext (by simpa using he))
  · right; right
    push_cast at he
    exact ⟨by linarith, by linarith⟩

def newDisk {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (q : UnitI × UnitI) : Disk :=
  polarDisk q.1 (radialTime p i q.1.val (q.2.val * n))

theorem newDisk_cont {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    Continuous (newDisk p i) := by
  have hr : Continuous (fun q : UnitI × UnitI => q.1.val) := continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun q : UnitI × UnitI => q.2.val * (n : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).mul continuous_const
  exact polarDisk_cont.comp (continuous_fst.prodMk ((radialTime_cont p i).comp (hr.prodMk ht)))

theorem disk_factor {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n) :
    Function.FactorsThrough (newDisk p i) oldDisk := by
  rintro ⟨r,a⟩ ⟨s,b⟩ h
  have hrs : r = s := Subtype.ext (by
    have he := congrArg (fun u : Disk => ‖u.val‖) h
    simpa only [oldDisk, polarDisk_norm] using he)
  subst s
  by_cases hr : r.val = 0
  · apply Subtype.ext
    simp [newDisk,polarDisk,hr]
  have he : a.val.fourierChar = b.val.fourierChar := by
    apply Subtype.ext
    have hh := congrArg (fun u : Disk => u.val) h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) hh
  rcases char_eq_endpoints a b he with rfl | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rfl
  all_goals
    apply Subtype.ext
    simp [newDisk,polarDisk,h₁,h₂,radialTime_zero,radialTime_end hn,Real.fourierChar_apply']

def collapseDiskFun {n : ℕ} (p : Fin n → Fin n) (i : Fin n) : Disk → Disk :=
  newDisk p i ∘ Function.surjInv oldDisk_surj

theorem collapseDiskFun_apply {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n)
    (q : UnitI × UnitI) : collapseDiskFun p i (oldDisk q) = newDisk p i q :=
  disk_factor hn p i (Function.rightInverse_surjInv oldDisk_surj _)

def collapseDisk {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n) : C(Disk,Disk) :=
  ⟨collapseDiskFun p i, by
    have hq : Topology.IsQuotientMap oldDisk :=
      Topology.IsQuotientMap.of_surjective_continuous oldDisk_surj oldDisk_cont
    rw [hq.continuous_iff]
    have h : collapseDiskFun p i ∘ oldDisk = newDisk p i := funext (collapseDiskFun_apply hn p i)
    rw [h]
    exact newDisk_cont p i⟩

theorem collapseDisk_apply {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n)
    (q : UnitI × UnitI) : collapseDisk hn p i (oldDisk q) = newDisk p i q :=
  collapseDiskFun_apply hn p i q

theorem collapseDisk_surj {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n) :
    Function.Surjective (collapseDisk hn p i) := by
  intro u
  obtain ⟨⟨r,a⟩,ha⟩ := oldDisk_surj u
  let f : ℝ → ℝ := fun t => radialTime p i r.val (t*n)
  have hm' : Continuous (fun t : ℝ => t * (n : ℝ)) := continuous_id.mul continuous_const
  have hc' : Continuous (fun t : ℝ => (r.val, t * (n : ℝ))) :=
    continuous_const.prodMk hm'
  have hf : Continuous f := (radialTime_cont p i).comp hc' 
  have h0 : f 0 = 0 := by simp [f,radialTime_zero]
  have h1 : f 1 = 1 := by simp [f,radialTime_end hn]
  have hm : a.val ∈ Icc (f 0) (f 1) := by simpa only [h0,h1] using a.2
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn hm
  refine ⟨oldDisk (r,⟨b,hb⟩), ?_⟩
  rw [← ha, collapseDisk_apply]
  change polarDisk r (f b) = polarDisk r a.val
  rw [hb']


def bit (a j : ℕ) : ℕ := if a < j then 1 else 0

def position {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i)
    (j : retained p i) : Fin (n - 2) :=
  ⟨j.val.val - bit i.val j.val.val - bit (p i).val j.val.val, by
    obtain ⟨h₁,h₂⟩ := (retained_mem p i j.val).mp j.property
    have hj := j.val.isLt
    have hi' := i.isLt
    have hp' := (p i).isLt
    have h₁' : j.val.val ≠ (p i).val := fun h => h₁ (Fin.ext h)
    have h₂' : j.val.val ≠ i.val := fun h => h₂ (Fin.ext h)
    have h₃' : (p i).val ≠ i.val := fun h => hi (Fin.ext h)
    unfold bit
    split_ifs <;> omega⟩

theorem position_inj {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i) :
    Function.Injective (position p i hi) := by
  intro j k h
  have he := congrArg Fin.val h
  change j.val.val - bit i.val j.val.val - bit (p i).val j.val.val =
    k.val.val - bit i.val k.val.val - bit (p i).val k.val.val at he
  obtain ⟨h₁,h₂⟩ := (retained_mem p i j.val).mp j.property
  obtain ⟨h₃,h₄⟩ := (retained_mem p i k.val).mp k.property
  have h₁' : j.val.val ≠ (p i).val := fun h => h₁ (Fin.ext h)
  have h₂' : j.val.val ≠ i.val := fun h => h₂ (Fin.ext h)
  have h₃' : k.val.val ≠ (p i).val := fun h => h₃ (Fin.ext h)
  have h₄' : k.val.val ≠ i.val := fun h => h₄ (Fin.ext h)
  have h₅' : (p i).val ≠ i.val := fun h => hi (Fin.ext h)
  apply Subtype.ext
  apply Fin.ext
  unfold bit at he
  split_ifs at he <;> omega

def positionEquiv {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i) :
    retained p i ≃ Fin (n - 2) :=
  Equiv.ofBijective (position p i hi) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨position_inj p i hi, by rw [Fintype.card_coe,retained_card p i hi,Fintype.card_fin]⟩)

theorem clamp_value_at_integer (a j : ℕ) :
    clamp01 ((j : ℝ) - a) = (bit a j : ℝ) := by
  unfold bit
  split_ifs with h
  · have hc : (a : ℝ) + 1 ≤ j := by exact_mod_cast h
    simp [clamp_right (show 1 ≤ (j : ℝ) - a by linarith)]
  · have hc : (j : ℝ) ≤ a := by exact_mod_cast (le_of_not_gt h)
    simp [clamp_left (show (j : ℝ) - a ≤ 0 by linarith)]

theorem collapseTime_position {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i)
    (j : retained p i) : collapseTime p i j.val.val = ((position p i hi j).val : ℝ) := by
  rw [collapseTime, clamp_value_at_integer, clamp_value_at_integer]
  change (j.val.val : ℝ) - (bit i.val j.val.val : ℝ) - (bit (p i).val j.val.val : ℝ) =
    ((j.val.val - bit i.val j.val.val - bit (p i).val j.val.val : ℕ) : ℝ)
  have hi' : i.val ≠ (p i).val := fun h => hi (Fin.ext h.symm)
  have hs : bit i.val j.val.val + bit (p i).val j.val.val ≤ j.val.val := by
    unfold bit
    split_ifs <;> omega
  rw [Nat.cast_sub (by omega : bit (p i).val j.val.val ≤ j.val.val - bit i.val j.val.val),
    Nat.cast_sub (by omega : bit i.val j.val.val ≤ j.val.val)]


theorem radialTime_mono {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n)
    (hi : p i ≠ i) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Monotone (radialTime p i r) := by
  intro x y h
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  exact add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hpos.le) (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (collapseTime_mono p i hi h) (sub_nonneg.mpr hn'.le)) hr.1)

private theorem twoRemove_formula {a b : ℝ} (hab : a + 1 ≤ b) (x : ℝ) :
    x - clamp01 (x-a) - clamp01 (x-b) =
      if x < a then x else if x ≤ a+1 then a else
        if x < b then x-1 else if x ≤ b+1 then b-1 else x-2 := by
  split_ifs <;> first
  | rw [clamp_left (show x-a ≤ 0 by linarith),clamp_left (show x-b ≤ 0 by linarith)]
    ring
  | rw [clamp_on (show x-a ∈ Icc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩),
      clamp_left (show x-b ≤ 0 by linarith)]
    ring
  | rw [clamp_right (show 1 ≤ x-a by linarith),clamp_left (show x-b ≤ 0 by linarith)]
    ring
  | rw [clamp_right (show 1 ≤ x-a by linarith),
      clamp_on (show x-b ∈ Icc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩)]
    ring
  | rw [clamp_right (show 1 ≤ x-a by linarith),clamp_right (show 1 ≤ x-b by linarith)]
    ring

private theorem twoRemove_equal {a b x y : ℝ} (hab : a + 1 ≤ b) (hlt : x < y)
    (he : x - clamp01 (x-a) - clamp01 (x-b) = y - clamp01 (y-a) - clamp01 (y-b)) :
    x ∈ Icc a (a+1) ∪ Icc b (b+1) ∧ y ∈ Icc a (a+1) ∪ Icc b (b+1) := by
  rw [twoRemove_formula hab, twoRemove_formula hab] at he
  split_ifs at he <;> simp only [mem_union,mem_Icc] <;>
    first
    | exfalso; linarith
    | constructor <;> first | left; constructor <;> linarith | right; constructor <;> linarith

theorem collapseTime_equal {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (hi : p i ≠ i)
    {x y : ℝ} (he : collapseTime p i x = collapseTime p i y) :
    x = y ∨
      x ∈ Icc (i.val : ℝ) (i.val+1) ∪ Icc ((p i).val : ℝ) ((p i).val+1) ∧
      y ∈ Icc (i.val : ℝ) (i.val+1) ∪ Icc ((p i).val : ℝ) ((p i).val+1) := by
  have haux (u v : ℝ) (h : u < v) (hh : collapseTime p i u = collapseTime p i v) :
      u ∈ Icc (i.val : ℝ) (i.val+1) ∪ Icc ((p i).val : ℝ) ((p i).val+1) ∧
      v ∈ Icc (i.val : ℝ) (i.val+1) ∪ Icc ((p i).val : ℝ) ((p i).val+1) := by
    rcases lt_or_gt_of_ne hi with hpi | hip
    · have hc : ((p i).val : ℝ) + 1 ≤ i.val := by exact_mod_cast hpi
      have hswap : u - clamp01 (u-(p i).val) - clamp01 (u-i.val) =
          v - clamp01 (v-(p i).val) - clamp01 (v-i.val) := by
        unfold collapseTime at hh
        linarith
      simpa only [union_comm] using twoRemove_equal hc h hswap
    · have hc : (i.val : ℝ) + 1 ≤ (p i).val := by exact_mod_cast hip
      exact twoRemove_equal hc h hh
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (haux x y h he)
  · exact Or.inl h
  · exact Or.inr (haux y x h he.symm).symm

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.PolygonDeletion

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.Bridge

open Set Topology
open OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.PolygonData
open OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.PolygonDeletion hiding Disk

noncomputable section

def newPartner {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    (i : Fin n) (hi : p i ≠ i) : Fin (n - 2) → Fin (n - 2) :=
  let e := positionEquiv p i hi
  e ∘ restrictPartner p hp i ∘ e.symm

theorem newPartner_involutive {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    (i : Fin n) (hi : p i ≠ i) : Function.Involutive (newPartner p hp i hi) := by
  intro j
  let e := positionEquiv p i hi
  change e (restrictPartner p hp i (e.symm (e (restrictPartner p hp i (e.symm j))))) = j
  rw [e.symm_apply_apply]
  have he : restrictPartner p hp i (restrictPartner p hp i (e.symm j)) = e.symm j :=
    Subtype.ext (hp (e.symm j).val)
  rw [he,e.apply_symm_apply]

theorem newPartner_no_fixed {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    (hfixed : ∀ i, p i ≠ i) (i : Fin n) (j : Fin (n - 2)) :
    newPartner p hp i (hfixed i) j ≠ j := by
  intro h
  let e := positionEquiv p i (hfixed i)
  have he : restrictPartner p hp i (e.symm j) = e.symm j := by
    simpa only [newPartner, Function.comp_apply, ← show e = positionEquiv p i (hfixed i) from rfl,
      e.symm_apply_apply] using congrArg e.symm h
  exact hfixed _ (congrArg Subtype.val he)

theorem collapseDisk_boundary {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) :
    collapseDisk hn p i (point (t / n)) = point (collapseTime p i t / ((n : ℝ) - 2)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  let q : UnitI × UnitI := (⟨1,by norm_num⟩,
    ⟨t / n,div_nonneg ht.1 hpos.le,(div_le_one hpos).mpr ht.2⟩)
  have hq : oldDisk q = point (t / n) := Subtype.ext (by
    change (1 : ℂ) * (Real.fourierChar (t / n) : ℂ) = _
    exact one_mul _)
  rw [← hq, collapseDisk_apply]
  apply Subtype.ext
  change (1 : ℂ) * (Real.fourierChar (radialTime p i 1 (t / n * n)) : ℂ) = _
  rw [one_mul, div_mul_cancel₀ _ hpos.ne', radialTime]
  simp [point]

theorem side_parameter_mem {n : ℕ} (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (j.val : ℝ) + t ∈ Icc (0 : ℝ) n := by
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  exact ⟨by positivity [ht.1], by linarith [ht.2]⟩

theorem collapseDisk_live {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n)
    (i : Fin n) (hi : p i ≠ i) (j : retained p i) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    collapseDisk hn p i (side j.val t) = side (position p i hi j) t := by
  rw [side, collapseDisk_boundary hn p i (side_parameter_mem j.val ht),
    collapseTime_live p i j.val j.property ht, collapseTime_position p i hi, side]
  have hm : (2 : ℝ) ≤ n := by exact_mod_cast hn.le
  rw [Nat.cast_sub (by omega : 2 ≤ n)]
  norm_num

theorem collapseDisk_dead {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n)
    (i : Fin n) (hi : p i ≠ i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    collapseDisk hn p i (side i t) = collapseDisk hn p i (vertex i) ∧
    collapseDisk hn p i (side (p i) t) = collapseDisk hn p i (vertex (p i)) := by
  have h (j : Fin n) : (j.val : ℝ) ∈ Icc (0 : ℝ) n :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast j.isLt.le⟩
  obtain ⟨h₁,h₂⟩ := collapseTime_dead p i hi ht
  constructor
  · rw [side,vertex,collapseDisk_boundary hn p i (side_parameter_mem i ht),
      collapseDisk_boundary hn p i (h i),h₁]
  · rw [side,vertex,collapseDisk_boundary hn p i (side_parameter_mem (p i) ht),
      collapseDisk_boundary hn p i (h (p i)),h₂]

theorem deleted_side_values_eq {n : ℕ} (hn : 0 < n)
    (p : Fin n → Fin n) (hp : Function.Involutive p) (i : Fin n)
    (hd : ¬ ∃ k, (vertexStep hn p)^[k] i = nextIndex hn i)
    {X : Type*} (F : Disk → X)
    (hlive : ∀ j, j ≠ i → j ≠ p i → F (vertex j) = F (vertex (vertexStep hn p j))) :
    F (vertex (vertexStep hn p i)) = F (vertex i) := by
  let step := vertexStep hn p
  have he : ∃ k, step^[k] (step i) = i := reverse_vertex_step hn p hp i
  let k := Nat.find he
  have hk : step^[k] (step i) = i := Nat.find_spec he
  have havoid (l : ℕ) (hl : l < k) : step^[l] (step i) ≠ i := fun eq =>
    (not_lt_of_ge (Nat.find_min' he eq)) hl
  have havoid' (l : ℕ) : step^[l] (step i) ≠ p i := by
    intro heq
    apply hd
    refine ⟨l + 2, ?_⟩
    change step^[l + 2] i = _
    rw [show l + 2 = (l+1)+1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply, heq]
    change nextIndex hn (p (p i)) = _
    rw [hp i]
  have hpath (l : ℕ) (hl : l ≤ k) :
      F (vertex (step i)) = F (vertex (step^[l] (step i))) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have hlt : l < k := hl
      rw [Function.iterate_succ_apply']
      exact (ih hlt.le).trans (hlive _ (havoid l hlt) (havoid' l))
  exact (hpath k le_rfl).trans (congrArg (F ∘ vertex) hk)


theorem orbit_respects_vertex {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) (j : Fin n)
    (k : ℕ) : Quot.mk (PairRel p) (vertex j) =
      Quot.mk (PairRel p) (vertex ((vertexStep hn p)^[k] j)) := by
  have hs (a : Fin n) : PairRel p (vertex a) (vertex (vertexStep hn p a)) := by
    apply (pair_iff p _ _).mpr
    refine ⟨a,0,by norm_num,(side_zero a).symm,?_⟩
    simpa only [sub_zero,vertexStep] using (side_one hn (p a)).symm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Quot.sound (hs _))

theorem no_reach_of_embedding {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) (i : Fin n)
    (he : IsEmbedding (edgeParam p i)) :
    ¬ ∃ k, (vertexStep hn p)^[k] i = nextIndex hn i := by
  rintro ⟨k,hk⟩
  have hh := orbit_respects_vertex hn p i k
  rw [hk] at hh
  have hp : edgeParam p i ⟨0,by norm_num⟩ = edgeParam p i ⟨1,by norm_num⟩ := by
    simpa only [edgeParam,side_zero,side_one hn] using hh
  have heq := congrArg (fun t : UnitI => t.val) (he.injective hp)
  norm_num at heq

theorem collapseDisk_pair_live {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (i : Fin n) (hi : p i ≠ i) (j : retained p i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PairRel (newPartner p hp i hi)
      (collapseDisk hn p i (side j.val t))
      (collapseDisk hn p i (side (p j.val) (1-t))) := by
  let j' := restrictPartner p hp i j
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h' : newPartner p hp i hi (position p i hi j) = position p i hi j' := by
    change positionEquiv p i hi (restrictPartner p hp i ((positionEquiv p i hi).symm
      (positionEquiv p i hi j))) = positionEquiv p i hi j'
    rw [Equiv.symm_apply_apply]
  change PairRel _ (collapseDisk hn p i (side j.val t))
    (collapseDisk hn p i (side j'.val (1-t)))
  rw [collapseDisk_live hn p i hi j ht, collapseDisk_live hn p i hi j' ht']
  exact (pair_iff _ _ _).mpr ⟨position p i hi j,t,ht,rfl,by rw [h']⟩

theorem collapseDisk_pair {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (i : Fin n) (hi : p i ≠ i)
    (he : IsEmbedding (edgeParam p i)) (u v : Disk) (h : PairRel p u v) :
    Quot.mk (PairRel (newPartner p hp i hi)) (collapseDisk hn p i u) =
      Quot.mk (PairRel (newPartner p hp i hi)) (collapseDisk hn p i v) := by
  have hn' : 0 < n := by omega
  let F := Quot.mk (PairRel (newPartner p hp i hi)) ∘ collapseDisk hn p i
  have hlive (j : Fin n) (hji : j ≠ i) (hjp : j ≠ p i) :
      F (vertex j) = F (vertex (vertexStep hn' p j)) := by
    let u : retained p i := ⟨j,(retained_mem p i j).mpr ⟨hjp,hji⟩⟩
    have h := Quot.sound (collapseDisk_pair_live hn p hp i hi u (t := 0) (by norm_num))
    change F (side j 0) = F (side (p j) (1-0)) at h
    simpa only [sub_zero,side_one hn',side_zero,vertexStep] using h
  have hdel : F (vertex (vertexStep hn' p i)) = F (vertex i) :=
    deleted_side_values_eq hn' p hp i (no_reach_of_embedding hn' p i he) F hlive
  have hswap : F (vertex (p i)) = F (vertex i) := by
    have hh := congrArg (Quot.mk (PairRel (newPartner p hp i hi)))
      (collapseDisk_dead hn p i hi (t := 1) (by norm_num)).2
    change F (side (p i) 1) = F (vertex (p i)) at hh
    rw [side_one hn'] at hh
    exact hh.symm.trans hdel
  obtain ⟨j,t,ht,rfl,rfl⟩ := (pair_iff p u v).mp h
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  by_cases hji : j = i
  · subst j
    change F (side i t) = F (side (p i) (1-t))
    dsimp only [F, Function.comp_apply] at hswap ⊢
    rw [(collapseDisk_dead hn p i hi ht).1,
      (collapseDisk_dead hn p i hi ht').2]
    exact hswap.symm
  by_cases hjp : j = p i
  · subst j
    rw [hp i]
    change F (side (p i) t) = F (side i (1-t))
    dsimp only [F, Function.comp_apply] at hswap ⊢
    rw [(collapseDisk_dead hn p i hi ht).2,
      (collapseDisk_dead hn p i hi ht').1]
    exact hswap
  exact Quot.sound (collapseDisk_pair_live hn p hp i hi
    ⟨j,(retained_mem p i j).mpr ⟨hjp,hji⟩⟩ ht)


theorem boundary_in_collapsed_edge {n : ℕ} (p : Fin n → Fin n)
    (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (i.val : ℝ) (i.val+1) ∪ Icc ((p i).val : ℝ) ((p i).val+1)) :
    Quot.mk (PairRel p) (point (x / n)) ∈ edgeImage p i := by
  rcases hx with h | h
  · refine ⟨⟨x-i.val,⟨by linarith [h.1],by linarith [h.2]⟩⟩,?_⟩
    change Quot.mk (PairRel p) (point ((i.val + (x-i.val)) / n)) =
      Quot.mk (PairRel p) (point (x / n))
    rw [show (i.val : ℝ) + (x-i.val) = x by ring]
  · let s : ℝ := 1 - (x-(p i).val)
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [h.2],by dsimp [s]; linarith [h.1]⟩
    refine ⟨⟨s,hs⟩,?_⟩
    change Quot.mk (PairRel p) (side i s) = Quot.mk (PairRel p) (point (x / n))
    apply Quot.sound
    apply (pair_iff p _ _).mpr
    refine ⟨i,s,hs,rfl,?_⟩
    rw [side, show ((p i).val : ℝ) + (1-s) = x by dsimp [s]; ring]

theorem boundary_same_lift {n : ℕ} (p : Fin n → Fin n) (i : Fin n)
    (hi : p i ≠ i) {x y : ℝ} (h : collapseTime p i x = collapseTime p i y) :
    collapsedPoint p i (point (x / n)) = collapsedPoint p i (point (y / n)) := by
  rcases collapseTime_equal p i hi h with rfl | ⟨hx,hy⟩
  · rfl
  · exact Quot.sound ⟨boundary_in_collapsed_edge p i hx, boundary_in_collapsed_edge p i hy⟩

theorem boundary_period {n : ℕ} (hn : 0 < n) :
    point (0 / (n : ℝ)) = point ((n : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [zero_div,div_self hn'.ne']
  apply Subtype.ext
  simp [point,Real.fourierChar_apply']

theorem collapseDisk_fiber {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n)
    (i : Fin n) (hi : p i ≠ i) (u v : Disk)
    (h : collapseDisk hn p i u = collapseDisk hn p i v) :
    collapsedPoint p i u = collapsedPoint p i v := by
  obtain ⟨⟨r,a⟩,rfl⟩ := oldDisk_surj u
  obtain ⟨⟨s,b⟩,rfl⟩ := oldDisk_surj v
  rw [collapseDisk_apply,collapseDisk_apply] at h
  have hrs : r = s := Subtype.ext (by
    have hh := congrArg (fun z : Disk => ‖z.val‖) h
    simpa only [newDisk,polarDisk_norm] using hh)
  subst s
  by_cases hr : r.val = 0
  · congr 1
    apply Subtype.ext
    simp [oldDisk,polarDisk,hr]
  let f : ℝ → ℝ := fun t => radialTime p i r.val t
  have hf : Monotone f := radialTime_mono hn p i hi r.2
  have f0 : f 0 = 0 := radialTime_zero p i r.val
  have fn : f n = 1 := radialTime_end hn p i r.val
  have hbounds (x : UnitI) : x.val * n ∈ Icc (0 : ℝ) n :=
    ⟨mul_nonneg x.2.1 (Nat.cast_nonneg _), mul_le_of_le_one_left (Nat.cast_nonneg _) x.2.2⟩
  have f_bounds (x : UnitI) : f (x.val*n) ∈ Icc (0 : ℝ) 1 :=
    ⟨f0 ▸ hf (hbounds x).1,fn ▸ hf (hbounds x).2⟩
  let A : UnitI := ⟨f (a.val*n),f_bounds a⟩
  let B : UnitI := ⟨f (b.val*n),f_bounds b⟩
  have hfun : A.val.fourierChar = B.val.fourierChar := by
    apply Subtype.ext
    have he := congrArg (fun z : Disk => z.val) h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) he
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_cases hr1 : r.val = 1
  · have hold (q : UnitI) : oldDisk (r,q) = point ((q.val * n) / n) := by
      apply Subtype.ext
      change (r.val : ℂ) * (q.val.fourierChar : ℂ) = (Real.fourierChar (q.val*n/n) : ℂ)
      rw [hr1, Complex.ofReal_one,one_mul,mul_div_cancel_right₀ _ hn0.ne']
    have hf' (x : ℝ) : f x = collapseTime p i x / ((n : ℝ)-2) := by
      simp [f,radialTime,hr1]
    have htrans (x y : ℝ) (h : f x = f y) :
        collapsedPoint p i (point (x/n)) = collapsedPoint p i (point (y/n)) := by
      rw [hf',hf'] at h
      exact boundary_same_lift p i hi ((div_left_inj' (sub_pos.mpr hn').ne').mp h)
    have hperiod := congrArg (collapsedPoint p i) (boundary_period (n := n) (by omega))
    rw [hold a,hold b]
    rcases char_eq_endpoints A B hfun with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact htrans _ _ (congrArg Subtype.val h)
    · exact (htrans _ _ (h₁.trans f0.symm)).trans
        (hperiod.trans (htrans _ _ (fn.trans h₂.symm)))
    · exact (htrans _ _ (h₁.trans fn.symm)).trans
        (hperiod.symm.trans (htrans _ _ (f0.trans h₂.symm)))
  · have hp : StrictMono f := radialTime_strict hn p i hi ⟨r.2.1,lt_of_le_of_ne r.2.2 hr1⟩
    have h_eq (x y : UnitI) (h : f (x.val*n) = f (y.val*n)) : x = y :=
      Subtype.ext (mul_right_cancel₀ hn0.ne' (hp.injective h))
    have h_zero (x : UnitI) (h : f (x.val*n) = 0) : x.val = 0 := by
      have hh := hp.injective (h.trans f0.symm)
      exact mul_right_cancel₀ hn0.ne' (hh.trans (zero_mul _).symm)
    have h_one (x : UnitI) (h : f (x.val*n) = 1) : x.val = 1 := by
      have hh := hp.injective (h.trans fn.symm)
      exact mul_right_cancel₀ hn0.ne' (hh.trans (one_mul _).symm)
    have hperiod : polarDisk r 0 = polarDisk r 1 := by
      apply Subtype.ext
      simp [polarDisk, Real.fourierChar_apply']
    rcases char_eq_endpoints A B hfun with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h_eq a b (congrArg Subtype.val h)]
    · change collapsedPoint p i (polarDisk r a.val) = collapsedPoint p i (polarDisk r b.val)
      rw [h_zero a h₁,h_one b h₂,hperiod]
    · change collapsedPoint p i (polarDisk r a.val) = collapsedPoint p i (polarDisk r b.val)
      rw [h_one a h₁,h_zero b h₂,hperiod]

theorem collapseDisk_lift_pair {n : ℕ} (hn : 2 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (i : Fin n) (hi : p i ≠ i)
    (a b : Disk) (h : PairRel (newPartner p hp i hi) a b) :
    ∃ u v, collapseDisk hn p i u = a ∧ collapseDisk hn p i v = b ∧
      collapsedPoint p i u = collapsedPoint p i v := by
  obtain ⟨j,t,ht,rfl,rfl⟩ := (pair_iff _ a b).mp h
  let e := positionEquiv p i hi
  let k : retained p i := e.symm j
  let l := restrictPartner p hp i k
  have hk : position p i hi k = j := e.apply_symm_apply j
  have hl : position p i hi l = newPartner p hp i hi j := rfl
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨side k.val t,side l.val (1-t),?_,?_,?_⟩
  · rw [collapseDisk_live hn p i hi k ht,hk]
  · rw [collapseDisk_live hn p i hi l ht',hl]
  · exact congrArg (Quot.mk (Collapse (edgeImage p i)))
      (Quot.sound ((pair_iff p _ _).mpr ⟨k.val,t,ht,rfl,rfl⟩))

theorem prove_H4 :
  ∀ (n : ℕ), 2 < n → ∀ (p : Fin n → Fin n),
    Function.Involutive p → (∀ i, p i ≠ i) →
    ∀ i, IsEmbedding (edgeParam p i) →
      ∃ (m : ℕ) (_ : 0 < m) (_ : m < n) (short : Fin m → Fin m) (F : Disk → Disk),
        Function.Involutive short ∧ (∀ j, short j ≠ j) ∧
        Continuous F ∧ Function.Surjective F ∧
        (∀ u v, PairRel p u v →
          Quot.mk (PairRel short) (F u) = Quot.mk (PairRel short) (F v)) ∧
        (∀ s t : Icc (0 : ℝ) 1,
          Quot.mk (PairRel short) (F (side i s.val)) =
            Quot.mk (PairRel short) (F (side i t.val))) ∧
        (∀ u v, F u = F v → collapsedPoint p i u = collapsedPoint p i v) ∧
        (∀ a b, PairRel short a b →
          ∃ u v, F u = a ∧ F v = b ∧ collapsedPoint p i u = collapsedPoint p i v) := by
  intro n hn p hp hfree i he
  let short := newPartner p hp i (hfree i)
  let F := collapseDisk hn p i
  refine ⟨n-2,by omega,by omega,short,F,newPartner_involutive p hp i (hfree i),
    newPartner_no_fixed p hp hfree i,F.continuous,collapseDisk_surj hn p i,
    collapseDisk_pair hn p hp i (hfree i) he, ?_,
    collapseDisk_fiber hn p i (hfree i), collapseDisk_lift_pair hn p hp i (hfree i)⟩
  intro s t
  have h₁ := (collapseDisk_dead hn p i (hfree i) s.property).1
  have h₂ := (collapseDisk_dead hn p i (hfree i) t.property).1
  exact congrArg (Quot.mk (PairRel short)) (h₁.trans h₂.symm)

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.Bridge

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.Bridge.prove_H4
