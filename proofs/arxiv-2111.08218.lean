import OMAStatements.S_arxiv_2111_08218

namespace OMA.P_arxiv_2111_08218

open OMA.S_arxiv_2111_08218 MeasureTheory Set

/-! ### The chain of moves -/

instance (P : List Pt) : Decidable (IsPolygon P) := by unfold IsPolygon; infer_instance

inductive Instr
  | rot (k : ℕ)
  | edge (e : Pt)
  | unedge
  | corner

def run : Instr → List Pt → List Pt
  | .rot k, P => P.rotate k
  | .edge e, a :: b :: L => a :: (a + e) :: (b + e) :: b :: L
  | .unedge, a :: _ :: _ :: b :: L => a :: b :: L
  | .corner, a :: b :: c :: L => a :: (a + c - b) :: c :: L
  | _, P => P

def ok : Instr → List Pt → Bool
  | .rot _, _ => true
  | .edge _, _ :: _ :: _ => true
  | .unedge, a :: x :: y :: b :: _ => y = b + (x - a)
  | .corner, _ :: _ :: _ :: _ => true
  | _, _ => false

lemma run_sound (i : Instr) (P : List Pt) (h : ok i P = true) (hP : IsPolygon P) (hQ : IsPolygon (run i P)) :
    SameKnot P (run i P) := by
  match i, P, h, hP, hQ with
  | .rot k, P, _, hP, hQ => exact .rel _ _ ⟨hP, hQ, .rotate P k⟩
  | .edge e, a :: b :: L, _, hP, hQ => exact .rel _ _ ⟨hP, hQ, .edge a b e L⟩
  | .unedge, a :: x :: y :: b :: L, h, hP, hQ =>
    have h1 : y = b + (x - a) := by simpa [ok] using h
    have h2 : x = a + (x - a) := by abel
    refine .symm _ _ (.rel _ _ ⟨hQ, hP, ?_⟩)
    have := Move.edge a b (x - a) L
    rw [← h1, ← h2] at this
    exact this
  | .corner, a :: b :: c :: L, _, hP, hQ => exact .rel _ _ ⟨hP, hQ, .corner a b c L⟩

def check : List Instr → List Pt → List Pt → Bool
  | [], P, Q => decide (P = Q)
  | i :: l, P, Q => ok i P && decide (IsPolygon (run i P)) && check l (run i P) Q

lemma check_sound : ∀ (l : List Instr) (P Q : List Pt), IsPolygon P → check l P Q = true → SameKnot P Q
  | [], P, Q, _, h => by
    have : P = Q := by simpa [check] using h
    rw [this]; exact .refl _
  | i :: l, P, Q, hP, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .trans _ _ _ (run_sound i P h.1.1 hP h.1.2) (check_sound l _ _ h.1.2 h.2)

def chain : List Instr :=
  [.edge (0, -1, 0), .rot 1, .edge (1, 0, 0), .rot 26, .unedge, .rot 3, .corner, .rot 25, .corner, .rot 11, .edge (0, -1, 0), .rot 2, .corner, .rot 1, .unedge, .rot 16, .edge (0, 0, -1), .rot 2, .unedge, .rot 12, .corner, .rot 24, .unedge, .rot 21, .edge (0, -1, 0), .rot 25, .corner, .rot 11, .edge (-1, 0, 0), .rot 27, .corner, .rot 14, .corner, .rot 26, .unedge]

lemma poly24 : IsPolygon K24 := by decide +kernel
lemma poly26 : IsPolygon K26 := by decide +kernel
lemma same : SameKnot K24 K26 := check_sound chain _ _ poly24 (by decide +kernel)

/-! ### The volume of a simplex -/

/-- The open standard simplex. -/
def Δ : Set (Fin 3 → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_mul (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

noncomputable def D (s : Fin 3 → Bool) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' (Matrix.diagonal fun i => sg (s i))

lemma vol_D (s : Fin 3 → Bool) : volume (D s '' Δ) = volume Δ := by
  rw [Measure.addHaar_image_linearMap, D, LinearMap.det_toLin', Matrix.det_diagonal, Finset.abs_prod]
  have : ∀ i, |sg (s i)| = 1 := fun i => by cases s i <;> simp [sg]
  simp [this]

lemma vol_octa : volume {x : Fin 3 → ℝ | ∑ i, |x i| < 1} = ENNReal.ofReal (4 / 3) := by
  have h := volume_sum_rpow_lt_one (Fin 3) (p := 1) le_rfl
  simp only [Real.rpow_one] at h
  rw [h]
  congr 1
  have h1 : Real.Gamma (1 / 1 + 1) = 1 := by norm_num
  have h2 : Real.Gamma ((Fintype.card (Fin 3) : ℝ) / 1 + 1) = 6 := by
    have := Real.Gamma_nat_eq_factorial 3
    rw [Fintype.card_fin, div_one, this]
    norm_num [Nat.factorial]
  rw [h1, h2, Fintype.card_fin]
  norm_num

lemma vol_Δ : ENNReal.ofReal (1 / 6) ≤ volume Δ := by
  have h1 : {x : Fin 3 → ℝ | ∑ i, |x i| < 1} ⊆ (⋃ s : Fin 3 → Bool, D s '' Δ) ∪ ⋃ i : Fin 3, {x | x i = 0} := by
    intro x hx
    by_cases h0 : ∃ i, x i = 0
    · exact Or.inr (mem_iUnion.2 h0)
    · push Not at h0
      refine Or.inl (mem_iUnion.2 ⟨fun i => decide (0 < x i), fun i => |x i|, ⟨fun i => abs_pos.2 (h0 i), hx⟩, ?_⟩)
      funext i
      rw [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      rcases (h0 i).lt_or_gt with h | h
      · simp [sg, not_lt.2 h.le, abs_of_neg h]
      · simp [sg, h, abs_of_pos h]
  have h2 : volume (⋃ i : Fin 3, {x : Fin 3 → ℝ | x i = 0}) = 0 := by
    rw [measure_iUnion_null_iff]
    intro i
    exact Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) i 0
  have h3 : ENNReal.ofReal (4 / 3) ≤ 8 * volume Δ := by
    rw [← vol_octa]
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [h2, add_zero]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun s _ => vol_D s]
    simp
  have h4 : ENNReal.ofReal (4 / 3) = 8 * ENNReal.ofReal (1 / 6) := by
    rw [show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h4] at h3
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3

lemma open_Δ : IsOpen Δ := by
  have : Δ = (⋂ i : Fin 3, {x | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by
    ext x; simp [Δ]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-! ### Lattice simplices -/

structure Tet where
  a : Pt
  b : Pt
  c : Pt
  d : Pt

def Tet.det (t : Tet) : ℤ :=
  (t.b.1 - t.a.1) * ((t.c.2.1 - t.a.2.1) * (t.d.2.2 - t.a.2.2) - (t.d.2.1 - t.a.2.1) * (t.c.2.2 - t.a.2.2))
  - (t.c.1 - t.a.1) * ((t.b.2.1 - t.a.2.1) * (t.d.2.2 - t.a.2.2) - (t.d.2.1 - t.a.2.1) * (t.b.2.2 - t.a.2.2))
  + (t.d.1 - t.a.1) * ((t.b.2.1 - t.a.2.1) * (t.c.2.2 - t.a.2.2) - (t.c.2.1 - t.a.2.1) * (t.b.2.2 - t.a.2.2))

noncomputable def Tet.M (t : Tet) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(t.b.1 : ℝ) - t.a.1, (t.c.1 : ℝ) - t.a.1, (t.d.1 : ℝ) - t.a.1;
     (t.b.2.1 : ℝ) - t.a.2.1, (t.c.2.1 : ℝ) - t.a.2.1, (t.d.2.1 : ℝ) - t.a.2.1;
     (t.b.2.2 : ℝ) - t.a.2.2, (t.c.2.2 : ℝ) - t.a.2.2, (t.d.2.2 : ℝ) - t.a.2.2]

lemma Tet.det_M (t : Tet) : t.M.det = (t.det : ℝ) := by
  rw [Matrix.det_fin_three]
  simp [Tet.M, Tet.det]
  ring

/-- The open simplex. -/
def Tet.set (t : Tet) : Set (Fin 3 → ℝ) := (fun x => toR t.a + x) '' (Matrix.toLin' t.M '' Δ)

lemma Tet.vol (t : Tet) : ENNReal.ofReal (|(t.det : ℝ)| / 6) ≤ volume t.set := by
  rw [Tet.set, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin', t.det_M,
    div_eq_mul_one_div, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right vol_Δ _

lemma Tet.isOpen (t : Tet) (h : t.det ≠ 0) : IsOpen t.set := by
  have h1 : LinearMap.det (Matrix.toLin' t.M) ≠ 0 := by
    rw [LinearMap.det_toLin', t.det_M]; exact_mod_cast h
  have h2 : IsOpen (Matrix.toLin' t.M '' Δ) :=
    ((Matrix.toLin' t.M).equivOfDetNeZero h1).toContinuousLinearEquiv.toHomeomorph.isOpenMap _ open_Δ
  exact (Homeomorph.addLeft (toR t.a)).isOpenMap _ h2

/-- Barycentric coordinates. -/
lemma Tet.mem (t : Tet) {x : Fin 3 → ℝ} (h : x ∈ t.set) : ∃ p q r s : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ p + q + r + s = 1 ∧
    x = p • toR t.a + q • toR t.b + r • toR t.c + s • toR t.d := by
  obtain ⟨_, ⟨w, ⟨hw, hw1⟩, rfl⟩, rfl⟩ := h
  rw [Fin.sum_univ_three] at hw1
  refine ⟨1 - w 0 - w 1 - w 2, w 0, w 1, w 2, by linarith, hw 0, hw 1, hw 2, by ring, ?_⟩
  funext i
  fin_cases i <;> simp [toR, Tet.M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- An integral linear form. -/
def idot (l : ℤ × ℤ × ℤ × ℤ) (p : Pt) : ℤ := l.1 * p.1 + l.2.1 * p.2.1 + l.2.2.1 * p.2.2

def rdot (l : ℤ × ℤ × ℤ × ℤ) (x : Fin 3 → ℝ) : ℝ := l.1 * x 0 + l.2.1 * x 1 + l.2.2.1 * x 2

lemma rdot_toR (l : ℤ × ℤ × ℤ × ℤ) (p : Pt) : rdot l (toR p) = (idot l p : ℝ) := by
  simp [rdot, idot, toR]

lemma rdot_comb (l : ℤ × ℤ × ℤ × ℤ) (p q r s : ℝ) (a b c d : Fin 3 → ℝ) :
    rdot l (p • a + q • b + r • c + s • d) = p * rdot l a + q * rdot l b + r * rdot l c + s * rdot l d := by
  simp [rdot]; ring

def Tet.below (t : Tet) (l : ℤ × ℤ × ℤ × ℤ) : Prop :=
  (idot l t.a ≤ l.2.2.2 ∧ idot l t.b ≤ l.2.2.2 ∧ idot l t.c ≤ l.2.2.2 ∧ idot l t.d ≤ l.2.2.2) ∧
  (idot l t.a < l.2.2.2 ∨ idot l t.b < l.2.2.2 ∨ idot l t.c < l.2.2.2 ∨ idot l t.d < l.2.2.2)

def Tet.above (t : Tet) (l : ℤ × ℤ × ℤ × ℤ) : Prop :=
  l.2.2.2 ≤ idot l t.a ∧ l.2.2.2 ≤ idot l t.b ∧ l.2.2.2 ≤ idot l t.c ∧ l.2.2.2 ≤ idot l t.d

instance (t : Tet) (l : ℤ × ℤ × ℤ × ℤ) : Decidable (t.below l) := by unfold Tet.below; infer_instance
instance (t : Tet) (l : ℤ × ℤ × ℤ × ℤ) : Decidable (t.above l) := by unfold Tet.above; infer_instance

lemma Tet.lt_of_below {t : Tet} {l : ℤ × ℤ × ℤ × ℤ} (h : t.below l) {x : Fin 3 → ℝ} (hx : x ∈ t.set) :
    rdot l x < (l.2.2.2 : ℝ) := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, h1, rfl⟩ := t.mem hx
  obtain ⟨⟨ha, hb, hc, hd⟩, hst⟩ := h
  rw [rdot_comb, rdot_toR, rdot_toR, rdot_toR, rdot_toR]
  have ha' : (0 : ℝ) ≤ l.2.2.2 - idot l t.a := sub_nonneg.2 (by exact_mod_cast ha)
  have hb' : (0 : ℝ) ≤ l.2.2.2 - idot l t.b := sub_nonneg.2 (by exact_mod_cast hb)
  have hc' : (0 : ℝ) ≤ l.2.2.2 - idot l t.c := sub_nonneg.2 (by exact_mod_cast hc)
  have hd' : (0 : ℝ) ≤ l.2.2.2 - idot l t.d := sub_nonneg.2 (by exact_mod_cast hd)
  have e1 := mul_nonneg hp.le ha'
  have e2 := mul_nonneg hq.le hb'
  have e3 := mul_nonneg hr.le hc'
  have e4 := mul_nonneg hs.le hd'
  have e : (l.2.2.2 : ℝ) = p * l.2.2.2 + q * l.2.2.2 + r * l.2.2.2 + s * l.2.2.2 := by
    rw [← add_mul, ← add_mul, ← add_mul, h1, one_mul]
  rcases hst with h | h | h | h
  · have := mul_pos hp (sub_pos.2 (show (idot l t.a : ℝ) < l.2.2.2 by exact_mod_cast h)); linarith
  · have := mul_pos hq (sub_pos.2 (show (idot l t.b : ℝ) < l.2.2.2 by exact_mod_cast h)); linarith
  · have := mul_pos hr (sub_pos.2 (show (idot l t.c : ℝ) < l.2.2.2 by exact_mod_cast h)); linarith
  · have := mul_pos hs (sub_pos.2 (show (idot l t.d : ℝ) < l.2.2.2 by exact_mod_cast h)); linarith

lemma Tet.ge_of_above {t : Tet} {l : ℤ × ℤ × ℤ × ℤ} (h : t.above l) {x : Fin 3 → ℝ} (hx : x ∈ t.set) :
    (l.2.2.2 : ℝ) ≤ rdot l x := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, h1, rfl⟩ := t.mem hx
  obtain ⟨ha, hb, hc, hd⟩ := h
  rw [rdot_comb, rdot_toR, rdot_toR, rdot_toR, rdot_toR]
  have e1 := mul_nonneg hp.le (sub_nonneg.2 (show (l.2.2.2 : ℝ) ≤ idot l t.a by exact_mod_cast ha))
  have e2 := mul_nonneg hq.le (sub_nonneg.2 (show (l.2.2.2 : ℝ) ≤ idot l t.b by exact_mod_cast hb))
  have e3 := mul_nonneg hr.le (sub_nonneg.2 (show (l.2.2.2 : ℝ) ≤ idot l t.c by exact_mod_cast hc))
  have e4 := mul_nonneg hs.le (sub_nonneg.2 (show (l.2.2.2 : ℝ) ≤ idot l t.d by exact_mod_cast hd))
  have e : (l.2.2.2 : ℝ) = p * l.2.2.2 + q * l.2.2.2 + r * l.2.2.2 + s * l.2.2.2 := by
    rw [← add_mul, ← add_mul, ← add_mul, h1, one_mul]
  linarith

lemma Tet.disjoint {t u : Tet} {l : ℤ × ℤ × ℤ × ℤ} (h1 : t.below l) (h2 : u.above l) : Disjoint t.set u.set :=
  Set.disjoint_left.2 fun _ hx hy => absurd (Tet.lt_of_below h1 hx) (not_lt.2 (Tet.ge_of_above h2 hy))

lemma Tet.subset {t : Tet} {S : Set (Fin 3 → ℝ)} (hS : Convex ℝ S) (ha : toR t.a ∈ S) (hb : toR t.b ∈ S) (hc : toR t.c ∈ S)
    (hd : toR t.d ∈ S) : t.set ⊆ S := by
  intro x hx
  obtain ⟨p, q, r, s, hp, hq, hr, hs, h1, rfl⟩ := t.mem hx
  have := hS.sum_mem (t := Finset.univ) (w := ![p, q, r, s]) (z := ![toR t.a, toR t.b, toR t.c, toR t.d])
    (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_four, h1])
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_four] using this

lemma sum_vol {n : ℕ} (t : Fin n → Tet) (hd : Pairwise fun i j => Disjoint (t i).set (t j).set) (h0 : ∀ i, (t i).det ≠ 0) (N : ℤ)
    (hN : ∑ i, |(t i).det| = N) : ENNReal.ofReal (N / 6) ≤ volume (⋃ i, (t i).set) := by
  rw [measure_iUnion hd fun i => ((t i).isOpen (h0 i)).measurableSet, tsum_fintype]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => (t i).vol)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.sum_div, ← hN]
  push_cast
  rfl

/-! ### The two hulls -/

def entry (T : List (List (ℤ × ℤ × ℤ × ℤ))) (i j : ℕ) : ℤ × ℤ × ℤ × ℤ := (T.getD i []).getD j (0, 0, 0, 0)

/-- A triangulation of the hull of K24. -/
def t24 : Fin 8 → Tet :=
  ![⟨(0, 0, 3), (0, 1, 0), (1, 0, 4), (0, 0, 1)⟩,
    ⟨(0, 1, 0), (1, 0, 4), (0, 0, 1), (1, 0, 1)⟩,
    ⟨(0, 1, 0), (1, 0, 4), (1, 0, 1), (2, 1, 0)⟩,
    ⟨(0, 0, 3), (1, 0, 4), (0, 1, 0), (1, 2, 4)⟩,
    ⟨(0, 1, 0), (1, 0, 4), (2, 1, 0), (1, 2, 4)⟩,
    ⟨(0, 0, 3), (1, 2, 4), (0, 1, 0), (0, 1, 3)⟩,
    ⟨(0, 1, 0), (1, 2, 4), (2, 1, 0), (1, 2, 1)⟩,
    ⟨(1, 0, 4), (2, 1, 0), (1, 2, 4), (2, 1, 3)⟩]

def s24 : List (List (ℤ × ℤ × ℤ × ℤ)) :=
  [[(0, 0, 0, 0), (3, -1, -1, -1), (3, -1, -1, -1), (-1, 3, 1, 3), (0, 4, 1, 4), (-1, 3, 1, 3), (0, 1, 0, 1), (1, 0, 0, 1)],
    [(-3, 1, 1, 1), (0, 0, 0, 0), (1, 1, 0, 1), (-3, 1, 1, 1), (1, 1, 0, 1), (-3, 1, 1, 1), (0, 1, 0, 1), (1, 0, 0, 1)],
    [(-1, -1, 0, -1), (-1, -1, 0, -1), (0, 0, 0, 0), (-1, 3, 1, 3), (0, 4, 1, 4), (-1, 3, 1, 3), (0, 1, 0, 1), (0, 4, 1, 4)],
    [(1, -3, -1, -3), (1, -3, -1, -3), (1, -3, -1, -3), (0, 0, 0, 0), (4, 0, -1, 0), (-7, 3, 1, 3), (4, 0, -1, 0), (1, 0, 0, 1)],
    [(0, -4, -1, -4), (0, -4, -1, -4), (0, -4, -1, -4), (-4, 0, 1, 0), (0, 0, 0, 0), (-4, 0, 1, 0), (0, 4, -1, 4), (4, 0, 1, 8)],
    [(7, -3, -1, -3), (7, -3, -1, -3), (7, -3, -1, -3), (7, -3, -1, -3), (7, -3, -1, -3), (0, 0, 0, 0), (7, -3, -1, -3), (1, 0, 0, 1)],
    [(0, -1, 0, -1), (0, -1, 0, -1), (0, -1, 0, -1), (0, -4, 1, -4), (0, -4, 1, -4), (0, -4, 1, -4), (0, 0, 0, 0), (0, -4, 1, -4)],
    [(-1, 0, 0, -1), (-1, 0, 0, -1), (-4, 0, -1, -8), (-1, 0, 0, -1), (-4, 0, -1, -8), (-1, 0, 0, -1), (-4, 0, -1, -8), (0, 0, 0, 0)]]

/-- Simplices which fill the part of the box outside of the hull of K26. -/
def t26 : Fin 5 → Tet :=
  ![⟨(0, 1, 0), (0, 2, 1), (1, 2, 1), (0, 2, 0)⟩,
    ⟨(0, 1, 0), (1, 2, 1), (1, 1, 0), (0, 2, 0)⟩,
    ⟨(0, 2, 1), (0, 1, 3), (1, 2, 3), (0, 2, 3)⟩,
    ⟨(1, 2, 1), (1, 1, 0), (0, 2, 0), (1, 2, 0)⟩,
    ⟨(0, -1, 0), (1, 1, 0), (1, -1, 1), (1, -1, 0)⟩]

def s26 : List (List (ℤ × ℤ × ℤ × ℤ)) :=
  [[(0, 0, 0, 0), (1, 0, -1, 0), (0, 0, 1, 1), (1, 0, -1, 0), (0, -1, 0, -1)],
    [(-1, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 1), (1, 1, -1, 2), (0, -1, 0, -1)],
    [(0, 0, -1, -1), (0, 0, -1, -1), (0, 0, 0, 0), (0, 0, -1, -1), (0, -1, 0, -1)],
    [(-1, -1, 1, -2), (-1, -1, 1, -2), (0, 0, 1, 1), (0, 0, 0, 0), (0, -1, 0, -1)],
    [(0, 1, 0, 1), (0, 1, 0, 1), (0, 1, 0, 1), (0, 1, 0, 1), (0, 0, 0, 0)]]

def h26 : List (List (ℤ × ℤ × ℤ × ℤ)) := [[(0, -1, 1, -1)], [(0, -1, 1, -1)], [(2, -2, -1, -5)], [(-1, -1, 1, -2)], [(-2, 1, 2, -1)]]

lemma disj24 : Pairwise fun i j => Disjoint (t24 i).set (t24 j).set := by
  have h : ∀ i j, i ≠ j → (t24 i).below (entry s24 i j) ∧ (t24 j).above (entry s24 i j) := by decide +kernel
  exact fun i j hij => Tet.disjoint (h i j hij).1 (h i j hij).2

lemma disj26 : Pairwise fun i j => Disjoint (t26 i).set (t26 j).set := by
  have h : ∀ i j, i ≠ j → (t26 i).below (entry s26 i j) ∧ (t26 j).above (entry s26 i j) := by decide +kernel
  exact fun i j hij => Tet.disjoint (h i j hij).1 (h i j hij).2

lemma lower24 : ENNReal.ofReal 8 ≤ hullVolume K24 := by
  have h1 := sum_vol t24 disj24 (by decide +kernel) 48 (by decide +kernel)
  have h2 : ∀ i, (t24 i).a ∈ K24 ∧ (t24 i).b ∈ K24 ∧ (t24 i).c ∈ K24 ∧ (t24 i).d ∈ K24 := by decide +kernel
  have h3 : (⋃ i, (t24 i).set) ⊆ convexHull ℝ (toR '' {p | p ∈ K24}) := by
    refine iUnion_subset fun i => ?_
    obtain ⟨ha, hb, hc, hd⟩ := h2 i
    exact Tet.subset (convex_convexHull _ _) (subset_convexHull _ _ ⟨_, ha, rfl⟩) (subset_convexHull _ _ ⟨_, hb, rfl⟩)
      (subset_convexHull _ _ ⟨_, hc, rfl⟩) (subset_convexHull _ _ ⟨_, hd, rfl⟩)
  refine le_trans (le_of_eq ?_) (h1.trans (measure_mono h3))
  norm_num

lemma convex_ge (l : ℤ × ℤ × ℤ × ℤ) (c : ℝ) : Convex ℝ {x : Fin 3 → ℝ | c ≤ rdot l x} :=
  convex_halfSpace_ge (f := rdot l) ⟨fun x y => by simp [rdot]; ring, fun r x => by simp [rdot]; ring⟩ c

lemma toR_mem_box {p : Pt} (h : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 3) :
    toR p ∈ Icc (![0, -1, 0] : Fin 3 → ℝ) ![1, 2, 3] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> intro i <;> fin_cases i <;> simp [toR]
  · exact h1
  · exact_mod_cast h3
  · exact h5
  · exact_mod_cast h2
  · exact_mod_cast h4
  · exact_mod_cast h6

lemma upper26 : hullVolume K26 ≤ ENNReal.ofReal (47 / 6) := by
  have h1 := sum_vol t26 disj26 (by decide +kernel) 7 (by decide +kernel)
  have hbox : volume (Icc (![0, -1, 0] : Fin 3 → ℝ) ![1, 2, 3]) = ENNReal.ofReal 9 := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_three, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul (by norm_num [Matrix.cons_val_zero])]
    congr 1
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h2 : ∀ i, ∀ p ∈ [(t26 i).a, (t26 i).b, (t26 i).c, (t26 i).d],
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 3 := by decide +kernel
  have h3 : ∀ p ∈ K26, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 3 := by decide +kernel
  have h4 : ∀ i, (t26 i).below (entry h26 i 0) ∧ ∀ p ∈ K26, (entry h26 i 0).2.2.2 ≤ idot (entry h26 i 0) p := by decide +kernel
  have hconv : Convex ℝ (Icc (![0, -1, 0] : Fin 3 → ℝ) ![1, 2, 3]) := convex_Icc _ _
  have h5 : (⋃ i, (t26 i).set) ∪ convexHull ℝ (toR '' {p | p ∈ K26}) ⊆ Icc (![0, -1, 0] : Fin 3 → ℝ) ![1, 2, 3] := by
    refine union_subset (iUnion_subset fun i => ?_) (convexHull_min ?_ hconv)
    · exact Tet.subset hconv (toR_mem_box (h2 i _ (by simp))) (toR_mem_box (h2 i _ (by simp)))
        (toR_mem_box (h2 i _ (by simp))) (toR_mem_box (h2 i _ (by simp)))
    · rintro _ ⟨p, hp, rfl⟩
      exact toR_mem_box (h3 p hp)
  have h6 : Disjoint (⋃ i, (t26 i).set) (convexHull ℝ (toR '' {p | p ∈ K26})) := by
    rw [disjoint_iUnion_left]
    intro i
    refine Set.disjoint_left.2 fun x hx hy => absurd (Tet.lt_of_below (h4 i).1 hx) (not_lt.2 ?_)
    have : convexHull ℝ (toR '' {p | p ∈ K26}) ⊆ {x | ((entry h26 i 0).2.2.2 : ℝ) ≤ rdot (entry h26 i 0) x} := by
      refine convexHull_min ?_ (convex_ge _ _)
      rintro _ ⟨p, hp, rfl⟩
      change _ ≤ rdot _ (toR p)
      rw [rdot_toR]
      exact_mod_cast (h4 i).2 p hp
    exact this hy
  have h7 : MeasurableSet (⋃ i, (t26 i).set) :=
    MeasurableSet.iUnion fun i => ((t26 i).isOpen ((by decide +kernel : ∀ i, (t26 i).det ≠ 0) i)).measurableSet
  have h8 := measure_mono (μ := volume) h5
  rw [measure_union' h6 h7, hbox] at h8
  have h9 : ENNReal.ofReal ((7 : ℤ) / 6) + hullVolume K26 ≤ ENNReal.ofReal 9 := (add_le_add_left h1 _).trans h8
  have h10 := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h9
  rw [← ENNReal.ofReal_sub _ (by norm_num)] at h10
  refine h10.trans (le_of_eq ?_)
  norm_num

end OMA.P_arxiv_2111_08218

open OMA.S_arxiv_2111_08218 OMA.P_arxiv_2111_08218 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08218.main := by
  refine ⟨poly24, poly26, same, rfl, rfl, lower24, upper26, upper26.trans_lt (lt_of_lt_of_le ?_ lower24)⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num
