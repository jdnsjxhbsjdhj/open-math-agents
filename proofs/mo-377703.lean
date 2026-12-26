import OMAStatements.S_mo_377703

namespace OMA.P_mo_377703

open Set OMA.S_mo_377703

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Edge := Sym2 (Fin 4)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def points : Fin 4 → Plane :=
  ![point 0 0, point 20 0, point 1 7, point 1 (-7)]

abbrev ab : Edge := s(0, 1)
abbrev ac : Edge := s(0, 2)
abbrev ad : Edge := s(0, 3)
abbrev bc : Edge := s(1, 2)
abbrev bd : Edge := s(1, 3)
abbrev cd : Edge := s(2, 3)

def sides : Finset Edge := {ac, ad, bc, bd}
def diagAB : Finset Edge := insert ab sides
def diagCD : Finset Edge := insert cd sides
def tree : Finset Edge := {ab, ac, ad}

lemma points_injective : Function.Injective points := by
  intro a b h
  have h₀ := congrArg (fun p : Plane => p 0) h
  have h₁ := congrArg (fun p : Plane => p 1) h
  fin_cases a <;> fin_cases b <;> norm_num [points, point] at *

lemma det_of_collinear (a b c : Plane) (h : Collinear ℝ {a,b,c}) :
    (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hr, ht]
  simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma points_general : GeneralPosition points := by
  intro a b c hab hbc hac h
  have hdet := det_of_collinear _ _ _ h
  clear h
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [points, point] at *

lemma edge_cases (e : Edge) (h : ¬ e.IsDiag) :
    e = ab ∨ e = ac ∨ e = ad ∨ e = bc ∨ e = bd ∨ e = cd := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; exact h (by decide)) | decide

lemma length_ab : len points ab = 20 := by
  change dist (points 0) (points 1) = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (0 : ℝ) (20) ^ 2 + dist (0 : ℝ) (0) ^ 2) = _
  norm_num [Real.dist_eq]

lemma length_ac : len points ac = Real.sqrt 50 := by
  change dist (points 0) (points 2) = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (0 : ℝ) (1) ^ 2 + dist (0 : ℝ) (7) ^ 2) = _
  norm_num [Real.dist_eq]

lemma length_ad : len points ad = Real.sqrt 50 := by
  change dist (points 0) (points 3) = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (0 : ℝ) (1) ^ 2 + dist (0 : ℝ) (-7) ^ 2) = _
  norm_num [Real.dist_eq]

lemma length_bc : len points bc = Real.sqrt 410 := by
  change dist (points 1) (points 2) = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (20 : ℝ) (1) ^ 2 + dist (0 : ℝ) (7) ^ 2) = _
  norm_num [Real.dist_eq]

lemma length_bd : len points bd = Real.sqrt 410 := by
  change dist (points 1) (points 3) = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (20 : ℝ) (1) ^ 2 + dist (0 : ℝ) (-7) ^ 2) = _
  norm_num [Real.dist_eq]

lemma length_cd : len points cd = 14 := by
  change dist (points 2) (points 3) = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (1 : ℝ) (1) ^ 2 + dist (7 : ℝ) (-7) ^ 2) = _
  norm_num [Real.dist_eq]

lemma tree_spanning : IsSpanningTree tree := by
  have hdiag : ∀ e : Edge, e ∈ tree → ¬ e.IsDiag := by decide
  refine ⟨hdiag, by decide, ⟨?_⟩⟩
  let G := SimpleGraph.fromEdgeSet (tree : Set Edge)
  have hreach : ∀ v : Fin 4, G.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    all_goals
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.fromEdgeSet_adj]
      decide
  exact fun u v => (hreach u).symm.trans (hreach v)

lemma length_lower (e : Edge) (h : ¬ e.IsDiag) : Real.sqrt 50 ≤ len points e := by
  rcases edge_cases e h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [length_ab, length_ac, length_ad, length_bc, length_bd, length_cd]
  all_goals
    first
    | exact le_rfl
    | exact Real.sqrt_le_sqrt (by norm_num)
    | exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

lemma mst_ab (T : Finset Edge) (hT : IsMST points T) : ab ∈ T := by
  by_contra hab
  let G := SimpleGraph.fromEdgeSet (T : Set Edge)
  obtain ⟨p⟩ := hT.1.2.2 (1 : Fin 4) 0
  have ha : G.Adj 1 p.snd := SimpleGraph.Walk.adj_snd
    (SimpleGraph.Walk.not_nil_of_ne (by decide : (1 : Fin 4) ≠ 0))
  change (SimpleGraph.fromEdgeSet (T : Set Edge)).Adj 1 p.snd at ha
  rw [SimpleGraph.fromEdgeSet_adj] at ha
  obtain ⟨he, hne⟩ := ha
  change s(1, p.snd) ∈ T at he
  let e : Edge := s(1, p.snd)
  have hlong : e = bc ∨ e = bd := by
    change s(1, p.snd) = bc ∨ s(1, p.snd) = bd
    generalize hv : p.snd = v at he hne ⊢
    fin_cases v
    · change s((1 : Fin 4), 0) ∈ T at he
      rw [show s((1 : Fin 4), 0) = ab by decide] at he
      exact (hab he).elim
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heT : e ∈ T := he
  have hlength : len points e = Real.sqrt 410 := by
    rcases hlong with heq | heq
    · rw [heq, length_bc]
    · rw [heq, length_bd]
  have hcard : (T.erase e).card = 2 := by
    rw [Finset.card_erase_of_mem heT, hT.1.2.1]
  have hlow : 2 * Real.sqrt 50 ≤ weight points (T.erase e) := by
    unfold weight
    calc
      _ = ∑ _ ∈ T.erase e, Real.sqrt 50 := by simp [hcard, two_mul]
      _ ≤ _ := Finset.sum_le_sum fun f hf =>
        length_lower f (hT.1.1 _ (Finset.mem_of_mem_erase hf))
  have hsplit : weight points (T.erase e) + len points e = weight points T :=
    Finset.sum_erase_add _ _ heT
  have hweight : weight points tree = 20 + Real.sqrt 50 + Real.sqrt 50 := by
    have hac : ac ∉ ({ad} : Finset Edge) := by decide
    have hab' : ab ∉ ({ac, ad} : Finset Edge) := by decide
    simp [tree, Finset.sum_insert, hab', hac, weight, length_ab, length_ac, length_ad]
    ring
  have hmin := hT.2 tree tree_spanning
  rw [hweight] at hmin
  rw [hlength] at hsplit
  have hbound : Real.sqrt 410 ≤ 20 := by linarith
  have := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 20)).mp hbound
  norm_num at this

lemma coord_eq {p q : Plane} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

lemma segment_coords (a b : Fin 4) {z : Plane} (h : z ∈ segment ℝ (points a) (points b)) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = 1 ∧
      r * points a 0 + s * points b 0 = z 0 ∧
      r * points a 1 + s * points b 1 = z 1 := by
  obtain ⟨r, s, hr, hs, hrs, he⟩ := h
  refine ⟨r, s, hr, hs, hrs, ?_, ?_⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun p : Plane => p 0) he
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun p : Plane => p 1) he

set_option maxHeartbeats 4000000 in
lemma diag_noncross (diag : Edge) (hd : diag = ab ∨ diag = cd) :
    NonCrossing points (insert diag sides) := by
  intro a b c d ha hb hne z hz hz'
  obtain ⟨r, s, hr, hs, hrs, hx, hy⟩ := segment_coords a b hz
  obtain ⟨t, u, ht, hu, htu, hx', hy'⟩ := segment_coords c d hz'
  clear hz hz'
  rcases hd with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals
    first
    | (exfalso; exact (show ¬ _ by decide) ha)
    | (exfalso; exact (show ¬ _ by decide) hb)
    | (exfalso; exact hne (by decide))
    | skip
  all_goals
    norm_num [points, point] at hx hy hx' hy'
    first
    | (exfalso; linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy'])
    | refine ⟨0, ?_, ?_, coord_eq ?_ ?_⟩
      · decide
      · decide
      · change z 0 = 0
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
      · change z 1 = 0
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
    | refine ⟨1, ?_, ?_, coord_eq ?_ ?_⟩
      · decide
      · decide
      · change z 0 = 20
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
      · change z 1 = 0
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
    | refine ⟨2, ?_, ?_, coord_eq ?_ ?_⟩
      · decide
      · decide
      · change z 0 = 1
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
      · change z 1 = 7
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
    | refine ⟨3, ?_, ?_, coord_eq ?_ ?_⟩
      · decide
      · decide
      · change z 0 = 1
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']
      · change z 1 = -7
        linarith only [hr, hs, hrs, ht, hu, htu, hx, hy, hx', hy']

lemma diagonals_cross (E : Finset Edge) (hab : ab ∈ E) (hcd : cd ∈ E) :
    ¬ NonCrossing points E := by
  intro h
  have hz₁ : point 1 0 ∈ segment ℝ (points 0) (points 1) := by
    refine ⟨19/20, 1/20, by norm_num, by norm_num, by norm_num, coord_eq ?_ ?_⟩ <;>
      norm_num [points, point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hz₂ : point 1 0 ∈ segment ℝ (points 2) (points 3) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, coord_eq ?_ ?_⟩
    · change (1/2 : ℝ) * 1 + (1/2 : ℝ) * 1 = 1
      norm_num
    · change (1/2 : ℝ) * 7 + (1/2 : ℝ) * (-7) = 0
      norm_num
  obtain ⟨v, hv, hv', _⟩ := h 0 1 2 3 hab hcd (by decide) _ hz₁ hz₂
  rcases hv with rfl | rfl <;> rcases hv' with hv' | hv' <;> contradiction

lemma diagCD_triangulation : IsTriangulation points diagCD := by
  refine ⟨by decide, diag_noncross cd (Or.inr rfl), ?_⟩
  intro e hdiag he
  rcases edge_cases e hdiag with rfl | rfl | rfl | rfl | rfl | rfl
  · exact diagonals_cross _ (by simp) (Finset.mem_insert_of_mem (by decide))
  all_goals exact (he (by decide)).elim

lemma nc_subset {E F : Finset Edge} (h : E ⊆ F) (hs : NonCrossing points F) :
    NonCrossing points E := by
  intro a b c d ha hb
  exact hs a b c d (h ha) (h hb)

lemma mwt_no_ab (M : Finset Edge) (hM : IsMWT points M) : ab ∉ M := by
  intro hab
  have hcd : cd ∉ M := fun he => diagonals_cross M hab he hM.1.2.1
  have hsub : M ⊆ diagAB := by
    intro e he
    rcases edge_cases e (hM.1.1 e he) with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact (hcd he).elim
  have heq : M = diagAB := by
    apply Finset.Subset.antisymm hsub
    intro e he
    by_contra hem
    have hnc := nc_subset (Finset.insert_subset he hsub) (diag_noncross ab (Or.inl rfl))
    have hnd : ∀ f ∈ diagAB, ¬ (f : Edge).IsDiag := by decide
    exact hM.1.2.2 e (hnd e he) hem hnc
  have habs : ab ∉ sides := by decide
  have hcds : cd ∉ sides := by decide
  have hmin := hM.2 diagCD diagCD_triangulation
  rw [heq] at hmin
  simp only [diagAB, diagCD, weight, Finset.sum_insert habs, Finset.sum_insert hcds,
    length_ab, length_cd] at hmin
  linarith

end OMA.P_mo_377703

open OMA.P_mo_377703 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377703.main) := by
  intro h
  obtain ⟨T, M, hT, hM, hcard⟩ := h 4 (by decide) points points_injective points_general
  have heq : T ∩ M = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, hT.1.2.1])
  have hm : ab ∈ T ∩ M := by rw [heq]; exact mst_ab T hT
  exact mwt_no_ab M hM (Finset.mem_inter.mp hm).2
