import OMAStatements.S_arxiv_2404_18535

namespace OMA.P_arxiv_2404_18535

open OMA.S_arxiv_2404_18535

theorem min_facts (x y : ℝ) : min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left _ _, min_le_right _ _, min_choice _ _⟩

theorem max_facts (x y : ℝ) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left _ _, le_max_right _ _, max_choice _ _⟩

/-- One period, with names for all the minima. -/
theorem core (a E D H e1 d1 h1 d2 h2 e2 M X Y : ℝ) (ha : 0 ≤ a) (hE : 0 ≤ E) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (he1 : e1 = min a E) (hd1 : d1 = min (a - e1) D) (hh1 : h1 = min (a - e1 - d1) H)
    (hd2 : d2 = min a D) (hh2 : h2 = min (a - d2) H) (he2 : e2 = min (a - d2 - h2) E)
    (hM : M = min a (E + D + H)) (hX : X = max (a - D - H) 0) (hY : Y = min X E) :
    e1 + d1 + h1 = M ∧ e2 + d2 + h2 = M ∧ e2 ≤ e1 ∧ d1 ≤ d2 ∧ h1 ≤ h2 ∧ e1 - e2 = e1 - Y ∧
      (e2 < e1 ↔ 0 < a ∧ 0 < E ∧ 0 < D + H ∧ a < E + D + H) := by
  obtain ⟨a1, b1, c1⟩ : e1 ≤ a ∧ e1 ≤ E ∧ (e1 = a ∨ e1 = E) := by rw [he1]; exact min_facts _ _
  obtain ⟨a2, b2, c2⟩ : d1 ≤ a - e1 ∧ d1 ≤ D ∧ (d1 = a - e1 ∨ d1 = D) := by rw [hd1]; exact min_facts _ _
  obtain ⟨a3, b3, c3⟩ : h1 ≤ a - e1 - d1 ∧ h1 ≤ H ∧ (h1 = a - e1 - d1 ∨ h1 = H) := by
    rw [hh1]; exact min_facts _ _
  obtain ⟨a4, b4, c4⟩ : d2 ≤ a ∧ d2 ≤ D ∧ (d2 = a ∨ d2 = D) := by rw [hd2]; exact min_facts _ _
  obtain ⟨a5, b5, c5⟩ : h2 ≤ a - d2 ∧ h2 ≤ H ∧ (h2 = a - d2 ∨ h2 = H) := by rw [hh2]; exact min_facts _ _
  obtain ⟨a6, b6, c6⟩ : e2 ≤ a - d2 - h2 ∧ e2 ≤ E ∧ (e2 = a - d2 - h2 ∨ e2 = E) := by
    rw [he2]; exact min_facts _ _
  obtain ⟨a7, b7, c7⟩ : M ≤ a ∧ M ≤ E + D + H ∧ (M = a ∨ M = E + D + H) := by rw [hM]; exact min_facts _ _
  obtain ⟨a8, b8, c8⟩ : a - D - H ≤ X ∧ 0 ≤ X ∧ (X = a - D - H ∨ X = 0) := by rw [hX]; exact max_facts _ _
  obtain ⟨a9, b9, c9⟩ : Y ≤ X ∧ Y ≤ E ∧ (Y = X ∨ Y = E) := by rw [hY]; exact min_facts _ _
  have g1 : e1 + d1 + h1 = M := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;> rcases c7 with c7 | c7 <;>
      linarith
  have g2 : e2 + d2 + h2 = M := by
    rcases c4 with c4 | c4 <;> rcases c5 with c5 | c5 <;> rcases c6 with c6 | c6 <;> rcases c7 with c7 | c7 <;>
      linarith
  have g3 : e2 = Y := by
    rcases c4 with c4 | c4 <;> rcases c5 with c5 | c5 <;> rcases c6 with c6 | c6 <;> rcases c8 with c8 | c8 <;>
      rcases c9 with c9 | c9 <;> linarith
  have g4 : e2 ≤ e1 := by
    rcases c1 with c1 | c1 <;> rcases c8 with c8 | c8 <;> rcases c9 with c9 | c9 <;> linarith
  have g5 : d1 ≤ d2 := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c4 with c4 | c4 <;> linarith
  have g6 : h1 ≤ h2 := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;> rcases c4 with c4 | c4 <;>
      rcases c5 with c5 | c5 <;> linarith
  refine ⟨g1, g2, g4, g5, g6, by rw [g3], ?_⟩
  rw [g3]
  constructor
  · intro hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases c1 with c1 | c1 <;> rcases c8 with c8 | c8 <;> rcases c9 with c9 | c9 <;> linarith
    · rcases c1 with c1 | c1 <;> rcases c8 with c8 | c8 <;> rcases c9 with c9 | c9 <;> linarith
    · rcases c1 with c1 | c1 <;> rcases c8 with c8 | c8 <;> rcases c9 with c9 | c9 <;> linarith
    · rcases c1 with c1 | c1 <;> rcases c8 with c8 | c8 <;> rcases c9 with c9 | c9 <;> linarith
  · rintro ⟨p1, p2, p3, p4⟩
    rcases c1 with c1 | c1 <;> rcases c8 with c8 | c8 <;> rcases c9 with c9 | c9 <;> linarith

theorem one_period (a E D H : ℝ) (ha : 0 ≤ a) (hE : 0 ≤ E) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    (mefFirst a E D H).total = min a (E + D + H) ∧
    (mefLast a E D H).total = min a (E + D + H) ∧
    (mefLast a E D H).mef ≤ (mefFirst a E D H).mef ∧
    (mefFirst a E D H).dem ≤ (mefLast a E D H).dem ∧
    (mefFirst a E D H).hyd ≤ (mefLast a E D H).hyd ∧
    (mefFirst a E D H).mef - (mefLast a E D H).mef = min a E - min (max (a - D - H) 0) E ∧
    ((mefLast a E D H).mef < (mefFirst a E D H).mef ↔ 0 < a ∧ 0 < E ∧ 0 < D + H ∧ a < E + D + H) :=
  core a E D H (min a E) (min (a - min a E) D) (min (a - min a E - min (a - min a E) D) H)
    (min a D) (min (a - min a D) H) (min (a - min a D - min (a - min a D) H) E)
    (min a (E + D + H)) (max (a - D - H) 0) (min (max (a - D - H) 0) E) ha hE hD hH rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem storage_succ (rule : ℝ → ℝ → ℝ → ℝ → Release) (K s0 : ℝ) (q E D H : ℕ → ℝ) (t : ℕ) :
    storage rule K s0 q E D H (t + 1) = min K (storage rule K s0 q E D H t + q t
      - (rule (storage rule K s0 q E D H t + q t) (E t) (D t) (H t)).total) := rfl

theorem same_storage (K s0 : ℝ) (q E D H : ℕ → ℝ) (hK : 0 ≤ K) (hs : 0 ≤ s0) (hq : ∀ t, 0 ≤ q t)
    (hE : ∀ t, 0 ≤ E t) (hD : ∀ t, 0 ≤ D t) (hH : ∀ t, 0 ≤ H t) (t : ℕ) :
    storage mefFirst K s0 q E D H t = storage mefLast K s0 q E D H t ∧ 0 ≤ storage mefFirst K s0 q E D H t := by
  induction t with
  | zero => exact ⟨rfl, hs⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have ha : 0 ≤ storage mefFirst K s0 q E D H k + q k := add_nonneg ih2 (hq k)
    obtain ⟨t1, t2, -⟩ := one_period _ (E k) (D k) (H k) ha (hE k) (hD k) (hH k)
    rw [storage_succ, storage_succ, ← ih1, t1, t2]
    exact ⟨rfl, le_min hK (sub_nonneg.2 (min_le_left _ _))⟩

end OMA.P_arxiv_2404_18535

open OMA.P_arxiv_2404_18535 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_18535.main := by
  exact ⟨one_period, same_storage⟩
