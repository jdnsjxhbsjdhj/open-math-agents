import OMAStatements.S_mo_439222

open OMA.S_mo_439222

namespace OMA.P_mo_439222

private def pt3 (x y z : ℝ) : Pt 3 :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

@[simp] private lemma pt3_0 (x y z : ℝ) : pt3 x y z 0 = x := rfl
@[simp] private lemma pt3_1 (x y z : ℝ) : pt3 x y z 1 = y := rfl
@[simp] private lemma pt3_2 (x y z : ℝ) : pt3 x y z 2 = z := rfl

private def ball3 : Cylinder 3 where
  n := 3
  dim := le_rfl
  coord := Equiv.refl _
  rigid _ _ := rfl

private def w1 : Wall 3 where
  a := pt3 (-5) 0 0
  nz h := by
    have := congr_fun h 0
    simp at this
  b := (-1 : ℝ)

private def w2 : Wall 3 where
  a := pt3 5 0 0
  nz h := by
    have := congr_fun h 0
    simp at this
  b := (4 : ℝ)

private def w3 : Wall 3 where
  a := pt3 0 5 0
  nz h := by
    have := congr_fun h 1
    simp at this
  b := (4 : ℝ)

private def w4 : Wall 3 where
  a := pt3 20 5 0
  nz h := by
    have := congr_fun h 0
    simp at this
  b := (17 : ℝ)

private def d1 : Data 3 where
  cylinders := {ball3}
  walls := {w1, w2, w3, w4}
  finiteC := Set.finite_singleton _
  finiteW := by simp [Set.Finite.insert]

private lemma ball3_rad (x : Pt 3) :
    ball3.rad x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  simp [Cylinder.rad, ball3, Fin.sum_univ_three]

private lemma w1_eval (x : Pt 3) : w1.eval x = -5 * x 0 := by
  simp [Wall.eval, w1, Fin.sum_univ_three]

private lemma w2_eval (x : Pt 3) : w2.eval x = 5 * x 0 := by
  simp [Wall.eval, w2, Fin.sum_univ_three]

private lemma w3_eval (x : Pt 3) : w3.eval x = 5 * x 1 := by
  simp [Wall.eval, w3, Fin.sum_univ_three]

private lemma w4_eval (x : Pt 3) : w4.eval x = 20 * x 0 + 5 * x 1 := by
  simp [Wall.eval, w4, Fin.sum_univ_three]

private lemma mem_body_d1 {x : Pt 3} :
    x ∈ body d1 ↔
      (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 ∧
      (1 / 5 : ℝ) ≤ x 0 ∧ x 0 ≤ (4 / 5 : ℝ) ∧ x 1 ≤ (4 / 5 : ℝ) ∧
      4 * x 0 + x 1 ≤ (17 / 5 : ℝ) := by
  simp only [body, d1, Cylinder.body, Set.mem_setOf_eq, Set.mem_singleton_iff,
    Set.mem_insert_iff, forall_eq_or_imp, forall_eq, ball3_rad,
    w1_eval, w2_eval, w3_eval, w4_eval]
  simp only [ball3, w1, w2, w3, w4, Fin.not_lt_zero, not_le, Nat.lt_irrefl]
  constructor
  · rintro ⟨⟨hB, hle⟩, h1, h2, h3, h4⟩
    exact ⟨hB, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hB, h1, h2, h3, h4⟩
    refine ⟨⟨hB, fun i hi => absurd hi (not_le_of_gt i.isLt)⟩, by linarith, by linarith, by linarith, by linarith⟩

private lemma d1_bounded : bounded d1 := by
  intro x hx i
  rw [mem_body_d1] at hx
  have hsq : (x i) ^ 2 ≤ 1 := by
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private def SH : Set (Pt 3) := {x | (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 ∧ 0 ≤ x 0}
private def SW1 : Set (Pt 3) := {x | w1.eval x = w1.b}
private def SW2 : Set (Pt 3) := {x | w2.eval x = w2.b}
private def SW3 : Set (Pt 3) := {x | w3.eval x = w3.b}
private def SW4 : Set (Pt 3) := {x | w4.eval x = w4.b}

private lemma mem_SW1 {x : Pt 3} : x ∈ SW1 ↔ x 0 = 1 / 5 := by
  simp only [SW1, Set.mem_setOf_eq, w1_eval]; simp only [w1]; constructor <;> intro h <;> linarith

private lemma mem_SW2 {x : Pt 3} : x ∈ SW2 ↔ x 0 = 4 / 5 := by
  simp only [SW2, Set.mem_setOf_eq, w2_eval]; simp only [w2]; constructor <;> intro h <;> linarith

private lemma mem_SW3 {x : Pt 3} : x ∈ SW3 ↔ x 1 = 4 / 5 := by
  simp only [SW3, Set.mem_setOf_eq, w3_eval]; simp only [w3]; constructor <;> intro h <;> linarith

private lemma mem_SW4 {x : Pt 3} : x ∈ SW4 ↔ 4 * x 0 + x 1 = 17 / 5 := by
  simp only [SW4, Set.mem_setOf_eq, w4_eval]; simp only [w4]; constructor <;> intro h <;> linarith

private def FSH : Set (Pt 3) := {x | x ∈ body d1 ∧ x ∈ SH}
private def FU1 : Set (Pt 3) := {x | x ∈ body d1 ∧ x ∈ SW1 ∧ x ∈ SW3 ∧ x ∈ SH}
private def FE1 : Set (Pt 3) := {x | x ∈ body d1 ∧ x ∈ SW1 ∧ x ∈ SH}
private def FU2 : Set (Pt 3) := {x | x ∈ body d1 ∧ x ∈ SW2 ∧ x ∈ SW4 ∧ x ∈ SH}
private def FE2 : Set (Pt 3) := {x | x ∈ body d1 ∧ x ∈ SW2 ∧ x ∈ SH}

private def isU1 (x : Pt 3) : Prop := x 0 = 1 / 5 ∧ x 1 = 4 / 5 ∧ x 2 ^ 2 = 8 / 25
private def isE1 (x : Pt 3) : Prop := x 0 = 1 / 5 ∧ x 1 = 0 ∧ x 2 ^ 2 = 24 / 25
private def isU2 (x : Pt 3) : Prop := x 0 = 4 / 5 ∧ x 1 = 1 / 5 ∧ x 2 ^ 2 = 8 / 25
private def isE2 (x : Pt 3) : Prop := x 0 = 4 / 5 ∧ x 1 = 0 ∧ x 2 ^ 2 = 9 / 25
private def isH1 (x : Pt 3) : Prop := x 0 = 1 / 2 ∧ x 1 = 0 ∧ x 2 ^ 2 = 3 / 4

private lemma ex_U1 : ∃ x, isU1 x :=
  ⟨pt3 (1 / 5) (4 / 5) (Real.sqrt (8 / 25)), rfl, rfl, Real.sq_sqrt (by norm_num)⟩
private lemma ex_E1 : ∃ x, isE1 x :=
  ⟨pt3 (1 / 5) 0 (Real.sqrt (24 / 25)), rfl, rfl, Real.sq_sqrt (by norm_num)⟩
private lemma ex_U2 : ∃ x, isU2 x :=
  ⟨pt3 (4 / 5) (1 / 5) (Real.sqrt (8 / 25)), rfl, rfl, Real.sq_sqrt (by norm_num)⟩
private lemma ex_E2 : ∃ x, isE2 x :=
  ⟨pt3 (4 / 5) 0 (3 / 5), rfl, rfl, by norm_num⟩
private lemma ex_H1 : ∃ x, isH1 x :=
  ⟨pt3 (1 / 2) 0 (Real.sqrt (3 / 4)), rfl, rfl, Real.sq_sqrt (by norm_num)⟩

private lemma U1_mem {x : Pt 3} (hx : isU1 x) : x ∈ FU1 := by
  rcases hx with ⟨h0, h1, h2⟩
  refine ⟨mem_body_d1.mpr ?_, mem_SW1.mpr h0, mem_SW3.mpr h1, ?_⟩
  · refine ⟨by rw [h0, h1, h2]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by rw [h0, h1, h2]; norm_num, by linarith⟩

private lemma E1_mem {x : Pt 3} (hx : isE1 x) : x ∈ FE1 := by
  rcases hx with ⟨h0, h1, h2⟩
  refine ⟨mem_body_d1.mpr ?_, mem_SW1.mpr h0, ?_⟩
  · refine ⟨by rw [h0, h1, h2]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by rw [h0, h1, h2]; norm_num, by linarith⟩

private lemma U2_mem {x : Pt 3} (hx : isU2 x) : x ∈ FU2 := by
  rcases hx with ⟨h0, h1, h2⟩
  refine ⟨mem_body_d1.mpr ?_, mem_SW2.mpr h0, mem_SW4.mpr (by linarith), ?_⟩
  · refine ⟨by rw [h0, h1, h2]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by rw [h0, h1, h2]; norm_num, by linarith⟩

private lemma E2_mem {x : Pt 3} (hx : isE2 x) : x ∈ FE2 := by
  rcases hx with ⟨h0, h1, h2⟩
  refine ⟨mem_body_d1.mpr ?_, mem_SW2.mpr h0, ?_⟩
  · refine ⟨by rw [h0, h1, h2]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by rw [h0, h1, h2]; norm_num, by linarith⟩

private lemma H1_mem {x : Pt 3} (hx : isH1 x) : x ∈ FSH := by
  rcases hx with ⟨h0, h1, h2⟩
  refine ⟨mem_body_d1.mpr ?_, ?_⟩
  · refine ⟨by rw [h0, h1, h2]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by rw [h0, h1, h2]; norm_num, by linarith⟩

private lemma cut_SH : cut d1 SH := by
  left
  refine ⟨ball3, by simp [d1], 0, 1, Or.inl rfl, Or.inl ⟨by simp [ball3], ?_⟩⟩
  ext x
  simp only [Set.mem_setOf_eq, SH, ball3_rad]
  simp [ball3]

private lemma FSH_face : face d1 FSH := by
  rcases ex_U1 with ⟨p, hp⟩
  have hpm := U1_mem hp
  refine ⟨⟨p, hpm.1, hpm.2.2.2⟩, ?_, {SH}, ?_, ?_⟩
  · intro h
    have hq : pt3 (1 / 2) 0 0 ∈ body d1 := mem_body_d1.mpr (by simp; norm_num)
    rw [← h] at hq
    simp [FSH, SH] at hq
    norm_num at hq
  · intro S hS
    simp only [Set.mem_singleton_iff] at hS
    subst hS
    exact cut_SH
  · ext x; simp [FSH]

private lemma FU1_face : face d1 FU1 := by
  rcases ex_U1 with ⟨p, hp⟩
  refine ⟨⟨p, U1_mem hp⟩, ?_, {SW1, SW3, SH}, ?_, ?_⟩
  · intro h
    have hq : pt3 (1 / 2) 0 0 ∈ body d1 := mem_body_d1.mpr (by simp; norm_num)
    rw [← h] at hq
    have := mem_SW1.mp hq.2.1
    simp at this
  · intro S hS
    rcases hS with rfl | rfl | rfl
    · exact Or.inr ⟨w1, by simp [d1], rfl⟩
    · exact Or.inr ⟨w3, by simp [d1], rfl⟩
    · exact cut_SH
  · ext x; simp [FU1, and_assoc]

private lemma FE1_face : face d1 FE1 := by
  rcases ex_E1 with ⟨p, hp⟩
  refine ⟨⟨p, E1_mem hp⟩, ?_, {SW1, SH}, ?_, ?_⟩
  · intro h
    have hq : pt3 (1 / 2) 0 0 ∈ body d1 := mem_body_d1.mpr (by simp; norm_num)
    rw [← h] at hq
    have := mem_SW1.mp hq.2.1
    simp at this
  · intro S hS
    rcases hS with rfl | rfl
    · exact Or.inr ⟨w1, by simp [d1], rfl⟩
    · exact cut_SH
  · ext x; simp [FE1, and_assoc]

private lemma FU2_face : face d1 FU2 := by
  rcases ex_U2 with ⟨p, hp⟩
  refine ⟨⟨p, U2_mem hp⟩, ?_, {SW2, SW4, SH}, ?_, ?_⟩
  · intro h
    have hq : pt3 (1 / 2) 0 0 ∈ body d1 := mem_body_d1.mpr (by simp; norm_num)
    rw [← h] at hq
    have := mem_SW2.mp hq.2.1
    simp at this
    norm_num at this
  · intro S hS
    rcases hS with rfl | rfl | rfl
    · exact Or.inr ⟨w2, by simp [d1], rfl⟩
    · exact Or.inr ⟨w4, by simp [d1], rfl⟩
    · exact cut_SH
  · ext x; simp [FU2, and_assoc]

private lemma FE2_face : face d1 FE2 := by
  rcases ex_E2 with ⟨p, hp⟩
  refine ⟨⟨p, E2_mem hp⟩, ?_, {SW2, SH}, ?_, ?_⟩
  · intro h
    have hq : pt3 (1 / 2) 0 0 ∈ body d1 := mem_body_d1.mpr (by simp; norm_num)
    rw [← h] at hq
    have := mem_SW2.mp hq.2.1
    simp at this
    norm_num at this
  · intro S hS
    rcases hS with rfl | rfl
    · exact Or.inr ⟨w2, by simp [d1], rfl⟩
    · exact cut_SH
  · ext x; simp [FE2, and_assoc]

private lemma cut_d1_cases {S : Set (Pt 3)} (hS : cut d1 S) :
    (S ∩ body d1 = ∅) ∨ S = SH ∨ S = SW1 ∨ S = SW2 ∨ S = SW3 ∨ S = SW4 := by
  rcases hS with ⟨c, hc, hcut⟩ | ⟨w, hw, rfl⟩
  · simp [d1] at hc
    subst hc
    rcases hcut with ⟨i, s, hs, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
    · fin_cases i
      · rcases hs with rfl | rfl
        · right; left
          ext x
          simp only [Set.mem_setOf_eq, SH, ball3_rad]
          simp [ball3]
        · left
          ext x
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx hb
          rw [mem_body_d1] at hb
          simp [ball3] at hx
          linarith
      · left
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hb
        rw [mem_body_d1] at hb
        have h0 := hx.2.1 ⟨0, by decide⟩ (by decide)
        simp [ball3] at h0
        linarith
      · left
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hb
        rw [mem_body_d1] at hb
        have h0 := hx.2.1 ⟨0, by decide⟩ (by decide)
        simp [ball3] at h0
        linarith
    · simp [ball3] at hi
      omega
  · simp [d1] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; rfl

private def inC1 (F : Set (Pt 3)) : Prop := (∀ x, isU1 x → x ∈ F) ∧ F ≠ FSH
private def inC2 (F : Set (Pt 3)) : Prop := (∀ x, isU2 x → x ∈ F) ∧ F ≠ FSH

private lemma FU1_inC1 : inC1 FU1 := by
  refine ⟨fun _ hx => U1_mem hx, ?_⟩
  intro h
  rcases ex_H1 with ⟨p, hp⟩
  have hpm := H1_mem hp
  rw [← h] at hpm
  have h1 := mem_SW1.mp hpm.2.1
  linarith [hp.1]

private lemma FE1_inC1 : inC1 FE1 := by
  refine ⟨fun _ hx => let hm := U1_mem hx; ⟨hm.1, hm.2.1, hm.2.2.2⟩, ?_⟩
  intro h
  rcases ex_H1 with ⟨p, hp⟩
  have hpm := H1_mem hp
  rw [← h] at hpm
  have h1 := mem_SW1.mp hpm.2.1
  linarith [hp.1]

private lemma FE1_ne_FU1 : FE1 ≠ FU1 := by
  intro h
  rcases ex_E1 with ⟨p, hp⟩
  have hpm := E1_mem hp
  rw [h] at hpm
  have h3 := mem_SW3.mp hpm.2.2.1
  linarith [hp.2.1]

private lemma FU2_inC2 : inC2 FU2 := by
  refine ⟨fun _ hx => U2_mem hx, ?_⟩
  intro h
  rcases ex_H1 with ⟨p, hp⟩
  have hpm := H1_mem hp
  rw [← h] at hpm
  have h2 := mem_SW2.mp hpm.2.1
  linarith [hp.1]

private lemma FE2_inC2 : inC2 FE2 := by
  refine ⟨fun _ hx => let hm := U2_mem hx; ⟨hm.1, hm.2.1, hm.2.2.2⟩, ?_⟩
  intro h
  rcases ex_H1 with ⟨p, hp⟩
  have hpm := H1_mem hp
  rw [← h] at hpm
  have h2 := mem_SW2.mp hpm.2.1
  linarith [hp.1]

private lemma FE2_ne_FU2 : FE2 ≠ FU2 := by
  intro h
  rcases ex_E2 with ⟨p, hp⟩
  have hpm := E2_mem hp
  rw [h] at hpm
  have h4 := mem_SW4.mp hpm.2.2.1
  linarith [hp.1, hp.2.1]

private lemma face_d1_classify {F : Set (Pt 3)} (hF : face d1 F) :
    F = FSH ∨ inC1 F ∨ inC2 F := by
  rcases hF with ⟨⟨x0, hx0⟩, hne, T, hT, rfl⟩
  have hx0b : x0 ∈ body d1 := hx0.1
  have hT_sub : ∀ S ∈ T, S = SH ∨ S = SW1 ∨ S = SW2 ∨ S = SW3 ∨ S = SW4 := by
    intro S hST
    rcases cut_d1_cases (hT S hST) with hemp | hrest
    · exfalso
      have : x0 ∈ S ∩ body d1 := ⟨hx0.2 S hST, hx0b⟩
      rw [hemp] at this
      exact this
    · exact hrest
  have hnot12 : ¬ (SW1 ∈ T ∧ SW2 ∈ T) := by
    rintro ⟨h1, h2⟩
    have e1 := mem_SW1.mp (hx0.2 SW1 h1)
    have e2 := mem_SW2.mp (hx0.2 SW2 h2)
    linarith
  have hnot14 : ¬ (SW1 ∈ T ∧ SW4 ∈ T) := by
    rintro ⟨h1, h4⟩
    have e1 := mem_SW1.mp (hx0.2 SW1 h1)
    have e4 := mem_SW4.mp (hx0.2 SW4 h4)
    have hb := mem_body_d1.mp hx0b
    linarith
  have hnot23 : ¬ (SW2 ∈ T ∧ SW3 ∈ T) := by
    rintro ⟨h2, h3⟩
    have e2 := mem_SW2.mp (hx0.2 SW2 h2)
    have e3 := mem_SW3.mp (hx0.2 SW3 h3)
    have hb := mem_body_d1.mp hx0b
    nlinarith [sq_nonneg (x0 2)]
  have hnot34 : ¬ (SW3 ∈ T ∧ SW4 ∈ T) := by
    rintro ⟨h3, h4⟩
    have e3 := mem_SW3.mp (hx0.2 SW3 h3)
    have e4 := mem_SW4.mp (hx0.2 SW4 h4)
    have hb := mem_body_d1.mp hx0b
    nlinarith [sq_nonneg (x0 2)]
  by_cases hW13 : SW1 ∈ T ∨ SW3 ∈ T
  · right; left
    refine ⟨fun p hpU1 => ?_, ?_⟩
    · have hpm := U1_mem hpU1
      refine ⟨hpm.1, fun S hST => ?_⟩
      rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
      · exact hpm.2.2.2
      · exact hpm.2.1
      · rcases hW13 with h1 | h3
        · exact False.elim (hnot12 ⟨h1, hST⟩)
        · exact False.elim (hnot23 ⟨hST, h3⟩)
      · exact hpm.2.2.1
      · rcases hW13 with h1 | h3
        · exact False.elim (hnot14 ⟨h1, hST⟩)
        · exact False.elim (hnot34 ⟨h3, hST⟩)
    · intro heq
      rcases ex_H1 with ⟨p, hp⟩
      have hpm := H1_mem hp
      rw [← heq] at hpm
      rcases hW13 with h1 | h3
      · have := mem_SW1.mp (hpm.2 SW1 h1); linarith [hp.1]
      · have := mem_SW3.mp (hpm.2 SW3 h3); linarith [hp.2.1]
  · by_cases hW24 : SW2 ∈ T ∨ SW4 ∈ T
    · right; right
      refine ⟨fun p hpU2 => ?_, ?_⟩
      · have hpm := U2_mem hpU2
        refine ⟨hpm.1, fun S hST => ?_⟩
        rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
        · exact hpm.2.2.2
        · exact False.elim (hW13 (Or.inl hST))
        · exact hpm.2.1
        · exact False.elim (hW13 (Or.inr hST))
        · exact hpm.2.2.1
      · intro heq
        rcases ex_H1 with ⟨p, hp⟩
        have hpm := H1_mem hp
        rw [← heq] at hpm
        rcases hW24 with h2 | h4
        · have := mem_SW2.mp (hpm.2 SW2 h2); linarith [hp.1]
        · have := mem_SW4.mp (hpm.2 SW4 h4); linarith [hp.1, hp.2.1]
    · left
      by_cases hSH : SH ∈ T
      · ext x
        simp only [FSH, Set.mem_setOf_eq]
        constructor
        · intro hx; exact ⟨hx.1, hx.2 SH hSH⟩
        · intro hx
          refine ⟨hx.1, fun S hST => ?_⟩
          rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
          · exact hx.2
          · exact False.elim (hW13 (Or.inl hST))
          · exact False.elim (hW24 (Or.inl hST))
          · exact False.elim (hW13 (Or.inr hST))
          · exact False.elim (hW24 (Or.inr hST))
      · exfalso
        apply hne
        ext x
        simp only [Set.mem_setOf_eq]
        constructor
        · exact fun hx => hx.1
        · intro hx
          refine ⟨hx, fun S hST => ?_⟩
          rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hSH hST)
          · exact False.elim (hW13 (Or.inl hST))
          · exact False.elim (hW24 (Or.inl hST))
          · exact False.elim (hW13 (Or.inr hST))
          · exact False.elim (hW24 (Or.inr hST))

private lemma inC1_props {F : Set (Pt 3)} (hF : face d1 F) (hC1 : inC1 F) :
    (∀ x, isU2 x → x ∉ F) ∧ FU1 ⊆ F := by
  rcases hF with ⟨_, hne, T, hT, rfl⟩
  rcases ex_U1 with ⟨p1, hp1⟩
  have hp1F := hC1.1 p1 hp1
  have hp1m := U1_mem hp1
  have hT_sub : ∀ S ∈ T, S = SH ∨ S = SW1 ∨ S = SW2 ∨ S = SW3 ∨ S = SW4 := by
    intro S hST
    rcases cut_d1_cases (hT S hST) with hemp | hrest
    · exfalso
      have : p1 ∈ S ∩ body d1 := ⟨hp1F.2 S hST, hp1m.1⟩
      rw [hemp] at this; exact this
    · exact hrest
  have h24 : SW2 ∉ T ∧ SW4 ∉ T := by
    constructor <;> intro hS
    · have := mem_SW2.mp (hp1F.2 SW2 hS); linarith [hp1.1]
    · have := mem_SW4.mp (hp1F.2 SW4 hS); linarith [hp1.1, hp1.2.1]
  have h13 : SW1 ∈ T ∨ SW3 ∈ T := by
    by_contra hnone
    by_cases hSH : SH ∈ T
    · apply hC1.2
      ext x; simp only [FSH, Set.mem_setOf_eq]
      refine ⟨fun hx => ⟨hx.1, hx.2 SH hSH⟩, fun hx => ⟨hx.1, fun S hST => ?_⟩⟩
      rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
      · exact hx.2
      · exact False.elim (hnone (Or.inl hST))
      · exact False.elim (h24.1 hST)
      · exact False.elim (hnone (Or.inr hST))
      · exact False.elim (h24.2 hST)
    · apply hne
      ext x; simp only [Set.mem_setOf_eq]
      refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun S hST => ?_⟩⟩
      rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hSH hST)
      · exact False.elim (hnone (Or.inl hST))
      · exact False.elim (h24.1 hST)
      · exact False.elim (hnone (Or.inr hST))
      · exact False.elim (h24.2 hST)
  refine ⟨?_, ?_⟩
  · intro p2 hp2 hp2F
    rcases h13 with h1 | h3
    · have := mem_SW1.mp (hp2F.2 SW1 h1); linarith [hp2.1]
    · have := mem_SW3.mp (hp2F.2 SW3 h3); linarith [hp2.2.1]
  · intro x hx
    refine ⟨hx.1, fun S hST => ?_⟩
    rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
    · exact hx.2.2.2
    · exact hx.2.1
    · exact False.elim (h24.1 hST)
    · exact hx.2.2.1
    · exact False.elim (h24.2 hST)

private lemma inC2_props {F : Set (Pt 3)} (hF : face d1 F) (hC2 : inC2 F) :
    (∀ x, isU1 x → x ∉ F) ∧ FU2 ⊆ F := by
  rcases hF with ⟨_, hne, T, hT, rfl⟩
  rcases ex_U2 with ⟨p2, hp2⟩
  have hp2F := hC2.1 p2 hp2
  have hp2m := U2_mem hp2
  have hT_sub : ∀ S ∈ T, S = SH ∨ S = SW1 ∨ S = SW2 ∨ S = SW3 ∨ S = SW4 := by
    intro S hST
    rcases cut_d1_cases (hT S hST) with hemp | hrest
    · exfalso
      have : p2 ∈ S ∩ body d1 := ⟨hp2F.2 S hST, hp2m.1⟩
      rw [hemp] at this; exact this
    · exact hrest
  have h13 : SW1 ∉ T ∧ SW3 ∉ T := by
    constructor <;> intro hS
    · have := mem_SW1.mp (hp2F.2 SW1 hS); linarith [hp2.1]
    · have := mem_SW3.mp (hp2F.2 SW3 hS); linarith [hp2.2.1]
  have h24 : SW2 ∈ T ∨ SW4 ∈ T := by
    by_contra hnone
    by_cases hSH : SH ∈ T
    · apply hC2.2
      ext x; simp only [FSH, Set.mem_setOf_eq]
      refine ⟨fun hx => ⟨hx.1, hx.2 SH hSH⟩, fun hx => ⟨hx.1, fun S hST => ?_⟩⟩
      rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
      · exact hx.2
      · exact False.elim (h13.1 hST)
      · exact False.elim (hnone (Or.inl hST))
      · exact False.elim (h13.2 hST)
      · exact False.elim (hnone (Or.inr hST))
    · apply hne
      ext x; simp only [Set.mem_setOf_eq]
      refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun S hST => ?_⟩⟩
      rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hSH hST)
      · exact False.elim (h13.1 hST)
      · exact False.elim (hnone (Or.inl hST))
      · exact False.elim (h13.2 hST)
      · exact False.elim (hnone (Or.inr hST))
  refine ⟨?_, ?_⟩
  · intro p1 hp1 hp1F
    rcases h24 with h2 | h4
    · have := mem_SW2.mp (hp1F.2 SW2 h2); linarith [hp1.1]
    · have := mem_SW4.mp (hp1F.2 SW4 h4); linarith [hp1.1, hp1.2.1]
  · intro x hx
    refine ⟨hx.1, fun S hST => ?_⟩
    rcases hT_sub S hST with rfl | rfl | rfl | rfl | rfl
    · exact hx.2.2.2
    · exact False.elim (h13.1 hST)
    · exact hx.2.1
    · exact False.elim (h13.2 hST)
    · exact hx.2.2.1

private lemma inC1_inC2_incomp {F G : Set (Pt 3)} (hF : face d1 F) (hG : face d1 G)
    (h1 : inC1 F) (h2 : inC2 G) : ¬ (F ⊆ G ∨ G ⊆ F) := by
  rintro (hFG | hGF)
  · rcases ex_U1 with ⟨p1, hp1⟩
    exact (inC2_props hG h2).1 p1 hp1 (hFG (h1.1 p1 hp1))
  · rcases ex_U2 with ⟨p2, hp2⟩
    exact (inC1_props hF h1).1 p2 hp2 (hGF (h2.1 p2 hp2))

private lemma FU1_sub_FSH : FU1 ⊆ FSH := fun _ hx => ⟨hx.1, hx.2.2.2⟩
private lemma FU1_sub_FE1 : FU1 ⊆ FE1 := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩
private lemma FE1_sub_FSH : FE1 ⊆ FSH := fun _ hx => ⟨hx.1, hx.2.2⟩
private lemma FU2_sub_FSH : FU2 ⊆ FSH := fun _ hx => ⟨hx.1, hx.2.2.2⟩
private lemma FU2_sub_FE2 : FU2 ⊆ FE2 := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩
private lemma FE2_sub_FSH : FE2 ⊆ FSH := fun _ hx => ⟨hx.1, hx.2.2⟩

private lemma maxFlag_C1_C2 {C : ChainSet 3} (hC : maximalFlag (face d1) C) :
    (∃ F ∈ C, inC1 F) ∨ (∃ F ∈ C, inC2 F) := by
  by_contra hnone
  push_neg at hnone
  have hsubFSH : ∀ G ∈ C, G = FSH := by
    intro G hGC
    rcases face_d1_classify (hC.1.1 G hGC) with rfl | h1 | h2
    · rfl
    · exact False.elim (hnone.1 G hGC h1)
    · exact False.elim (hnone.2 G hGC h2)
  have hflag : flag (face d1) (insert FU1 C) := by
    refine ⟨?_, ?_⟩
    · intro F hF
      rcases Set.mem_insert_iff.mp hF with rfl | hFC
      · exact FU1_face
      · exact hC.1.1 F hFC
    · intro F hF G hG
      rcases Set.mem_insert_iff.mp hF with rfl | hFC <;>
        rcases Set.mem_insert_iff.mp hG with rfl | hGC
      · exact Or.inl Set.Subset.rfl
      · rw [hsubFSH G hGC]; exact Or.inl FU1_sub_FSH
      · rw [hsubFSH F hFC]; exact Or.inr FU1_sub_FSH
      · exact hC.1.2 F hFC G hGC
  have hmem : FU1 ∈ C := hC.2 (insert FU1 C) hflag (Set.subset_insert FU1 C) (Set.mem_insert FU1 C)
  exact hnone.1 FU1 hmem FU1_inC1

private lemma maxFlag_C1_two {C : ChainSet 3} (hC : maximalFlag (face d1) C)
    (h1 : ∃ F ∈ C, inC1 F) :
    ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ inC1 A ∧ inC1 B := by
  have hno2 : ∀ G ∈ C, ¬ inC2 G := by
    rcases h1 with ⟨F, hFC, hF1⟩
    intro G hGC hG2
    exact inC1_inC2_incomp (hC.1.1 F hFC) (hC.1.1 G hGC) hF1 hG2 (hC.1.2 F hFC G hGC)
  have hFU1_sub : ∀ G ∈ C, FU1 ⊆ G := by
    intro G hGC
    rcases face_d1_classify (hC.1.1 G hGC) with rfl | hG1 | hG2
    · exact FU1_sub_FSH
    · exact (inC1_props (hC.1.1 G hGC) hG1).2
    · exact False.elim (hno2 G hGC hG2)
  have hFU1_mem : FU1 ∈ C := by
    have hfl : flag (face d1) (insert FU1 C) := by
      refine ⟨?_, ?_⟩
      · intro F hF; rcases Set.mem_insert_iff.mp hF with rfl | hFC
        · exact FU1_face
        · exact hC.1.1 F hFC
      · intro F hF G hG
        rcases Set.mem_insert_iff.mp hF with rfl | hFC <;>
          rcases Set.mem_insert_iff.mp hG with rfl | hGC
        · exact Or.inl Set.Subset.rfl
        · exact Or.inl (hFU1_sub G hGC)
        · exact Or.inr (hFU1_sub F hFC)
        · exact hC.1.2 F hFC G hGC
    exact hC.2 (insert FU1 C) hfl (Set.subset_insert FU1 C) (Set.mem_insert FU1 C)
  by_cases hother : ∃ B ∈ C, B ≠ FU1 ∧ inC1 B
  · rcases hother with ⟨B, hBC, hne, hB1⟩
    exact ⟨FU1, hFU1_mem, B, hBC, hne.symm, FU1_inC1, hB1⟩
  · exfalso
    push_neg at hother
    have hsub : ∀ G ∈ C, G = FU1 ∨ G = FSH := by
      intro G hGC
      rcases face_d1_classify (hC.1.1 G hGC) with rfl | hG1 | hG2
      · exact Or.inr rfl
      · by_contra hne
        exact hother G hGC (by tauto) hG1
      · exact False.elim (hno2 G hGC hG2)
    have hfl : flag (face d1) (insert FE1 C) := by
      refine ⟨?_, ?_⟩
      · intro F hF; rcases Set.mem_insert_iff.mp hF with rfl | hFC
        · exact FE1_face
        · exact hC.1.1 F hFC
      · intro F hF G hG
        rcases Set.mem_insert_iff.mp hF with rfl | hFC <;>
          rcases Set.mem_insert_iff.mp hG with rfl | hGC
        · exact Or.inl Set.Subset.rfl
        · rcases hsub G hGC with rfl | rfl
          · exact Or.inr FU1_sub_FE1
          · exact Or.inl FE1_sub_FSH
        · rcases hsub F hFC with rfl | rfl
          · exact Or.inl FU1_sub_FE1
          · exact Or.inr FE1_sub_FSH
        · exact hC.1.2 F hFC G hGC
    have hFE1_mem : FE1 ∈ C := hC.2 (insert FE1 C) hfl (Set.subset_insert FE1 C) (Set.mem_insert FE1 C)
    exact hother FE1 hFE1_mem FE1_ne_FU1 FE1_inC1

private lemma maxFlag_C2_two {C : ChainSet 3} (hC : maximalFlag (face d1) C)
    (h2 : ∃ F ∈ C, inC2 F) :
    ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ inC2 A ∧ inC2 B := by
  have hno1 : ∀ G ∈ C, ¬ inC1 G := by
    rcases h2 with ⟨F, hFC, hF2⟩
    intro G hGC hG1
    exact inC1_inC2_incomp (hC.1.1 G hGC) (hC.1.1 F hFC) hG1 hF2 (hC.1.2 G hGC F hFC)
  have hFU2_sub : ∀ G ∈ C, FU2 ⊆ G := by
    intro G hGC
    rcases face_d1_classify (hC.1.1 G hGC) with rfl | hG1 | hG2
    · exact FU2_sub_FSH
    · exact False.elim (hno1 G hGC hG1)
    · exact (inC2_props (hC.1.1 G hGC) hG2).2
  have hFU2_mem : FU2 ∈ C := by
    have hfl : flag (face d1) (insert FU2 C) := by
      refine ⟨?_, ?_⟩
      · intro F hF; rcases Set.mem_insert_iff.mp hF with rfl | hFC
        · exact FU2_face
        · exact hC.1.1 F hFC
      · intro F hF G hG
        rcases Set.mem_insert_iff.mp hF with rfl | hFC <;>
          rcases Set.mem_insert_iff.mp hG with rfl | hGC
        · exact Or.inl Set.Subset.rfl
        · exact Or.inl (hFU2_sub G hGC)
        · exact Or.inr (hFU2_sub F hFC)
        · exact hC.1.2 F hFC G hGC
    exact hC.2 (insert FU2 C) hfl (Set.subset_insert FU2 C) (Set.mem_insert FU2 C)
  by_cases hother : ∃ B ∈ C, B ≠ FU2 ∧ inC2 B
  · rcases hother with ⟨B, hBC, hne, hB2⟩
    exact ⟨FU2, hFU2_mem, B, hBC, hne.symm, FU2_inC2, hB2⟩
  · exfalso
    push_neg at hother
    have hsub : ∀ G ∈ C, G = FU2 ∨ G = FSH := by
      intro G hGC
      rcases face_d1_classify (hC.1.1 G hGC) with rfl | hG1 | hG2
      · exact Or.inr rfl
      · exact False.elim (hno1 G hGC hG1)
      · by_contra hne
        exact hother G hGC (by tauto) hG2
    have hfl : flag (face d1) (insert FE2 C) := by
      refine ⟨?_, ?_⟩
      · intro F hF; rcases Set.mem_insert_iff.mp hF with rfl | hFC
        · exact FE2_face
        · exact hC.1.1 F hFC
      · intro F hF G hG
        rcases Set.mem_insert_iff.mp hF with rfl | hFC <;>
          rcases Set.mem_insert_iff.mp hG with rfl | hGC
        · exact Or.inl Set.Subset.rfl
        · rcases hsub G hGC with rfl | rfl
          · exact Or.inr FU2_sub_FE2
          · exact Or.inl FE2_sub_FSH
        · rcases hsub F hFC with rfl | rfl
          · exact Or.inl FU2_sub_FE2
          · exact Or.inr FE2_sub_FSH
        · exact hC.1.2 F hFC G hGC
    have hFE2_mem : FE2 ∈ C := hC.2 (insert FE2 C) hfl (Set.subset_insert FE2 C) (Set.mem_insert FE2 C)
    exact hother FE2 hFE2_mem FE2_ne_FU2 FE2_inC2

private lemma d1_not_shellable : ¬ shellable (face d1) := by
  rintro ⟨k, L, hinj, hmax, hcov, hstep⟩
  have hfl1 : flag (face d1) {FU1} := by
    refine ⟨?_, ?_⟩
    · intro F hF; rw [Set.mem_singleton_iff.mp hF]; exact FU1_face
    · intro F hF G hG; rw [Set.mem_singleton_iff.mp hF, Set.mem_singleton_iff.mp hG]; exact Or.inl Set.Subset.rfl
  have hfl2 : flag (face d1) {FU2} := by
    refine ⟨?_, ?_⟩
    · intro F hF; rw [Set.mem_singleton_iff.mp hF]; exact FU2_face
    · intro F hF G hG; rw [Set.mem_singleton_iff.mp hF, Set.mem_singleton_iff.mp hG]; exact Or.inl Set.Subset.rfl
  rcases hcov {FU1} hfl1 with ⟨i1, hi1⟩
  rcases hcov {FU2} hfl2 with ⟨i2, hi2⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hk => by subst hk; exact i1.elim0)
  let i0 : Fin k := ⟨0, hkpos⟩
  have hnotboth : ∀ i, ¬ ((∃ F ∈ L i, inC1 F) ∧ (∃ F ∈ L i, inC2 F)) := by
    rintro i ⟨⟨F, hFL, hF1⟩, ⟨G, hGL, hG2⟩⟩
    exact inC1_inC2_incomp ((hmax i).1.1 F hFL) ((hmax i).1.1 G hGL) hF1 hG2 ((hmax i).1.2 F hFL G hGL)
  rcases maxFlag_C1_C2 (hmax i0) with h0C1 | h0C2
  · have hex2 : ∃ j : ℕ, ∃ hj : j < k, ∃ F ∈ L ⟨j, hj⟩, inC2 F :=
      ⟨i2.1, i2.2, FU2, hi2 (Set.mem_singleton _), FU2_inC2⟩
    classical
    let j0 := Nat.find hex2
    have hj0_spec := Nat.find_spec hex2
    rcases hj0_spec with ⟨hj0_lt, hC2j0⟩
    have hj0_pos : 0 < j0 := by
      by_contra hle
      have hj0_zero : j0 = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
      have h0eq : (⟨j0, hj0_lt⟩ : Fin k) = i0 := Fin.ext hj0_zero
      rw [h0eq] at hC2j0
      exact hnotboth i0 ⟨h0C1, hC2j0⟩
    have h0_lt : i0 < ⟨j0, hj0_lt⟩ := hj0_pos
    rcases hstep i0 ⟨j0, hj0_lt⟩ h0_lt with ⟨r, hr_lt, F, _, _, hdiff⟩
    have hr_not2 : ¬ (∃ G ∈ L r, inC2 G) := by
      intro hC2r
      have hle : j0 ≤ r.1 := Nat.find_min' hex2 ⟨r.2, hC2r⟩
      exact (not_le_of_gt hr_lt) hle
    rcases maxFlag_C2_two (hmax ⟨j0, hj0_lt⟩) hC2j0 with ⟨A, hAL, B, hBL, hAB, hA2, hB2⟩
    have hAnr : A ∉ L r := fun h => hr_not2 ⟨A, h, hA2⟩
    have hBnr : B ∉ L r := fun h => hr_not2 ⟨B, h, hB2⟩
    have hAF : A = F := by
      have : A ∈ L ⟨j0, hj0_lt⟩ \ L r := ⟨hAL, hAnr⟩
      rw [hdiff] at this
      exact Set.mem_singleton_iff.mp this
    have hBF : B = F := by
      have : B ∈ L ⟨j0, hj0_lt⟩ \ L r := ⟨hBL, hBnr⟩
      rw [hdiff] at this
      exact Set.mem_singleton_iff.mp this
    exact hAB (hAF.trans hBF.symm)
  · have hex1 : ∃ j : ℕ, ∃ hj : j < k, ∃ F ∈ L ⟨j, hj⟩, inC1 F :=
      ⟨i1.1, i1.2, FU1, hi1 (Set.mem_singleton _), FU1_inC1⟩
    classical
    let j0 := Nat.find hex1
    have hj0_spec := Nat.find_spec hex1
    rcases hj0_spec with ⟨hj0_lt, hC1j0⟩
    have hj0_pos : 0 < j0 := by
      by_contra hle
      have hj0_zero : j0 = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
      have h0eq : (⟨j0, hj0_lt⟩ : Fin k) = i0 := Fin.ext hj0_zero
      rw [h0eq] at hC1j0
      exact hnotboth i0 ⟨hC1j0, h0C2⟩
    have h0_lt : i0 < ⟨j0, hj0_lt⟩ := hj0_pos
    rcases hstep i0 ⟨j0, hj0_lt⟩ h0_lt with ⟨r, hr_lt, F, _, _, hdiff⟩
    have hr_not1 : ¬ (∃ G ∈ L r, inC1 G) := by
      intro hC1r
      have hle : j0 ≤ r.1 := Nat.find_min' hex1 ⟨r.2, hC1r⟩
      exact (not_le_of_gt hr_lt) hle
    rcases maxFlag_C1_two (hmax ⟨j0, hj0_lt⟩) hC1j0 with ⟨A, hAL, B, hBL, hAB, hA1, hB1⟩
    have hAnr : A ∉ L r := fun h => hr_not1 ⟨A, h, hA1⟩
    have hBnr : B ∉ L r := fun h => hr_not1 ⟨B, h, hB1⟩
    have hAF : A = F := by
      have : A ∈ L ⟨j0, hj0_lt⟩ \ L r := ⟨hAL, hAnr⟩
      rw [hdiff] at this
      exact Set.mem_singleton_iff.mp this
    have hBF : B = F := by
      have : B ∈ L ⟨j0, hj0_lt⟩ \ L r := ⟨hBL, hBnr⟩
      rw [hdiff] at this
      exact Set.mem_singleton_iff.mp this
    exact hAB (hAF.trans hBF.symm)

private def d0 : Data 0 where
  cylinders := ∅
  walls := ∅
  finiteC := Set.finite_empty
  finiteW := Set.finite_empty

private lemma body_d0 : body d0 = Set.univ := by
  ext x
  simp [body, d0]

private lemma not_face_d0 (F : Set (Pt 0)) : ¬ face d0 F := by
  rintro ⟨⟨x, hx⟩, hne, _⟩
  apply hne
  rw [body_d0]
  ext y
  have hyx : y = x := Subsingleton.elim y x
  subst hyx
  simp [hx]

private lemma part2_d0 :
    bounded d0 ∧ (interior (body d0)).Nonempty ∧
    (∀ F, facet (face d0) F → (core d0 F).Nonempty) ∧
    shellable (face d0) ∧ ∀ p ∈ interior (body d0), ∀ v, v ≠ 0 → ¬ sweep d0 p v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _ i
    exact i.elim0
  · rw [body_d0, interior_univ]
    exact ⟨0, Set.mem_univ _⟩
  · intro F hF
    exact False.elim (not_face_d0 F hF.1)
  · refine ⟨1, fun _ => ∅, ?_, ?_, ?_, ?_⟩
    · intro i j _; exact Subsingleton.elim i j
    · intro _
      refine ⟨⟨fun F hF => False.elim hF, fun F hF => False.elim hF⟩, ?_⟩
      intro D hD _ F hFD
      exact False.elim (not_face_d0 F (hD.1 F hFD))
    · intro C hC
      refine ⟨0, fun F hFC => False.elim (not_face_d0 F (hC.1 F hFC))⟩
    · intro i j hij
      exact False.elim (lt_irrefl (0 : Fin 1) (by simpa [Fin.eq_zero i, Fin.eq_zero j] using hij))
  · intro p _ v hv
    exact False.elim (hv (Subsingleton.elim v 0))

end OMA.P_mo_439222

theorem OMA.solution : type_of% @OMA.S_mo_439222.main :=
  ⟨⟨3, OMA.P_mo_439222.d1, OMA.P_mo_439222.d1_bounded, OMA.P_mo_439222.d1_not_shellable⟩,
   ⟨0, OMA.P_mo_439222.d0, OMA.P_mo_439222.part2_d0⟩⟩
