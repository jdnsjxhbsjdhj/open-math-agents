import OMAReductions.R_arxiv_2608_03281_R1_H1_R2

/-!
Conjugation symmetry of Littlewood-Richardson coefficients:
`lr a b c = lr a.transpose b.transpose c.transpose`.

Proof overview:
1. Robinson-Schensted row insertion (`rsWord`) and Knuth equivalence (`KnuthEq`),
   proving Knuth invariance of `rsWord`, straight-tableau recovery, and two-row
   vertical slide invariance.
2. Skew and holed standard Young tableaux (`IsSkewSYT`, `IsHoledSYT`), inward and
   outward jeu de taquin slides (`slideInAux`, `slideOutAux`), exact mutual
   invertibility, transpose commutation, and Knuth invariance of reading words.
3. Canonical row-major straight SYT (`uRowSYT`), the jeu de taquin involution
   `jdtPhi` on pairs of skew SYTs with confluence `toTab (jdtPhi ...) = rsWord (readRow ...)`,
   exact transpose equivariance (`equiv_fiber_transpose`), and rectification-fiber
   independence (`equiv_fiber_indep`).
4. Littlewood-Richardson standardization bijection (`equiv_LR_fiber`) identifying
   LR tableaux of skew shape `c \ a` and content `b` with skew SYTs rectifying
   to `uRowSYT b`, composed with transpose and fiber-independence equivalences
   to conclude `lr a b c = lr a.transpose b.transpose c.transpose`.
-/

namespace OMA.Proof_LR_Transpose

open OMA.S_arxiv_2608_03281 OMA.R_arxiv_2608_03281_R1_H1_R2 YoungDiagram

/- ### Section 1: Robinson-Schensted Row Insertion & Knuth Equivalence -/

/-- Insert `x` into a strictly sorted row `r`, returning `(newRow, bumped?)`. -/
private def rowInsert : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | y :: ys, x =>
    if x < y then (x :: ys, some y)
    else
      let res := rowInsert ys x
      (y :: res.1, res.2)

/-- Insert `x` into a tableau `P : List (List ℕ)`. -/
private def tabInsert : List (List ℕ) → ℕ → List (List ℕ)
  | [], x => [[x]]
  | r :: rs, x =>
    match rowInsert r x with
    | (r', none) => r' :: rs
    | (r', some y) => r' :: tabInsert rs y

/-- Fold `tabInsert` over a list of labels. -/
private def tabInsertList (P : List (List ℕ)) (w : List ℕ) : List (List ℕ) :=
  w.foldl tabInsert P

/-- Robinson-Schensted insertion tableau of a word `w`. -/
private def rsWord (w : List ℕ) : List (List ℕ) :=
  tabInsertList [] w

private lemma tabInsertList_nil (P : List (List ℕ)) : tabInsertList P [] = P := rfl

private lemma tabInsertList_cons (P : List (List ℕ)) (x : ℕ) (xs : List ℕ) :
    tabInsertList P (x :: xs) = tabInsertList (tabInsert P x) xs := rfl

private lemma tabInsertList_append (P : List (List ℕ)) (u v : List ℕ) :
    tabInsertList P (u ++ v) = tabInsertList (tabInsertList P u) v := by
  simp only [tabInsertList, List.foldl_append]

private lemma rowInsert_gt_all {r : List ℕ} {x : ℕ} (hgt : ∀ a ∈ r, a < x) :
    rowInsert r x = (r ++ [x], none) := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    have hy : y < x := hgt y (by simp)
    have hnot : ¬ x < y := not_lt_of_gt hy
    simp only [rowInsert, if_neg hnot]
    rw [ih (fun a ha => hgt a (by simp [ha]))]
    rfl

private lemma rowInsert_lt_head {y : ℕ} {ys : List ℕ} {x : ℕ} (h : x < y) :
    rowInsert (y :: ys) x = (x :: ys, some y) := by
  simp only [rowInsert, if_pos h]

private lemma rowInsert_gt_head {y : ℕ} {ys : List ℕ} {x : ℕ} (h : ¬ x < y) :
    rowInsert (y :: ys) x = (y :: (rowInsert ys x).1, (rowInsert ys x).2) := by
  simp only [rowInsert, if_neg h]

private lemma rowInsert_mem_and_bump {r : List ℕ} {x : ℕ} :
    (∀ a, a ∈ (rowInsert r x).1 ∨ (rowInsert r x).2 = some a ↔ a = x ∨ a ∈ r) ∧
    (∀ b, (rowInsert r x).2 = some b → x < b ∧ b ∈ r) := by
  induction r with
  | nil =>
    constructor
    · intro a; simp [rowInsert]
    · intro b hb; simp [rowInsert] at hb
  | cons y ys ih =>
    by_cases hxy : x < y
    · simp only [rowInsert, if_pos hxy]
      constructor
      · intro a; simp only [List.mem_cons, Option.some.injEq]; tauto
      · intro b hb; cases hb; exact ⟨hxy, by simp⟩
    · simp only [rowInsert, if_neg hxy]
      constructor
      · intro a
        have h := ih.1 a
        simp only [List.mem_cons] at h ⊢
        tauto
      · intro b hb
        obtain ⟨hxb, hbm⟩ := ih.2 b hb
        exact ⟨hxb, List.mem_cons_of_mem y hbm⟩

private lemma rowInsert_pairwise {r : List ℕ} {x : ℕ}
    (hr : r.Pairwise (· < ·)) (hx : x ∉ r) :
    (rowInsert r x).1.Pairwise (· < ·) ∧
    (∀ b, (rowInsert r x).2 = some b → b ∉ (rowInsert r x).1) := by
  induction r with
  | nil =>
    simp [rowInsert]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hr
    have hxy_ne : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    by_cases hxy : x < y
    · simp only [rowInsert, if_pos hxy]
      refine ⟨List.pairwise_cons.mpr ⟨fun a ha => lt_trans hxy (hr.1 a ha), hr.2⟩, ?_⟩
      intro b hb; cases hb
      simp only [List.mem_cons, not_or]
      exact ⟨ne_of_gt hxy, fun h => lt_irrefl y (hr.1 y h)⟩
    · simp only [rowInsert, if_neg hxy]
      have hyx : y < x := by omega
      obtain ⟨hpair, hnotmem⟩ := ih hr.2 hxys
      refine ⟨List.pairwise_cons.mpr ⟨fun a ha => ?_, hpair⟩, ?_⟩
      · have hmem := (rowInsert_mem_and_bump (r := ys) (x := x)).1 a
        rcases hmem.mp (Or.inl ha) with rfl | hays
        · exact hyx
        · exact hr.1 a hays
      · intro b hb
        simp only [List.mem_cons, not_or]
        have hby : y < b := hr.1 b ((rowInsert_mem_and_bump (r := ys) (x := x)).2 b hb).2
        exact ⟨ne_of_gt hby, hnotmem b hb⟩

private lemma rowInsert_perm {r : List ℕ} {x : ℕ} :
    ((rowInsert r x).1 ++ (rowInsert r x).2.toList).Perm (x :: r) := by
  induction r with
  | nil =>
    simp [rowInsert]
  | cons y ys ih =>
    by_cases hxy : x < y
    · simp only [rowInsert, if_pos hxy, Option.toList_some]
      exact (List.perm_append_singleton y (x :: ys)).trans (List.Perm.swap x y ys)
    · simp only [rowInsert, if_neg hxy, List.cons_append]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma rowInsert_length {r : List ℕ} {x : ℕ} :
    ((rowInsert r x).2 = none → (rowInsert r x).1.length = r.length + 1) ∧
    (∀ b, (rowInsert r x).2 = some b → (rowInsert r x).1.length = r.length) := by
  have hlen := rowInsert_perm (r := r) (x := x) |>.length_eq
  simp only [List.length_append, List.length_cons] at hlen
  constructor
  · intro h; rw [h] at hlen; simp at hlen; omega
  · intro b h; rw [h] at hlen; simp at hlen; omega

private lemma rowInsert_none_iff {r : List ℕ} {x : ℕ} (hx : x ∉ r) :
    (rowInsert r x).2 = none ↔ ∀ a ∈ r, a < x := by
  induction r with
  | nil => simp [rowInsert]
  | cons y ys ih =>
    have hne : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    by_cases hxy : x < y
    · simp only [rowInsert, if_pos hxy, reduceCtorEq, false_iff, not_forall]
      exact ⟨y, by simp, not_lt_of_gt hxy⟩
    · simp only [rowInsert, if_neg hxy]
      rw [ih hxys]
      constructor
      · intro h a ha
        rcases List.mem_cons.mp ha with rfl | hays
        · omega
        · exact h a hays
      · intro h a ha; exact h a (List.mem_cons_of_mem y ha)

private lemma rowInsert_bump_lt_of_lt {r : List ℕ} {x y bx by_ : ℕ}
    (hr : r.Pairwise (· < ·)) (hxy : x < y)
    (hx : x ∉ r) (hy : y ∉ r)
    (hbx : (rowInsert r x).2 = some bx) (hby : (rowInsert (rowInsert r x).1 y).2 = some by_) :
    bx < by_ := by
  induction r generalizing bx by_ with
  | nil => simp [rowInsert] at hbx
  | cons h t ih =>
    rw [List.pairwise_cons] at hr
    have hxt : x ∉ t := fun hm => hx (List.mem_cons_of_mem h hm)
    have hyt : y ∉ t := fun hm => hy (List.mem_cons_of_mem h hm)
    by_cases hxh : x < h
    · rw [rowInsert_lt_head hxh] at hbx hby
      cases hbx
      have hnot : ¬ y < x := not_lt_of_gt hxy
      rw [rowInsert_gt_head hnot] at hby
      exact hr.1 by_ ((rowInsert_mem_and_bump (r := t) (x := y)).2 by_ hby).2
    · rw [rowInsert_gt_head hxh] at hbx hby
      have hhy : h < y := by
        have : h ≠ x := fun he => hx (by simp [he])
        omega
      rw [rowInsert_gt_head (not_lt_of_gt hhy)] at hby
      exact ih hr.2 hxt hyt hbx hby

private lemma rowInsert_bump_lt_of_gt {r : List ℕ} {x y bz by_ : ℕ}
    (hr : r.Pairwise (· < ·)) (hxy : y < x)
    (hx : x ∉ r) (hy : y ∉ r)
    (hbz : (rowInsert r x).2 = some bz) (hby : (rowInsert (rowInsert r x).1 y).2 = some by_) :
    by_ < bz := by
  induction r generalizing bz by_ with
  | nil => simp [rowInsert] at hbz
  | cons h t ih =>
    rw [List.pairwise_cons] at hr
    have hxt : x ∉ t := fun hm => hx (List.mem_cons_of_mem h hm)
    have hyt : y ∉ t := fun hm => hy (List.mem_cons_of_mem h hm)
    by_cases hxh : x < h
    · rw [rowInsert_lt_head hxh] at hbz hby
      cases hbz
      rw [rowInsert_lt_head hxy] at hby
      cases hby
      exact hxh
    · rw [rowInsert_gt_head hxh] at hbz hby
      by_cases hyh : y < h
      · rw [rowInsert_lt_head hyh] at hby
        cases hby
        exact hr.1 bz ((rowInsert_mem_and_bump (r := t) (x := x)).2 bz hbz).2
      · rw [rowInsert_gt_head hyh] at hby
        exact ih hr.2 hxt hyt hbz hby

private lemma rowInsert_some_of_gt_some {r : List ℕ} {x y bz : ℕ}
    (hxy : y < x) (hy : y ∉ r)
    (hbz : (rowInsert r x).2 = some bz) :
    (rowInsert (rowInsert r x).1 y).2.isSome = true := by
  rcases h : (rowInsert (rowInsert r x).1 y).2 with _ | b
  · exfalso
    have hy' : y ∉ (rowInsert r x).1 := by
      intro hm
      rcases ((rowInsert_mem_and_bump (r := r) (x := x)).1 y).mp (Or.inl hm) with hEq | hmr
      · omega
      · exact hy hmr
    have hall := (rowInsert_none_iff hy').mp h
    have hx_in : x ∈ (rowInsert r x).1 := by
      have hm := ((rowInsert_mem_and_bump (r := r) (x := x)).1 x).mpr (Or.inl rfl)
      rcases hm with h1 | h2
      · exact h1
      · rw [hbz] at h2; cases h2
        have := ((rowInsert_mem_and_bump (r := r) (x := x)).2 x hbz).1
        omega
    have := hall x hx_in
    omega
  · rfl

private lemma rowInsert_gt_bump_of_gt_some {r : List ℕ} {x y : ℕ}
    (hxy : x < y) (hx : x ∉ r)
    (hbx : (rowInsert r x).2 = none) :
    (rowInsert (rowInsert r x).1 y).2 = none := by
  have hall := (rowInsert_none_iff hx).mp hbx
  have hgt : ∀ a ∈ (rowInsert r x).1, a < y := by
    intro a ha
    rcases ((rowInsert_mem_and_bump (r := r) (x := x)).1 a).mp (Or.inl ha) with rfl | har
    · exact hxy
    · exact lt_trans (hall a har) hxy
  rw [rowInsert_gt_all hgt]

/-- Single-row insertion of three elements `(a, b, c)` returning `(newRow, bumpedList)`. -/
private def rowInsert3 (r : List ℕ) (a b c : ℕ) : List ℕ × List ℕ :=
  let (r1, b1) := rowInsert r a
  let (r2, b2) := rowInsert r1 b
  let (r3, b3) := rowInsert r2 c
  (r3, b1.toList ++ b2.toList ++ b3.toList)

/-- Elementary Knuth step on words (symmetric). -/
private inductive KnuthStep : List ℕ → List ℕ → Prop
  | k1 (u v : List ℕ) (x y z : ℕ) : x < y → y < z →
      KnuthStep (u ++ [x, z, y] ++ v) (u ++ [z, x, y] ++ v)
  | k1_sym (u v : List ℕ) (x y z : ℕ) : x < y → y < z →
      KnuthStep (u ++ [z, x, y] ++ v) (u ++ [x, z, y] ++ v)
  | k2 (u v : List ℕ) (x y z : ℕ) : x < y → y < z →
      KnuthStep (u ++ [y, x, z] ++ v) (u ++ [y, z, x] ++ v)
  | k2_sym (u v : List ℕ) (x y z : ℕ) : x < y → y < z →
      KnuthStep (u ++ [y, z, x] ++ v) (u ++ [y, x, z] ++ v)

private abbrev KnuthEq : List ℕ → List ℕ → Prop := Relation.ReflTransGen KnuthStep

private lemma knuthStep_symm {w1 w2 : List ℕ} (h : KnuthStep w1 w2) : KnuthStep w2 w1 := by
  cases h with
  | k1 u v x y z h1 h2 => exact KnuthStep.k1_sym u v x y z h1 h2
  | k1_sym u v x y z h1 h2 => exact KnuthStep.k1 u v x y z h1 h2
  | k2 u v x y z h1 h2 => exact KnuthStep.k2_sym u v x y z h1 h2
  | k2_sym u v x y z h1 h2 => exact KnuthStep.k2 u v x y z h1 h2

private lemma knuthEq_symm {w1 w2 : List ℕ} (h : KnuthEq w1 w2) : KnuthEq w2 w1 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (knuthStep_symm hstep) ih

private lemma knuthStep_append_left (p : List ℕ) {w1 w2 : List ℕ} (h : KnuthStep w1 w2) :
    KnuthStep (p ++ w1) (p ++ w2) := by
  cases h with
  | k1 u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k1 (p ++ u) v x y z h1 h2
  | k1_sym u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k1_sym (p ++ u) v x y z h1 h2
  | k2 u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k2 (p ++ u) v x y z h1 h2
  | k2_sym u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k2_sym (p ++ u) v x y z h1 h2

private lemma knuthStep_append_right (q : List ℕ) {w1 w2 : List ℕ} (h : KnuthStep w1 w2) :
    KnuthStep (w1 ++ q) (w2 ++ q) := by
  cases h with
  | k1 u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k1 u (v ++ q) x y z h1 h2
  | k1_sym u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k1_sym u (v ++ q) x y z h1 h2
  | k2 u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k2 u (v ++ q) x y z h1 h2
  | k2_sym u v x y z h1 h2 =>
    simpa only [List.append_assoc] using KnuthStep.k2_sym u (v ++ q) x y z h1 h2

private lemma knuthEq_append_left (p : List ℕ) {w1 w2 : List ℕ} (h : KnuthEq w1 w2) :
    KnuthEq (p ++ w1) (p ++ w2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (knuthStep_append_left p hs)

private lemma knuthEq_append_right (q : List ℕ) {w1 w2 : List ℕ} (h : KnuthEq w1 w2) :
    KnuthEq (w1 ++ q) (w2 ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (knuthStep_append_right q hs)

private lemma knuthEq_append {u1 u2 v1 v2 : List ℕ} (hu : KnuthEq u1 u2) (hv : KnuthEq v1 v2) :
    KnuthEq (u1 ++ v1) (u2 ++ v2) :=
  (knuthEq_append_right v1 hu).trans (knuthEq_append_left u2 hv)

/-- Relation for bumped lists of a single row under a Knuth triple: either equal or a Knuth triple. -/
private def BumpsRel (b1 b2 : List ℕ) : Prop :=
  b1 = b2 ∨
  (∃ x y z, x < y ∧ y < z ∧
    ((b1 = [x, z, y] ∧ b2 = [z, x, y]) ∨ (b1 = [z, x, y] ∧ b2 = [x, z, y]) ∨
     (b1 = [y, x, z] ∧ b2 = [y, z, x]) ∨ (b1 = [y, z, x] ∧ b2 = [y, x, z])))

private lemma rowInsert3_k1 {r : List ℕ} {x y z : ℕ}
    (hr : r.Pairwise (· < ·)) (hxy : x < y) (hyz : y < z)
    (hx : x ∉ r) (hy : y ∉ r) (hz : z ∉ r) :
    (rowInsert3 r x z y).1 = (rowInsert3 r z x y).1 ∧
    BumpsRel (rowInsert3 r x z y).2 (rowInsert3 r z x y).2 := by
  induction r with
  | nil =>
    simp [rowInsert3, rowInsert, lt_trans hxy hyz, hyz, not_lt_of_gt (lt_trans hxy hyz),
      not_lt_of_gt hxy, BumpsRel]
  | cons h t ih =>
    rw [List.pairwise_cons] at hr
    have hxt : x ∉ t := fun hm => hx (List.mem_cons_of_mem h hm)
    have hyt : y ∉ t := fun hm => hy (List.mem_cons_of_mem h hm)
    have hzt : z ∉ t := fun hm => hz (List.mem_cons_of_mem h hm)
    have hxh_ne : x ≠ h := fun e => hx (by simp [e])
    have hyh_ne : y ≠ h := fun e => hy (by simp [e])
    have hzh_ne : z ≠ h := fun e => hz (by simp [e])
    by_cases hzh : z < h
    · -- x < y < z < h
      cases t with
      | nil =>
        have hxh : x < h := lt_trans (lt_trans hxy hyz) hzh
        simp [rowInsert3, rowInsert, hxh, hzh, lt_trans hxy hyz, hyz,
          not_lt_of_gt (lt_trans hxy hyz), not_lt_of_gt hxy, BumpsRel]
      | cons h2 t' =>
        have hh2 : h < h2 := hr.1 h2 (by simp)
        have hxh : x < h := lt_trans (lt_trans hxy hyz) hzh
        have hzh2 : z < h2 := lt_trans hzh hh2
        have hyh2 : y < h2 := lt_trans hyz hzh2
        simp only [rowInsert3, rowInsert, if_pos hxh, if_pos hzh, if_neg (not_lt_of_gt (lt_trans hxy hyz)),
          if_pos hzh2, if_neg (not_lt_of_gt hxy), if_pos hyz, if_pos (lt_trans hxy hyz), if_pos hyh2,
          Option.toList_some, List.cons_append, List.nil_append, true_and]
        exact Or.inr ⟨z, h, h2, hzh, hh2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · by_cases hyh : y < h
      · -- x < y < h < z
        have hxh : x < h := lt_trans hxy hyh
        have hhz : h < z := by omega
        have h1 : rowInsert (h :: t) x = (x :: t, some h) := rowInsert_lt_head hxh
        have h2 : rowInsert (x :: t) z = (x :: (rowInsert t z).1, (rowInsert t z).2) :=
          rowInsert_gt_head (not_lt_of_gt (lt_trans hxy hyz))
        have h3 : rowInsert (h :: t) z = (h :: (rowInsert t z).1, (rowInsert t z).2) :=
          rowInsert_gt_head hzh
        have h4 : rowInsert (h :: (rowInsert t z).1) x = (x :: (rowInsert t z).1, some h) :=
          rowInsert_lt_head hxh
        -- Every element of (rowInsert t z).1 is > y!
        have hgt_y : ∀ a ∈ (rowInsert t z).1, y < a := by
          intro a ha
          rcases ((rowInsert_mem_and_bump (r := t) (x := z)).1 a).mp (Or.inl ha) with rfl | hat
          · exact hyz
          · exact lt_trans hyh (hr.1 a hat)
        have hne_tz : (rowInsert t z).1 ≠ [] := by
          intro he
          have hm := ((rowInsert_mem_and_bump (r := t) (x := z)).1 z).mpr (Or.inl rfl)
          rw [he] at hm
          rcases hm with hmem | hbz
          · simp at hmem
          · exact absurd ((rowInsert_mem_and_bump (r := t) (x := z)).2 z hbz).1 (lt_irrefl z)
        rcases htz : (rowInsert t z).1 with _ | ⟨u, us⟩
        · exact (hne_tz htz).elim
        have hyu : y < u := hgt_y u (by rw [htz]; simp)
        have h5 : rowInsert (x :: u :: us) y = (x :: y :: us, some u) := by
          rw [rowInsert_gt_head (not_lt_of_gt hxy), rowInsert_lt_head hyu]
        dsimp only [rowInsert3]
        rw [h1, h2, h3, h4, htz, h5]
        refine ⟨rfl, ?_⟩
        rcases hbz : (rowInsert t z).2 with _ | b
        · exact Or.inl (by simp)
        · -- We have h < u < b!
          have hhu : h < u := by
            rcases ((rowInsert_mem_and_bump (r := t) (x := z)).1 u).mp
              (Or.inl (by rw [htz]; simp)) with rfl | hut
            · exact hhz
            · exact hr.1 u hut
          have hub : u < b := by
            -- rowInsert t z bumped b and has head u; u ∈ (rowInsert t z).1 and b ∈ t with b > z
            have hzt_pair := rowInsert_pairwise hr.2 hzt
            have hbm := (rowInsert_mem_and_bump (r := t) (x := z)).2 b hbz
            -- Check t = t0 :: ts'
            cases t with
            | nil => simp [rowInsert] at hbz
            | cons t0 ts' =>
              by_cases hzt0 : z < t0
              · rw [rowInsert_lt_head hzt0] at htz hbz
                cases htz; cases hbz; exact hzt0
              · rw [rowInsert_gt_head hzt0] at htz hbz
                cases htz
                exact (List.pairwise_cons.mp hr.2).1 b
                  ((rowInsert_mem_and_bump (r := ts') (x := z)).2 b hbz).2
          exact Or.inr ⟨h, u, b, hhu, hub, Or.inl ⟨by simp, by simp⟩⟩
      · by_cases hxh : x < h
        · -- x < h < y < z
          have hhy : h < y := by omega
          have hhz : h < z := lt_trans hhy hyz
          have h1 : rowInsert (h :: t) x = (x :: t, some h) := rowInsert_lt_head hxh
          have h2 : rowInsert (x :: t) z = (x :: (rowInsert t z).1, (rowInsert t z).2) :=
            rowInsert_gt_head (not_lt_of_gt (lt_trans hxy hyz))
          have h3 : rowInsert (x :: (rowInsert t z).1) y =
              (x :: (rowInsert (rowInsert t z).1 y).1, (rowInsert (rowInsert t z).1 y).2) :=
            rowInsert_gt_head (not_lt_of_gt hxy)
          have h4 : rowInsert (h :: t) z = (h :: (rowInsert t z).1, (rowInsert t z).2) :=
            rowInsert_gt_head (not_lt_of_gt hhz)
          have h5 : rowInsert (h :: (rowInsert t z).1) x = (x :: (rowInsert t z).1, some h) :=
            rowInsert_lt_head hxh
          dsimp only [rowInsert3]
          rw [h1, h2, h3, h4, h5, h3]
          refine ⟨rfl, ?_⟩
          rcases hbz : (rowInsert t z).2 with _ | bz
          · exact Or.inl (by simp)
          · have his := rowInsert_some_of_gt_some hyz hyt hbz
            rcases hby : (rowInsert (rowInsert t z).1 y).2 with _ | by_
            · rw [hby] at his; simp at his
            · have hby_lt_bz : by_ < bz := rowInsert_bump_lt_of_gt hr.2 hyz hzt hyt hbz hby
              have hh_lt_by : h < by_ := by
                have hmem := ((rowInsert_mem_and_bump (r := (rowInsert t z).1) (x := y)).2 by_ hby).2
                rcases ((rowInsert_mem_and_bump (r := t) (x := z)).1 by_).mp (Or.inl hmem) with rfl | hm
                · exact hhz
                · exact hr.1 by_ hm
              exact Or.inr ⟨h, by_, bz, hh_lt_by, hby_lt_bz, Or.inl ⟨by simp, by simp⟩⟩
        · -- h < x < y < z: all three recurse into t!
          have hhx : h < x := by omega
          have hhy : h < y := lt_trans hhx hxy
          have hhz : h < z := lt_trans hhy hyz
          obtain ⟨hrow, hbm⟩ := ih hr.2 hxt hyt hzt
          have hl : rowInsert3 (h :: t) x z y = (h :: (rowInsert3 t x z y).1, (rowInsert3 t x z y).2) := by
            simp only [rowInsert3, rowInsert_gt_head hxh, rowInsert_gt_head (not_lt_of_gt hhz),
              rowInsert_gt_head (not_lt_of_gt hhy)]
          have hr' : rowInsert3 (h :: t) z x y = (h :: (rowInsert3 t z x y).1, (rowInsert3 t z x y).2) := by
            simp only [rowInsert3, rowInsert_gt_head (not_lt_of_gt hhz), rowInsert_gt_head hxh,
              rowInsert_gt_head (not_lt_of_gt hhy)]
          rw [hl, hr']
          exact ⟨congrArg (h :: ·) hrow, hbm⟩

private lemma rowInsert3_k2 {r : List ℕ} {x y z : ℕ}
    (hr : r.Pairwise (· < ·)) (hxy : x < y) (hyz : y < z)
    (hx : x ∉ r) (hy : y ∉ r) (hz : z ∉ r) :
    (rowInsert3 r y x z).1 = (rowInsert3 r y z x).1 ∧
    BumpsRel (rowInsert3 r y x z).2 (rowInsert3 r y z x).2 := by
  induction r with
  | nil =>
    simp [rowInsert3, rowInsert, hxy, not_lt_of_gt (lt_trans hxy hyz),
      not_lt_of_gt hyz, BumpsRel]
  | cons h t ih =>
    rw [List.pairwise_cons] at hr
    have hxt : x ∉ t := fun hm => hx (List.mem_cons_of_mem h hm)
    have hyt : y ∉ t := fun hm => hy (List.mem_cons_of_mem h hm)
    have hzt : z ∉ t := fun hm => hz (List.mem_cons_of_mem h hm)
    have hxh_ne : x ≠ h := fun e => hx (by simp [e])
    have hyh_ne : y ≠ h := fun e => hy (by simp [e])
    have hzh_ne : z ≠ h := fun e => hz (by simp [e])
    by_cases hzh : z < h
    · -- x < y < z < h
      cases t with
      | nil =>
        have hyh : y < h := lt_trans hyz hzh
        simp [rowInsert3, rowInsert, hyh, hxy, not_lt_of_gt (lt_trans hxy hyz),
          not_lt_of_gt hyz, BumpsRel]
      | cons h2 t' =>
        have hh2 : h < h2 := hr.1 h2 (by simp)
        have hyh : y < h := lt_trans hyz hzh
        have hzh2 : z < h2 := lt_trans hzh hh2
        simp only [rowInsert3, rowInsert, if_pos hyh, if_pos hxy, if_neg (not_lt_of_gt (lt_trans hxy hyz)),
          if_pos hzh2, if_neg (not_lt_of_gt hyz), Option.toList_some, List.cons_append, List.nil_append, true_and]
        exact Or.inr ⟨y, h, h2, hyh, hh2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · by_cases hyh : y < h
      · -- x < y < h < z
        have hhz : h < z := by omega
        have h1 : rowInsert (h :: t) y = (y :: t, some h) := rowInsert_lt_head hyh
        have h2 : rowInsert (y :: t) x = (x :: t, some y) := rowInsert_lt_head hxy
        have h3 : rowInsert (x :: t) z = (x :: (rowInsert t z).1, (rowInsert t z).2) :=
          rowInsert_gt_head (not_lt_of_gt (lt_trans hxy hyz))
        have h4 : rowInsert (y :: t) z = (y :: (rowInsert t z).1, (rowInsert t z).2) :=
          rowInsert_gt_head (not_lt_of_gt hyz)
        have h5 : rowInsert (y :: (rowInsert t z).1) x = (x :: (rowInsert t z).1, some y) :=
          rowInsert_lt_head hxy
        dsimp only [rowInsert3]
        rw [h1, h2, h3, h4, h5]
        refine ⟨rfl, ?_⟩
        rcases hbz : (rowInsert t z).2 with _ | b
        · exact Or.inl (by simp)
        · have hhb : h < b := hr.1 b ((rowInsert_mem_and_bump (r := t) (x := z)).2 b hbz).2
          exact Or.inr ⟨y, h, b, hyh, hhb, Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))⟩
      · by_cases hxh : x < h
        · -- x < h < y < z
          have hhy : h < y := by omega
          have hhz : h < z := lt_trans hhy hyz
          have h1 : rowInsert (h :: t) y = (h :: (rowInsert t y).1, (rowInsert t y).2) :=
            rowInsert_gt_head hyh
          have h2 : rowInsert (h :: (rowInsert t y).1) x = (x :: (rowInsert t y).1, some h) :=
            rowInsert_lt_head hxh
          have h3 : rowInsert (x :: (rowInsert t y).1) z =
              (x :: (rowInsert (rowInsert t y).1 z).1, (rowInsert (rowInsert t y).1 z).2) :=
            rowInsert_gt_head (not_lt_of_gt (lt_trans hxy hyz))
          have h4 : rowInsert (h :: (rowInsert t y).1) z =
              (h :: (rowInsert (rowInsert t y).1 z).1, (rowInsert (rowInsert t y).1 z).2) :=
            rowInsert_gt_head (not_lt_of_gt hhz)
          have h5 : rowInsert (h :: (rowInsert (rowInsert t y).1 z).1) x =
              (x :: (rowInsert (rowInsert t y).1 z).1, some h) :=
            rowInsert_lt_head hxh
          dsimp only [rowInsert3]
          rw [h1, h2, h3, h4, h5]
          refine ⟨rfl, ?_⟩
          rcases hbz : (rowInsert (rowInsert t y).1 z).2 with _ | bz
          · exact Or.inl (by simp)
          · rcases hby : (rowInsert t y).2 with _ | by_
            · exfalso
              have hnone := rowInsert_gt_bump_of_gt_some hyz hyt hby
              rw [hbz] at hnone; cases hnone
            · have hby_lt_bz : by_ < bz := rowInsert_bump_lt_of_lt hr.2 hyz hyt hzt hby hbz
              have hh_lt_by : h < by_ := hr.1 by_ ((rowInsert_mem_and_bump (r := t) (x := y)).2 by_ hby).2
              exact Or.inr ⟨h, by_, bz, hh_lt_by, hby_lt_bz, Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))⟩
        · -- h < x < y < z
          have hhx : h < x := by omega
          have hhy : h < y := lt_trans hhx hxy
          have hhz : h < z := lt_trans hhy hyz
          obtain ⟨hrow, hbm⟩ := ih hr.2 hxt hyt hzt
          have hl : rowInsert3 (h :: t) y x z = (h :: (rowInsert3 t y x z).1, (rowInsert3 t y x z).2) := by
            simp only [rowInsert3, rowInsert_gt_head (not_lt_of_gt hhy), rowInsert_gt_head hxh,
              rowInsert_gt_head (not_lt_of_gt hhz)]
          have hr' : rowInsert3 (h :: t) y z x = (h :: (rowInsert3 t y z x).1, (rowInsert3 t y z x).2) := by
            simp only [rowInsert3, rowInsert_gt_head (not_lt_of_gt hhy), rowInsert_gt_head (not_lt_of_gt hhz),
              rowInsert_gt_head hxh]
          rw [hl, hr']
          exact ⟨congrArg (h :: ·) hrow, hbm⟩

private lemma tabInsertList_cons_row (r : List ℕ) (rs : List (List ℕ)) (a b c : ℕ) :
    tabInsertList (r :: rs) [a, b, c] =
      (rowInsert3 r a b c).1 :: tabInsertList rs (rowInsert3 r a b c).2 := by
  simp only [tabInsertList, List.foldl_cons, List.foldl_nil, rowInsert3]
  cases h1 : rowInsert r a with
  | mk r1 b1 =>
    cases h2 : rowInsert r1 b with
    | mk r2 b2 =>
      cases h3 : rowInsert r2 c with
      | mk r3 b3 =>
        cases b1 <;> cases b2 <;> cases b3 <;>
          simp [tabInsert, h1, h2, h3]

private lemma rowInsert3_bumps_mem {r : List ℕ} {a b c : ℕ} :
    ∀ u ∈ (rowInsert3 r a b c).2, u = a ∨ u = b ∨ u = c ∨ u ∈ r := by
  intro u hu
  simp only [rowInsert3, List.mem_append, Option.mem_toList] at hu
  rcases hu with (h1 | h2) | h3
  · exact Or.inr (Or.inr (Or.inr ((rowInsert_mem_and_bump (r := r) (x := a)).2 u h1).2))
  · have hm := ((rowInsert_mem_and_bump (r := (rowInsert r a).1) (x := b)).2 u h2).2
    rcases ((rowInsert_mem_and_bump (r := r) (x := a)).1 u).mp (Or.inl hm) with rfl | har
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr har))
  · have hm := ((rowInsert_mem_and_bump (r := (rowInsert (rowInsert r a).1 b).1) (x := c)).2 u h3).2
    rcases ((rowInsert_mem_and_bump (r := (rowInsert r a).1) (x := b)).1 u).mp (Or.inl hm) with rfl | hm1
    · exact Or.inr (Or.inl rfl)
    · rcases ((rowInsert_mem_and_bump (r := r) (x := a)).1 u).mp (Or.inl hm1) with rfl | har
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr har))

/-- Invariant needed for Knuth invariance: every row strictly sorted and all entries distinct. -/
private def RowsSortedDisjoint (P : List (List ℕ)) : Prop :=
  (∀ r ∈ P, r.Pairwise (· < ·)) ∧ P.flatten.Nodup

private lemma tabInsert_perm (P : List (List ℕ)) (x : ℕ) :
    (tabInsert P x).flatten.Perm (x :: P.flatten) := by
  induction P generalizing x with
  | nil => simp [tabInsert]
  | cons r rs ih =>
    simp only [tabInsert]
    cases h : rowInsert r x with
    | mk r' b =>
      cases b with
      | none =>
        have hp := rowInsert_perm (r := r) (x := x)
        rw [h] at hp; simp only [Option.toList_none, List.append_nil] at hp
        simp only [List.flatten_cons]
        exact (hp.append_right rs.flatten)
      | some y =>
        have hp := rowInsert_perm (r := r) (x := x)
        rw [h] at hp; simp only [Option.toList_some] at hp
        simp only [List.flatten_cons]
        exact ((ih y).append_left r').trans (by simpa [List.append_assoc] using hp.append_right rs.flatten)

private lemma tabInsert_rsd {P : List (List ℕ)} {x : ℕ}
    (hP : RowsSortedDisjoint P) (hx : x ∉ P.flatten) :
    RowsSortedDisjoint (tabInsert P x) := by
  induction P generalizing x with
  | nil =>
    exact ⟨fun r hr => by simp [tabInsert] at hr; subst hr; simp, by simp [tabInsert]⟩
  | cons r rs ih =>
    have hnod : (x :: (r :: rs).flatten).Nodup := List.nodup_cons.mpr ⟨hx, hP.2⟩
    have hnod' : (tabInsert (r :: rs) x).flatten.Nodup := (tabInsert_perm (r :: rs) x).nodup_iff.mpr hnod
    refine ⟨?_, hnod'⟩
    have hr : r.Pairwise (· < ·) := hP.1 r (by simp)
    have hxr : x ∉ r := fun hm => hx (by simp [hm])
    have hrs : RowsSortedDisjoint rs :=
      ⟨fun s hs => hP.1 s (List.mem_cons_of_mem r hs), (List.nodup_append.mp hP.2).2.1⟩
    simp only [tabInsert]
    cases h : rowInsert r x with
    | mk r' b =>
      have hrp := (rowInsert_pairwise hr hxr).1
      rw [h] at hrp
      cases b with
      | none =>
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hrp
        · exact hrs.1 s hmem
      | some y =>
        have hyr : y ∈ r := ((rowInsert_mem_and_bump (r := r) (x := x)).2 y (by rw [h])).2
        have hyrs : y ∉ rs.flatten := fun hm => (List.nodup_append.mp hP.2).2.2 y hyr y hm rfl
        have hrs' := ih hrs hyrs
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hrp
        · exact hrs'.1 s hmem

private lemma tabInsertList_rsd {P : List (List ℕ)} {w : List ℕ}
    (hP : RowsSortedDisjoint P) (hw : w.Nodup) (hdisj : ∀ x ∈ w, x ∉ P.flatten) :
    RowsSortedDisjoint (tabInsertList P w) := by
  induction w generalizing P with
  | nil => exact hP
  | cons x xs ih =>
    rw [List.nodup_cons] at hw
    rw [tabInsertList_cons]
    have hP' := tabInsert_rsd hP (hdisj x (by simp))
    refine ih hP' hw.2 (fun y hy hm => ?_)
    have hm' := (tabInsert_perm P x).mem_iff.mp hm
    rcases List.mem_cons.mp hm' with rfl | hmp
    · exact hw.1 hy
    · exact hdisj y (List.mem_cons_of_mem x hy) hmp

private lemma tabInsertList_knuth_triple {P : List (List ℕ)} {x y z : ℕ}
    (hP : RowsSortedDisjoint P) (hxy : x < y) (hyz : y < z)
    (hx : x ∉ P.flatten) (hy : y ∉ P.flatten) (hz : z ∉ P.flatten) :
    tabInsertList P [x, z, y] = tabInsertList P [z, x, y] ∧
    tabInsertList P [y, x, z] = tabInsertList P [y, z, x] := by
  induction P generalizing x y z with
  | nil =>
    simp [tabInsertList, tabInsert, rowInsert, hxy, hyz, lt_trans hxy hyz,
      not_lt_of_gt (lt_trans hxy hyz), not_lt_of_gt hxy, not_lt_of_gt hyz]
  | cons r rs ih =>
    have hr : r.Pairwise (· < ·) := hP.1 r (by simp)
    have hxr : x ∉ r := fun hm => hx (by simp [hm])
    have hyr : y ∉ r := fun hm => hy (by simp [hm])
    have hzr : z ∉ r := fun hm => hz (by simp [hm])
    have hrs : RowsSortedDisjoint rs :=
      ⟨fun s hs => hP.1 s (List.mem_cons_of_mem r hs), (List.nodup_append.mp hP.2).2.1⟩
    have hnotrs : ∀ u, (u = x ∨ u = y ∨ u = z ∨ u ∈ r) → u ∉ rs.flatten := by
      intro u hu hm
      rcases hu with rfl | rfl | rfl | hur
      · exact hx (by simp [hm])
      · exact hy (by simp [hm])
      · exact hz (by simp [hm])
      · exact (List.nodup_append.mp hP.2).2.2 u hur u hm rfl
    have happly : ∀ {b1 b2 : List ℕ}, BumpsRel b1 b2 →
        (∀ u ∈ b1, u = x ∨ u = y ∨ u = z ∨ u ∈ r) →
        tabInsertList rs b1 = tabInsertList rs b2 := by
      intro b1 b2 hrel hmem
      rcases hrel with rfl | ⟨a, b, c, hab, hbc, hcases⟩
      · rfl
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (ih hrs hab hbc (hnotrs a (hmem a (by simp))) (hnotrs b (hmem b (by simp))) (hnotrs c (hmem c (by simp)))).1
        · exact (ih hrs hab hbc (hnotrs a (hmem a (by simp))) (hnotrs b (hmem b (by simp))) (hnotrs c (hmem c (by simp)))).1.symm
        · exact (ih hrs hab hbc (hnotrs a (hmem a (by simp))) (hnotrs b (hmem b (by simp))) (hnotrs c (hmem c (by simp)))).2
        · exact (ih hrs hab hbc (hnotrs a (hmem a (by simp))) (hnotrs b (hmem b (by simp))) (hnotrs c (hmem c (by simp)))).2.symm
    constructor
    · rw [tabInsertList_cons_row, tabInsertList_cons_row]
      obtain ⟨hrow, hrel⟩ := rowInsert3_k1 hr hxy hyz hxr hyr hzr
      rw [hrow]
      congr 1
      refine happly hrel (fun u hu => ?_)
      rcases rowInsert3_bumps_mem u hu with rfl | rfl | rfl | hur
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hur))
    · rw [tabInsertList_cons_row, tabInsertList_cons_row]
      obtain ⟨hrow, hrel⟩ := rowInsert3_k2 hr hxy hyz hxr hyr hzr
      rw [hrow]
      congr 1
      refine happly hrel (fun u hu => ?_)
      rcases rowInsert3_bumps_mem u hu with rfl | rfl | rfl | hur
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hur))

private lemma rsWord_knuthStep {w1 w2 : List ℕ} (hnd : w1.Nodup) (hs : KnuthStep w1 w2) :
    rsWord w1 = rsWord w2 := by
  have hP0 : RowsSortedDisjoint [] := ⟨fun _ h => by simp at h, List.nodup_nil⟩
  have hstep_gen : ∀ (u v : List ℕ) (a b c a' b' c' : ℕ),
      (u ++ [a, b, c] ++ v).Nodup →
      (∀ P, RowsSortedDisjoint P → a ∉ P.flatten → b ∉ P.flatten → c ∉ P.flatten →
        tabInsertList P [a, b, c] = tabInsertList P [a', b', c']) →
      rsWord (u ++ [a, b, c] ++ v) = rsWord (u ++ [a', b', c'] ++ v) := by
    intro u v a b c a' b' c' hnod hEq
    unfold rsWord
    rw [tabInsertList_append, tabInsertList_append, tabInsertList_append, tabInsertList_append]
    have hnd_u : u.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnod).1).1
    have hP : RowsSortedDisjoint (tabInsertList [] u) :=
      tabInsertList_rsd hP0 hnd_u (fun _ _ => by simp)
    have hmem_flat : ∀ t, t ∈ (tabInsertList [] u).flatten ↔ t ∈ u := by
      have hp : (tabInsertList [] u).flatten.Perm u := by
        clear hnod hEq hP hnd_u
        induction u using List.reverseRecOn with
        | nil => simp [tabInsertList]
        | append_singleton u0 x ih =>
          rw [tabInsertList_append, tabInsertList_cons, tabInsertList_nil]
          exact (tabInsert_perm _ x).trans ((ih.cons x).trans (List.perm_append_singleton x u0).symm)
      intro t; exact hp.mem_iff
    have hdisj := (List.nodup_append.mp (List.nodup_append.mp hnod).1).2.2
    have ha : a ∉ (tabInsertList [] u).flatten := fun h => hdisj a (hmem_flat a |>.mp h) a (by simp) rfl
    have hb : b ∉ (tabInsertList [] u).flatten := fun h => hdisj b (hmem_flat b |>.mp h) b (by simp) rfl
    have hc : c ∉ (tabInsertList [] u).flatten := fun h => hdisj c (hmem_flat c |>.mp h) c (by simp) rfl
    rw [hEq _ hP ha hb hc]
  cases hs with
  | k1 u v x y z h1 h2 =>
    exact hstep_gen u v x z y z x y hnd (fun P hP hx hz hy => (tabInsertList_knuth_triple hP h1 h2 hx hy hz).1)
  | k1_sym u v x y z h1 h2 =>
    exact hstep_gen u v z x y x z y hnd (fun P hP hz hx hy => (tabInsertList_knuth_triple hP h1 h2 hx hy hz).1.symm)
  | k2 u v x y z h1 h2 =>
    exact hstep_gen u v y x z y z x hnd (fun P hP hy hx hz => (tabInsertList_knuth_triple hP h1 h2 hx hy hz).2)
  | k2_sym u v x y z h1 h2 =>
    exact hstep_gen u v y z x y x z hnd (fun P hP hy hz hx => (tabInsertList_knuth_triple hP h1 h2 hx hy hz).2.symm)

private lemma knuthStep_perm {w1 w2 : List ℕ} (hs : KnuthStep w1 w2) : w1.Perm w2 := by
  cases hs with
  | k1 u v x y z _ _ =>
    exact ((List.Perm.swap z x [y]).append_left u).append_right v
  | k1_sym u v x y z _ _ =>
    exact ((List.Perm.swap x z [y]).append_left u).append_right v
  | k2 u v x y z _ _ =>
    exact (((List.Perm.swap z x []).cons y).append_left u).append_right v
  | k2_sym u v x y z _ _ =>
    exact (((List.Perm.swap x z []).cons y).append_left u).append_right v

private lemma rsWord_knuthEq {w1 w2 : List ℕ} (hnd : w1.Nodup) (h : KnuthEq w1 w2) :
    rsWord w1 = rsWord w2 := by
  induction h with
  | refl => rfl
  | tail h12 hs ih =>
    have hperm : ∀ {a b}, KnuthEq a b → a.Perm b := by
      intro a b hab
      induction hab with
      | refl => exact List.Perm.refl _
      | tail _ s ihp => exact ihp.trans (knuthStep_perm s)
    have hnd2 : _ := (hperm h12).nodup_iff.mp hnd
    exact ih.trans (rsWord_knuthStep hnd2 hs)

/- #### Straight-tableau recovery: `rsWord (P.reverse.flatten) = P` -/

private def IsTab (P : List (List ℕ)) : Prop :=
  (∀ r ∈ P, r ≠ []) ∧
  (∀ r ∈ P, r.Pairwise (· < ·)) ∧
  (∀ (i j : ℕ) (hi : i + 1 < P.length) (hj : j < P[i + 1].length),
    ∃ hj' : j < P[i].length, P[i][j]'hj' < P[i + 1][j]'hj)

private lemma rowInsert_take_drop {r r0 : List ℕ} {k : ℕ}
    (hr : r.Pairwise (· < ·))
    (hcol : ∀ (j : ℕ) (hj0 : j < r0.length) (hj : j < r.length), r[j]'hj < r0[j]'hj0)
    (hk : k < r.length) :
    rowInsert (r.take k ++ r0.drop k) (r[k]'hk) =
      (r.take (k + 1) ++ r0.drop (k + 1),
        if h0 : k < r0.length then some (r0[k]'h0) else none) := by
  have hgt_take : ∀ a ∈ r.take k, a < r[k]'hk := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_take]
    rw [List.length_take] at hj
    have hjk : j < k := by omega
    exact List.pairwise_iff_getElem.mp hr j k (lt_trans hjk hk) hk hjk
  have hskip : ∀ (l1 l2 : List ℕ) (x : ℕ), (∀ a ∈ l1, a < x) →
      rowInsert (l1 ++ l2) x = (l1 ++ (rowInsert l2 x).1, (rowInsert l2 x).2) := by
    intro l1 l2 x hgt
    induction l1 with
    | nil => rfl
    | cons a as iha =>
      rw [List.cons_append, rowInsert_gt_head (not_lt_of_gt (hgt a (by simp)))]
      rw [iha (fun b hb => hgt b (by simp [hb]))]
      rfl
  rw [hskip _ _ _ hgt_take]
  rw [List.take_succ_eq_append_getElem hk]
  by_cases h0 : k < r0.length
  · rw [dif_pos h0, List.drop_eq_getElem_cons h0]
    rw [rowInsert_lt_head (hcol k h0 hk)]
    simp only [List.append_assoc, List.singleton_append]
  · rw [dif_neg h0]
    have hd1 : r0.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hd2 : r0.drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hd1, hd2]
    simp [rowInsert]

private lemma tabInsertList_row_over_tab {r : List ℕ} {P : List (List ℕ)}
    (hTab : IsTab (r :: P)) :
    tabInsertList P r = r :: P := by
  induction P generalizing r with
  | nil =>
    have hne : r ≠ [] := hTab.1 r (by simp)
    have hr : r.Pairwise (· < ·) := hTab.2.1 r (by simp)
    rcases r with _ | ⟨x, xs⟩
    · exact (hne rfl).elim
    rw [tabInsertList_cons]
    simp only [tabInsert]
    have hstep : ∀ (pre suf : List ℕ), pre ≠ [] → (pre ++ suf).Pairwise (· < ·) →
        tabInsertList [pre] suf = [pre ++ suf] := by
      intro pre suf hpre hpw
      induction suf generalizing pre with
      | nil => simp [tabInsertList]
      | cons y ys ihy =>
        rw [tabInsertList_cons]
        have hgt : ∀ a ∈ pre, a < y := by
          intro a ha
          have := (List.pairwise_append.mp hpw).2.2 a ha y (by simp)
          exact this
        simp only [tabInsert, rowInsert_gt_all hgt]
        have hpw' : ((pre ++ [y]) ++ ys).Pairwise (· < ·) := by simpa [List.append_assoc] using hpw
        simpa [List.append_assoc] using ihy (pre ++ [y]) (by simp) hpw'
    exact hstep [x] xs (by simp) (by simpa using hr)
  | cons r0 Ps ih =>
    have hr : r.Pairwise (· < ·) := hTab.2.1 r (by simp)
    have hP_tab : IsTab (r0 :: Ps) := by
      refine ⟨fun s hs => hTab.1 s (List.mem_cons_of_mem r hs),
        fun s hs => hTab.2.1 s (List.mem_cons_of_mem r hs), ?_⟩
      intro i j hi hj
      exact hTab.2.2 (i + 1) j (by simpa using Nat.succ_lt_succ hi) hj
    have hlen : r0.length ≤ r.length := by
      by_contra hlt
      have h0 : r.length < r0.length := by omega
      obtain ⟨hbad, _⟩ := hTab.2.2 0 r.length (by simp) h0
      exact lt_irrefl _ hbad
    have hcol : ∀ (j : ℕ) (hj0 : j < r0.length) (hj : j < r.length), r[j]'hj < r0[j]'hj0 := by
      intro j hj0 hj
      obtain ⟨_, hlt⟩ := hTab.2.2 0 j (by simp) hj0
      exact hlt
    have hinv : ∀ k ≤ r.length,
        tabInsertList (r0 :: Ps) (r.take k) =
          (r.take k ++ r0.drop k) :: tabInsertList Ps (r0.take k) := by
      intro k hk
      induction k with
      | zero => simp [tabInsertList]
      | succ k ihk =>
        have hklt : k < r.length := by omega
        rw [List.take_succ_eq_append_getElem hklt, tabInsertList_append, ihk (by omega),
          tabInsertList_cons, tabInsertList_nil]
        simp only [tabInsert]
        rw [rowInsert_take_drop hr hcol hklt]
        by_cases h0 : k < r0.length
        · rw [dif_pos h0]
          dsimp only
          rw [List.take_succ_eq_append_getElem h0, tabInsertList_append,
            tabInsertList_cons, tabInsertList_nil, List.take_succ_eq_append_getElem hklt]
        · rw [dif_neg h0]
          dsimp only
          have ht1 : r0.take (k + 1) = r0 := List.take_of_length_le (by omega)
          have ht2 : r0.take k = r0 := List.take_of_length_le (by omega)
          rw [ht1, ht2, List.take_succ_eq_append_getElem hklt]
    have hfull := hinv r.length le_rfl
    rw [List.take_length, List.drop_eq_nil_iff.mpr hlen, List.append_nil,
      List.take_of_length_le hlen] at hfull
    rw [hfull, ih hP_tab]

private lemma rsWord_readRow_straight {P : List (List ℕ)} (hTab : IsTab P) :
    rsWord P.reverse.flatten = P := by
  induction P with
  | nil => rfl
  | cons r Ps ih =>
    have hPs : IsTab Ps := by
      refine ⟨fun s hs => hTab.1 s (List.mem_cons_of_mem r hs),
        fun s hs => hTab.2.1 s (List.mem_cons_of_mem r hs), ?_⟩
      intro i j hi hj
      exact hTab.2.2 (i + 1) j (by simpa using Nat.succ_lt_succ hi) hj
    unfold rsWord
    rw [List.reverse_cons, List.flatten_append, List.flatten_singleton, tabInsertList_append]
    change tabInsertList (rsWord Ps.reverse.flatten) r = r :: Ps
    rw [ih hPs]
    exact tabInsertList_row_over_tab hTab

/- #### Four-Lemma Two-Row Vertical Slide Knuth Invariance -/

/-- Move a single small element `a` left past `[z] ++ B` when `a < z < B` and `B` is sorted. -/
private lemma knuth_bubble_one {z a : ℕ} {B : List ℕ}
    (hB : B.Pairwise (· < ·)) (haz : a < z) (hzB : ∀ w ∈ B, z < w) :
    KnuthEq (z :: B ++ [a]) (z :: a :: B) := by
  induction B using List.reverseRecOn with
  | nil => exact Relation.ReflTransGen.refl
  | append_singleton B' w ih =>
    have hB' : B'.Pairwise (· < ·) := (List.pairwise_append.mp hB).1
    have hlt_w : ∀ u ∈ B', u < w := fun u hu => (List.pairwise_append.mp hB).2.2 u hu w (by simp)
    have hzw : z < w := hzB w (by simp)
    have hzB' : ∀ u ∈ B', z < u := fun u hu => hzB u (by simp [hu])
    -- Pick the element `p` directly before `w` in `z :: B'` (either `z` or `B'.last`)
    cases B' using List.reverseRecOn with
    | nil =>
      -- `[z, w, a]` with `a < z < w` -> `[z, a, w]` by k2_sym!
      have hs := KnuthStep.k2_sym [] [] a z w haz hzw
      simpa using Relation.ReflTransGen.single hs
    | append_singleton B'' p =>
      have hp : z < p := hzB' p (by simp)
      have hpw : p < w := hlt_w p (by simp)
      have hap : a < p := lt_trans haz hp
      have hs : KnuthStep ((z :: B'') ++ [p, w, a] ++ []) ((z :: B'') ++ [p, a, w] ++ []) :=
        KnuthStep.k2_sym (z :: B'') [] a p w hap hpw
      have h1 : KnuthEq (z :: (B'' ++ [p] ++ [w]) ++ [a]) ((z :: (B'' ++ [p]) ++ [a]) ++ [w]) := by
        have hs' : KnuthEq ((z :: B'') ++ [p, w, a] ++ []) ((z :: B'') ++ [p, a, w] ++ []) :=
          Relation.ReflTransGen.single hs
        simpa [List.append_assoc] using hs'
      have h2 := knuthEq_append_right [w] (ih hB' hzB')
      exact h1.trans (by simpa [List.append_assoc] using h2)

/-- Interleave two equal-length lists `[q0, a0, q1, a1, ...]`. -/
private def interleave : List ℕ → List ℕ → List ℕ
  | q :: qs, a :: as => q :: a :: interleave qs as
  | _, _ => []

/-- `Q ++ A ~_K interleave Q A` when `|Q| = |A|`, `Q` strictly sorted, `A[i] < Q[i]`. -/
private lemma knuth_interleave {Q A : List ℕ}
    (hlen : Q.length = A.length)
    (hQ : Q.Pairwise (· < ·))
    (hlt : ∀ (i : ℕ) (h1 : i < Q.length) (h2 : i < A.length), A[i]'h2 < Q[i]'h1) :
    KnuthEq (Q ++ A) (interleave Q A) := by
  induction Q generalizing A with
  | nil =>
    cases A with
    | nil => exact Relation.ReflTransGen.refl
    | cons _ _ => simp at hlen
  | cons q0 Q' ih =>
    cases A with
    | nil => simp at hlen
    | cons a0 A' =>
      rw [List.pairwise_cons] at hQ
      have hlen' : Q'.length = A'.length := by simp at hlen; omega
      have ha0 : a0 < q0 := hlt 0 (by simp) (by simp)
      have hlt' : ∀ (i : ℕ) (h1 : i < Q'.length) (h2 : i < A'.length), A'[i]'h2 < Q'[i]'h1 :=
        fun i h1 h2 => hlt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      have h1 : KnuthEq ((q0 :: Q' ++ [a0]) ++ A') ((q0 :: a0 :: Q') ++ A') :=
        knuthEq_append_right A' (knuth_bubble_one hQ.2 ha0 hQ.1)
      have h2 : KnuthEq (q0 :: a0 :: (Q' ++ A')) (q0 :: a0 :: interleave Q' A') :=
        knuthEq_append_left [q0, a0] (ih hlen' hQ.2 hlt')
      have h1' : KnuthEq ((q0 :: Q') ++ (a0 :: A')) (q0 :: a0 :: (Q' ++ A')) := by
        simpa [List.append_assoc] using h1
      have h2' : KnuthEq (q0 :: a0 :: (Q' ++ A')) (interleave (q0 :: Q') (a0 :: A')) := by
        simpa [interleave] using h2
      exact h1'.trans h2'

/-- Half 1: `Q ++ [z] ++ A ~_K Q ++ A ++ [z]` when `|Q| = |A|`, `Q` sorted, `A[i] < Q[i]`, `Q < z`. -/
private lemma knuth_half1 {Q A : List ℕ} {z : ℕ}
    (hlen : Q.length = A.length)
    (hQ : Q.Pairwise (· < ·))
    (hlt : ∀ (i : ℕ) (h1 : i < Q.length) (h2 : i < A.length), A[i]'h2 < Q[i]'h1)
    (hQz : ∀ q ∈ Q, q < z) :
    KnuthEq (Q ++ [z] ++ A) (Q ++ A ++ [z]) := by
  have hmain : KnuthEq (Q ++ [z] ++ A) (interleave Q A ++ [z]) := by
    induction Q generalizing A with
    | nil =>
      cases A with
      | nil => exact Relation.ReflTransGen.refl
      | cons _ _ => simp at hlen
    | cons q0 Q' ih =>
      cases A with
      | nil => simp at hlen
      | cons a0 A' =>
        rw [List.pairwise_cons] at hQ
        have hlen' : Q'.length = A'.length := by simp at hlen; omega
        have ha0 : a0 < q0 := hlt 0 (by simp) (by simp)
        have hlt' : ∀ (i : ℕ) (h1 : i < Q'.length) (h2 : i < A'.length), A'[i]'h2 < Q'[i]'h1 :=
          fun i h1 h2 => hlt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        have hQz' : ∀ q ∈ Q', q < z := fun q hq => hQz q (List.mem_cons_of_mem q0 hq)
        have hQ'z_pw : (Q' ++ [z]).Pairwise (· < ·) :=
          List.pairwise_append.mpr ⟨hQ.2, List.pairwise_singleton _ _, fun q hq _ hw => by
            simp at hw; subst hw; exact hQz' q hq⟩
        have hq0_lt : ∀ w ∈ Q' ++ [z], q0 < w := by
          intro w hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact hQ.1 w h1
          · simp at h2; subst h2; exact hQz q0 (by simp)
        have h1 : KnuthEq ((q0 :: (Q' ++ [z]) ++ [a0]) ++ A') ((q0 :: a0 :: (Q' ++ [z])) ++ A') :=
          knuthEq_append_right A' (knuth_bubble_one hQ'z_pw ha0 hq0_lt)
        have h2 : KnuthEq ([q0, a0] ++ (Q' ++ [z] ++ A')) ([q0, a0] ++ (interleave Q' A' ++ [z])) :=
          knuthEq_append_left [q0, a0] (ih hlen' hQ.2 hlt' hQz')
        have h1' : KnuthEq ((q0 :: Q') ++ [z] ++ (a0 :: A')) ([q0, a0] ++ (Q' ++ [z] ++ A')) := by
          simpa [List.append_assoc] using h1
        have h2' : KnuthEq ([q0, a0] ++ (Q' ++ [z] ++ A')) (interleave (q0 :: Q') (a0 :: A') ++ [z]) := by
          simpa [interleave, List.append_assoc] using h2
        exact h1'.trans h2'
  exact hmain.trans (knuthEq_append_right [z] (knuthEq_symm (knuth_interleave hlen hQ hlt)))

/-- Order-duality of Knuth equivalence: reversing and reflecting `x ↦ M - x` preserves `KnuthEq`. -/
private lemma knuthStep_rev_sub {M : ℕ} {w1 w2 : List ℕ}
    (hbd : ∀ x ∈ w1, x ≤ M) (hs : KnuthStep w1 w2) :
    KnuthStep (w1.reverse.map (M - ·)) (w2.reverse.map (M - ·)) := by
  cases hs with
  | k1 u v x y z hxy hyz =>
    have hx : x ≤ M := hbd x (by simp)
    have hy : y ≤ M := hbd y (by simp)
    have hz : z ≤ M := hbd z (by simp)
    have h1 : M - z < M - y := by omega
    have h2 : M - y < M - x := by omega
    simpa [List.reverse_append, List.reverse_cons, List.reverse_nil, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc] using
      KnuthStep.k2 (v.reverse.map (M - ·)) (u.reverse.map (M - ·)) (M - z) (M - y) (M - x) h1 h2
  | k1_sym u v x y z hxy hyz =>
    have hx : x ≤ M := hbd x (by simp)
    have hy : y ≤ M := hbd y (by simp)
    have hz : z ≤ M := hbd z (by simp)
    have h1 : M - z < M - y := by omega
    have h2 : M - y < M - x := by omega
    simpa [List.reverse_append, List.reverse_cons, List.reverse_nil, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc] using
      KnuthStep.k2_sym (v.reverse.map (M - ·)) (u.reverse.map (M - ·)) (M - z) (M - y) (M - x) h1 h2
  | k2 u v x y z hxy hyz =>
    have hx : x ≤ M := hbd x (by simp)
    have hy : y ≤ M := hbd y (by simp)
    have hz : z ≤ M := hbd z (by simp)
    have h1 : M - z < M - y := by omega
    have h2 : M - y < M - x := by omega
    simpa [List.reverse_append, List.reverse_cons, List.reverse_nil, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc] using
      KnuthStep.k1 (v.reverse.map (M - ·)) (u.reverse.map (M - ·)) (M - z) (M - y) (M - x) h1 h2
  | k2_sym u v x y z hxy hyz =>
    have hx : x ≤ M := hbd x (by simp)
    have hy : y ≤ M := hbd y (by simp)
    have hz : z ≤ M := hbd z (by simp)
    have h1 : M - z < M - y := by omega
    have h2 : M - y < M - x := by omega
    simpa [List.reverse_append, List.reverse_cons, List.reverse_nil, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc] using
      KnuthStep.k1_sym (v.reverse.map (M - ·)) (u.reverse.map (M - ·)) (M - z) (M - y) (M - x) h1 h2

private lemma knuthEq_rev_sub {M : ℕ} {w1 w2 : List ℕ}
    (hbd : ∀ x ∈ w1, x ≤ M) (h : KnuthEq w1 w2) :
    KnuthEq (w1.reverse.map (M - ·)) (w2.reverse.map (M - ·)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h12 hs ih =>
    have hperm : ∀ {a b}, KnuthEq a b → a.Perm b := by
      intro a b hab
      induction hab with
      | refl => exact List.Perm.refl _
      | tail _ s ihp => exact ihp.trans (knuthStep_perm s)
    have hbd2 : ∀ x ∈ _, x ≤ M := fun x hx => hbd x ((hperm h12).mem_iff.mpr hx)
    exact ih.tail (knuthStep_rev_sub hbd2 hs)

/-- Half 2 (order-dual of Half 1): `[z] ++ B ++ U ~_K B ++ [z] ++ U` when `|B| = |U|`,
    `U` sorted, `U[i] < B[i]`, `z < U`. -/
private lemma knuth_half2 {B U : List ℕ} {z : ℕ}
    (hlen : B.length = U.length)
    (hU : U.Pairwise (· < ·))
    (hlt : ∀ (i : ℕ) (h1 : i < B.length) (h2 : i < U.length), U[i]'h2 < B[i]'h1)
    (hzU : ∀ u ∈ U, z < u) :
    KnuthEq ([z] ++ B ++ U) (B ++ [z] ++ U) := by
  let L := [z] ++ B ++ U
  let M := L.foldl max 0 + 1
  have hltM : ∀ x ∈ L, x < M := by
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a as iha =>
        intro acc
        obtain ⟨h1, h2⟩ := iha (max acc a)
        refine ⟨le_trans (le_max_left acc a) h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | has
        · exact le_trans (le_max_right acc x) h1
        · exact h2 x has
    intro x hx
    exact Nat.lt_succ_of_le ((hfold L 0).2 x hx)
  have hB_ltM : ∀ x ∈ B, x < M := fun x hx => hltM x (by simp [L, hx])
  have hU_ltM : ∀ x ∈ U, x < M := fun x hx => hltM x (by simp [L, hx])
  have hz_ltM : z < M := hltM z (by simp [L])
  let Q' := U.reverse.map (M - ·)
  let A' := B.reverse.map (M - ·)
  have hlen' : Q'.length = A'.length := by simp [Q', A', hlen]
  have hQ' : Q'.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Q', List.length_map, List.length_reverse] at hi hj
    simp only [Q', List.getElem_map, List.getElem_reverse]
    have hlt_orig := List.pairwise_iff_getElem.mp hU (U.length - 1 - j) (U.length - 1 - i) (by omega) (by omega) (by omega)
    have hmem_i : U[U.length - 1 - i]'(by omega) ∈ U := List.getElem_mem _
    have hM1 := hU_ltM _ hmem_i
    omega
  have hlt' : ∀ (i : ℕ) (h1 : i < Q'.length) (h2 : i < A'.length), A'[i]'h2 < Q'[i]'h1 := by
    intro i h1 h2
    simp only [Q', A', List.length_map, List.length_reverse] at h1 h2
    simp only [Q', A', List.getElem_map, List.getElem_reverse]
    have hidx : B.length - 1 - i = U.length - 1 - i := by omega
    have horig := hlt (U.length - 1 - i) (by omega) (by omega)
    have hmb : B[B.length - 1 - i]'(by omega) ∈ B := List.getElem_mem _
    have hMb := hB_ltM _ hmb
    have heqB : B[B.length - 1 - i]'(by omega) = B[U.length - 1 - i]'(by omega) := by
      congr 1
    rw [heqB] at hMb ⊢
    omega
  have hQz' : ∀ q ∈ Q', q < M - z := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_reverse] at hu
    have := hzU u hu
    have := hU_ltM u hu
    omega
  have hdual := knuthEq_symm (knuth_half1 hlen' hQ' hlt' hQz')
  have hbd_dual : ∀ x ∈ Q' ++ A' ++ [M - z], x ≤ M := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton, Q', A', List.mem_map, List.mem_reverse] at hx
    rcases hx with (⟨u, _, rfl⟩ | ⟨b, _, rfl⟩) | rfl <;> omega
  have hback := knuthEq_rev_sub (M := M) hbd_dual hdual
  have hinv_list : ∀ l : List ℕ, (∀ x ∈ l, x < M) →
      ((l.reverse.map (M - ·)).reverse.map (M - ·)) = l := by
    intro l hl
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    induction l with
    | nil => rfl
    | cons a as ihl =>
      simp only [List.map_cons, Function.comp_apply]
      have ha : a < M := hl a (by simp)
      exact congrArg₂ List.cons (by omega) (ihl (fun x hx => hl x (List.mem_cons_of_mem a hx)))
  have h1 : (Q' ++ A' ++ [M - z]).reverse.map (M - ·) = [z] ++ B ++ U := by
    simp only [Q', A', List.reverse_append, List.map_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [hinv_list B hB_ltM, hinv_list U hU_ltM]
    have : M - (M - z) = z := by omega
    simp [this]
  have h2 : (Q' ++ [M - z] ++ A').reverse.map (M - ·) = B ++ [z] ++ U := by
    simp only [Q', A', List.reverse_append, List.map_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [hinv_list B hB_ltM, hinv_list U hU_ltM]
    have : M - (M - z) = z := by omega
    simp [this]
  rw [h1, h2] at hback
  exact hback

/-- Swap `A` and `B` behind `Q`: `Q ++ A ++ B ~_K Q ++ B ++ A` when `|Q| = |A|`,
    `Q, B` sorted, `A[i] < Q[i]`, `Q < B`. -/
private lemma knuth_swap_QR {Q A B : List ℕ}
    (hlen : Q.length = A.length)
    (hQ : Q.Pairwise (· < ·))
    (hB : B.Pairwise (· < ·))
    (hlt : ∀ (i : ℕ) (h1 : i < Q.length) (h2 : i < A.length), A[i]'h2 < Q[i]'h1)
    (hQB : ∀ q ∈ Q, ∀ w ∈ B, q < w) :
    KnuthEq (Q ++ A ++ B) (Q ++ B ++ A) := by
  induction B generalizing Q with
  | nil => simp; exact Relation.ReflTransGen.refl
  | cons w B' ih =>
    rw [List.pairwise_cons] at hB
    have hQw : ∀ q ∈ Q, q < w := fun q hq => hQB q hq w (by simp)
    have h1 : KnuthEq ((Q ++ A ++ [w]) ++ B') ((Q ++ [w] ++ A) ++ B') :=
      knuthEq_append_right B' (knuthEq_symm (knuth_half1 hlen hQ hlt hQw))
    cases Q with
    | nil =>
      cases A with
      | nil => simp; exact Relation.ReflTransGen.refl
      | cons _ _ => simp at hlen
    | cons q0 Q' =>
      rw [List.pairwise_cons] at hQ
      let Q1 := Q' ++ [w]
      have hlen1 : Q1.length = A.length := by simp [Q1] at *; omega
      have hQ1 : Q1.Pairwise (· < ·) :=
        List.pairwise_append.mpr ⟨hQ.2, List.pairwise_singleton _ _, fun q hq _ hu => by
          simp at hu; subst hu; exact hQw q (List.mem_cons_of_mem q0 hq)⟩
      have hlt1 : ∀ (i : ℕ) (h1 : i < Q1.length) (h2 : i < A.length), A[i]'h2 < Q1[i]'h1 := by
        intro i hi1 hi2
        have hiQ : i < (q0 :: Q').length := by omega
        have horig := hlt i hiQ hi2
        by_cases hlt' : i < Q'.length
        · have hget : Q1[i]'hi1 = Q'[i]'hlt' := List.getElem_append_left hlt'
          rw [hget]
          have hpair := List.pairwise_iff_getElem.mp (List.pairwise_cons.mpr hQ) i (i + 1) hiQ (Nat.succ_lt_succ hlt') (by omega)
          exact lt_trans horig hpair
        · have hi_eq : i = Q'.length := by simp [Q1] at hi1; omega
          have hget : Q1[i]'hi1 = w := by
            simp only [Q1, List.getElem_append_right (by omega : Q'.length ≤ i)]
            have : i - Q'.length = 0 := by omega
            simp [this]
          rw [hget]
          have hmem : (q0 :: Q')[i]'hiQ ∈ q0 :: Q' := List.getElem_mem _
          exact lt_trans horig (hQw _ hmem)
      have hQ1B' : ∀ q ∈ Q1, ∀ u ∈ B', q < u := by
        intro q hq u hu
        rcases List.mem_append.mp hq with hq' | hqw
        · exact hQB q (List.mem_cons_of_mem q0 hq') u (List.mem_cons_of_mem w hu)
        · simp at hqw; subst hqw; exact hB.1 u hu
      have h2 : KnuthEq ([q0] ++ (Q1 ++ A ++ B')) ([q0] ++ (Q1 ++ B' ++ A)) :=
        knuthEq_append_left [q0] (ih hlen1 hQ1 hB.2 hlt1 hQ1B')
      have h1' : KnuthEq ((q0 :: Q') ++ A ++ (w :: B')) ([q0] ++ (Q1 ++ A ++ B')) := by
        simpa [Q1, List.append_assoc] using h1
      have h2' : KnuthEq ([q0] ++ (Q1 ++ A ++ B')) ((q0 :: Q') ++ (w :: B') ++ A) := by
        simpa [Q1, List.append_assoc] using h2
      exact h1'.trans h2'

/-- Full 2-row vertical slide Knuth invariance:
    `P ++ Q ++ [z] ++ RB ++ LA ++ U ++ V ~_K P ++ Q ++ RB ++ LA ++ [z] ++ U ++ V`. -/
private lemma knuth_two_row_slide {P Q RB LA U V : List ℕ} {z : ℕ}
    (hlenL : Q.length = LA.length)
    (hlenR : RB.length = U.length)
    (hQ : Q.Pairwise (· < ·))
    (hRB : RB.Pairwise (· < ·))
    (hU : U.Pairwise (· < ·))
    (hltL : ∀ (i : ℕ) (h1 : i < Q.length) (h2 : i < LA.length), LA[i]'h2 < Q[i]'h1)
    (hltR : ∀ (i : ℕ) (h1 : i < RB.length) (h2 : i < U.length), U[i]'h2 < RB[i]'h1)
    (hQz : ∀ q ∈ Q, q < z)
    (hzRB : ∀ w ∈ RB, z < w)
    (hzU : ∀ u ∈ U, z < u) :
    KnuthEq (P ++ Q ++ [z] ++ RB ++ LA ++ U ++ V)
            (P ++ Q ++ RB ++ LA ++ [z] ++ U ++ V) := by
  have hzRB_pw : (z :: RB).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hzRB, hRB⟩
  have hQ_zRB : ∀ q ∈ Q, ∀ w ∈ z :: RB, q < w := by
    intro q hq w hw
    rcases List.mem_cons.mp hw with rfl | hwr
    · exact hQz q hq
    · exact lt_trans (hQz q hq) (hzRB w hwr)
  have hQ_RB : ∀ q ∈ Q, ∀ w ∈ RB, q < w := fun q hq w hw => hQ_zRB q hq w (List.mem_cons_of_mem z hw)
  have hs1 : KnuthEq (Q ++ (z :: RB) ++ LA) (Q ++ LA ++ (z :: RB)) :=
    knuthEq_symm (knuth_swap_QR hlenL hQ hzRB_pw hltL hQ_zRB)
  have hs2 : KnuthEq ([z] ++ RB ++ U) (RB ++ [z] ++ U) :=
    knuth_half2 hlenR hU hltR hzU
  have hs3 : KnuthEq (Q ++ LA ++ RB) (Q ++ RB ++ LA) :=
    knuth_swap_QR hlenL hQ hRB hltL hQ_RB
  have h1 : KnuthEq (Q ++ [z] ++ RB ++ LA ++ U) (Q ++ LA ++ [z] ++ RB ++ U) := by
    have := knuthEq_append_right U hs1
    simpa [List.append_assoc] using this
  have h2 : KnuthEq (Q ++ LA ++ [z] ++ RB ++ U) (Q ++ LA ++ RB ++ [z] ++ U) := by
    have := knuthEq_append_left (Q ++ LA) hs2
    simpa [List.append_assoc] using this
  have h3 : KnuthEq (Q ++ LA ++ RB ++ [z] ++ U) (Q ++ RB ++ LA ++ [z] ++ U) := by
    have := knuthEq_append_right ([z] ++ U) hs3
    simpa [List.append_assoc] using this
  have hmid := (h1.trans h2).trans h3
  have hwrap := knuthEq_append_left P (knuthEq_append_right V hmid)
  simpa [List.append_assoc] using hwrap

/- ### Section 2: YoungDiagram Corners, Skew/Holed SYTs, and Atomic JDT Slides -/

open scoped Classical

private lemma cell_lt_card {d : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ d) :
    p.1 < d.card ∧ p.2 < d.card := by
  refine ⟨row_lt_card hp, ?_⟩
  have htr : (p.2, p.1) ∈ d.transpose := YoungDiagram.mem_transpose.mpr hp
  have h1 := row_lt_card htr
  have hc : d.transpose.card = d.card := by
    simp [YoungDiagram.card, YoungDiagram.transpose, Equiv.finsetCongr_apply]
  omega

private lemma card_transpose (d : YoungDiagram) : d.transpose.card = d.card := by
  simp [YoungDiagram.card, YoungDiagram.transpose, Equiv.finsetCongr_apply]

private lemma card_sdiff_transpose (a c : YoungDiagram) :
    (c.transpose.cells \ a.transpose.cells).card = (c.cells \ a.cells).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_transpose, YoungDiagram.mem_transpose] at hp
    exact Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hp.1,
      fun h => hp.2 ((YoungDiagram.mem_cells _).mp h)⟩
  · intro p _ q _ hEq
    exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
  · intro p hp
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hp
    refine ⟨(p.2, p.1), Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_transpose.mpr hp.1),
      fun h => hp.2 (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp h))⟩, rfl⟩

/-- Outer corner of a Young diagram `d`: a cell in `d` whose south and east neighbors are outside `d`. -/
private def IsCorner (d : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  p ∈ d ∧ (p.1 + 1, p.2) ∉ d ∧ (p.1, p.2 + 1) ∉ d

/-- Addable corner of a Young diagram `d`: a cell outside `d` whose north and west neighbors (when in bounds) lie in `d`. -/
private def IsAddable (d : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  p ∉ d ∧ (p.1 = 0 ∨ (p.1 - 1, p.2) ∈ d) ∧ (p.2 = 0 ∨ (p.1, p.2 - 1) ∈ d)

private noncomputable def eraseCorner (d : YoungDiagram) (p : ℕ × ℕ) (hp : IsCorner d p) : YoungDiagram :=
  { cells := d.cells.erase p
    isLowerSet := by
      intro x y hxy hy
      rw [Finset.mem_coe, Finset.mem_erase] at hy ⊢
      refine ⟨?_, d.isLowerSet hxy hy.2⟩
      intro hxp
      subst hxp
      rcases lt_or_eq_of_le hxy.1 with h1 | h1
      · exact hp.2.1 (d.up_left_mem (by omega) hxy.2 ((YoungDiagram.mem_cells _).mp hy.2))
      · rcases lt_or_eq_of_le hxy.2 with h2 | h2
        · exact hp.2.2 (d.up_left_mem hxy.1 (by omega) ((YoungDiagram.mem_cells _).mp hy.2))
        · exact hy.1 (Prod.ext h1.symm h2.symm) }

private noncomputable def insertCorner (d : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddable d p) : YoungDiagram :=
  { cells := insert p d.cells
    isLowerSet := by
      intro x y hxy hy
      rw [Finset.mem_coe, Finset.mem_insert] at hy ⊢
      rcases hy with rfl | hyd
      · by_cases hEq : y = x
        · exact Or.inl hEq
        · right
          rcases lt_or_eq_of_le hxy.1 with h1 | h1
          · rcases hp.2.1 with h0 | hm
            · omega
            · exact (YoungDiagram.mem_cells _).mpr (d.up_left_mem (by omega) hxy.2 hm)
          · rcases lt_or_eq_of_le hxy.2 with h2 | h2
            · rcases hp.2.2 with h0 | hm
              · omega
              · exact (YoungDiagram.mem_cells _).mpr (d.up_left_mem hxy.1 (by omega) hm)
            · exact (hEq (Prod.ext h1 h2)).elim
      · exact Or.inr (d.isLowerSet hxy hyd) }

private lemma mem_eraseCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) {x : ℕ × ℕ} :
    x ∈ eraseCorner d p hp ↔ x ≠ p ∧ x ∈ d := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  exact Finset.mem_erase

private lemma mem_insertCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddable d p) {x : ℕ × ℕ} :
    x ∈ insertCorner d p hp ↔ x = p ∨ x ∈ d := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  exact Finset.mem_insert

private lemma card_eraseCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) :
    (eraseCorner d p hp).card + 1 = d.card := by
  change (d.cells.erase p).card + 1 = d.cells.card
  exact Finset.card_erase_add_one ((YoungDiagram.mem_cells _).mpr hp.1)

private lemma card_insertCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddable d p) :
    (insertCorner d p hp).card = d.card + 1 := by
  change (insert p d.cells).card = d.cells.card + 1
  exact Finset.card_insert_of_notMem (fun h => hp.1 ((YoungDiagram.mem_cells _).mp h))

private lemma eraseCorner_le {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) :
    eraseCorner d p hp ≤ d := fun _ hx => ((mem_eraseCorner hp).mp hx).2

private lemma le_insertCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddable d p) :
    d ≤ insertCorner d p hp := fun _ hx => (mem_insertCorner hp).mpr (Or.inr hx)

private lemma isAddable_eraseCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) :
    IsAddable (eraseCorner d p hp) p := by
  refine ⟨fun h => ((mem_eraseCorner hp).mp h).1 rfl, ?_, ?_⟩
  · by_cases h0 : p.1 = 0
    · exact Or.inl h0
    · exact Or.inr ((mem_eraseCorner hp).mpr ⟨fun h => by have := (Prod.mk.inj h).1; omega,
        d.up_left_mem (Nat.sub_le _ _) le_rfl hp.1⟩)
  · by_cases h0 : p.2 = 0
    · exact Or.inl h0
    · exact Or.inr ((mem_eraseCorner hp).mpr ⟨fun h => by have := (Prod.mk.inj h).2; omega,
        d.up_left_mem le_rfl (Nat.sub_le _ _) hp.1⟩)

private lemma isCorner_insertCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddable d p) :
    IsCorner (insertCorner d p hp) p := by
  refine ⟨(mem_insertCorner hp).mpr (Or.inl rfl), ?_, ?_⟩
  · intro h
    rcases (mem_insertCorner hp).mp h with hEq | hd
    · have := (Prod.mk.inj hEq).1; omega
    · exact hp.1 (d.up_left_mem (Nat.le_succ _) le_rfl hd)
  · intro h
    rcases (mem_insertCorner hp).mp h with hEq | hd
    · have := (Prod.mk.inj hEq).2; omega
    · exact hp.1 (d.up_left_mem le_rfl (Nat.le_succ _) hd)

private lemma insertCorner_eraseCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) :
    insertCorner (eraseCorner d p hp) p (isAddable_eraseCorner hp) = d := by
  ext x
  simp only [YoungDiagram.mem_cells]
  rw [mem_insertCorner, mem_eraseCorner]
  by_cases h : x = p
  · subst h; simp [hp.1]
  · simp [h]

private lemma eraseCorner_insertCorner {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddable d p) :
    eraseCorner (insertCorner d p hp) p (isCorner_insertCorner hp) = d := by
  ext x
  simp only [YoungDiagram.mem_cells]
  rw [mem_eraseCorner, mem_insertCorner]
  by_cases h : x = p
  · subst h; simp [hp.1]
  · simp [h]

private lemma isCorner_transpose {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) :
    IsCorner d.transpose (p.2, p.1) := by
  refine ⟨YoungDiagram.mem_transpose.mpr hp.1, ?_, ?_⟩
  · intro h; exact hp.2.2 (YoungDiagram.mem_transpose.mp h)
  · intro h; exact hp.2.1 (YoungDiagram.mem_transpose.mp h)

private lemma eraseCorner_transpose {d : YoungDiagram} {p : ℕ × ℕ} (hp : IsCorner d p) :
    (eraseCorner d p hp).transpose = eraseCorner d.transpose (p.2, p.1) (isCorner_transpose hp) := by
  rcases p with ⟨p1, p2⟩
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_eraseCorner, Prod.swap,
    ne_eq, Prod.mk.injEq]
  tauto

/-- Skew SYT represented as a total function `ℕ × ℕ → ℕ` supported on `c \ a` (zero outside). -/
private def IsSkewSYT (a c : YoungDiagram) (S : ℕ × ℕ → ℕ) : Prop :=
  a ≤ c ∧
  (∀ p, p ∉ c.cells \ a.cells → S p = 0) ∧
  (∀ p ∈ c.cells \ a.cells, S p < (c.cells \ a.cells).card) ∧
  (∀ p ∈ c.cells \ a.cells, ∀ q ∈ c.cells \ a.cells, S p = S q → p = q) ∧
  (∀ p ∈ c.cells \ a.cells, ∀ q ∈ c.cells \ a.cells, p.1 = q.1 → p.2 < q.2 → S p < S q) ∧
  (∀ p ∈ c.cells \ a.cells, ∀ q ∈ c.cells \ a.cells, p.2 = q.2 → p.1 < q.1 → S p < S q)

/-- Holed skew SYT on `c \ a` with one empty hole `h ∈ c \ a` (`S` is zero outside `(c \ a).erase h`). -/
private def IsHoledSYT (a c : YoungDiagram) (h : ℕ × ℕ) (S : ℕ × ℕ → ℕ) : Prop :=
  a ≤ c ∧
  h ∈ c.cells \ a.cells ∧
  (∀ p, p ∉ (c.cells \ a.cells).erase h → S p = 0) ∧
  (∀ p ∈ (c.cells \ a.cells).erase h, S p < ((c.cells \ a.cells).erase h).card) ∧
  (∀ p ∈ (c.cells \ a.cells).erase h, ∀ q ∈ (c.cells \ a.cells).erase h, S p = S q → p = q) ∧
  (∀ p ∈ (c.cells \ a.cells).erase h, ∀ q ∈ (c.cells \ a.cells).erase h,
    p.1 = q.1 → p.2 < q.2 → S p < S q) ∧
  (∀ p ∈ (c.cells \ a.cells).erase h, ∀ q ∈ (c.cells \ a.cells).erase h,
    p.2 = q.2 → p.1 < q.1 → S p < S q)

private def transS (S : ℕ × ℕ → ℕ) : ℕ × ℕ → ℕ := fun p => S (p.2, p.1)

private lemma transS_transS (S : ℕ × ℕ → ℕ) : transS (transS S) = S := rfl

private lemma isSkewSYT_transpose {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) : IsSkewSYT a.transpose c.transpose (transS S) := by
  obtain ⟨hac, hzero, hlt, hinj, hrow, hcol⟩ := hS
  have hmem : ∀ p : ℕ × ℕ, p ∈ c.transpose.cells \ a.transpose.cells ↔
      (p.2, p.1) ∈ c.cells \ a.cells := fun p => by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap]
  refine ⟨YoungDiagram.transpose_le_iff.mpr hac, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact hzero (p.2, p.1) (fun h => hp ((hmem p).mpr h))
  · intro p hp; rw [card_sdiff_transpose]; exact hlt (p.2, p.1) ((hmem p).mp hp)
  · intro p hp q hq hEq
    have := hinj (p.2, p.1) ((hmem p).mp hp) (q.2, q.1) ((hmem q).mp hq) hEq
    exact Prod.ext (Prod.mk.inj this).2 (Prod.mk.inj this).1
  · intro p hp q hq h1 h2
    exact hcol (p.2, p.1) ((hmem p).mp hp) (q.2, q.1) ((hmem q).mp hq) h1 h2
  · intro p hp q hq h1 h2
    exact hrow (p.2, p.1) ((hmem p).mp hp) (q.2, q.1) ((hmem q).mp hq) h1 h2

private lemma isHoledSYT_transpose {a c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) :
    IsHoledSYT a.transpose c.transpose (h.2, h.1) (transS S) := by
  obtain ⟨hac, hh, hzero, hlt, hinj, hrow, hcol⟩ := hS
  have hmem : ∀ p : ℕ × ℕ, p ∈ c.transpose.cells \ a.transpose.cells ↔
      (p.2, p.1) ∈ c.cells \ a.cells := fun p => by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap]
  have hmemE : ∀ p : ℕ × ℕ, p ∈ (c.transpose.cells \ a.transpose.cells).erase (h.2, h.1) ↔
      (p.2, p.1) ∈ (c.cells \ a.cells).erase h := fun p => by
    simp only [Finset.mem_erase, hmem]
    constructor
    · rintro ⟨hne, hm⟩; exact ⟨fun e => hne (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1), hm⟩
    · rintro ⟨hne, hm⟩; exact ⟨fun e => hne (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1), hm⟩
  have hcardE : ((c.transpose.cells \ a.transpose.cells).erase (h.2, h.1)).card =
      ((c.cells \ a.cells).erase h).card := by
    rw [Finset.card_erase_of_mem ((hmem (h.2, h.1)).mpr hh), Finset.card_erase_of_mem hh,
      card_sdiff_transpose]
  refine ⟨YoungDiagram.transpose_le_iff.mpr hac, (hmem (h.2, h.1)).mpr hh, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact hzero (p.2, p.1) (fun hm => hp ((hmemE p).mpr hm))
  · intro p hp; rw [hcardE]; exact hlt (p.2, p.1) ((hmemE p).mp hp)
  · intro p hp q hq hEq
    have := hinj (p.2, p.1) ((hmemE p).mp hp) (q.2, q.1) ((hmemE q).mp hq) hEq
    exact Prod.ext (Prod.mk.inj this).2 (Prod.mk.inj this).1
  · intro p hp q hq h1 h2
    exact hcol (p.2, p.1) ((hmemE p).mp hp) (q.2, q.1) ((hmemE q).mp hq) h1 h2
  · intro p hp q hq h1 h2
    exact hrow (p.2, p.1) ((hmemE p).mp hp) (q.2, q.1) ((hmemE q).mp hq) h1 h2

/-- Surjectivity onto `Finset.range D.card` from injectivity + bound `< D.card`. -/
private lemma isSkewSYT_surj {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {k : ℕ} (hk : k < (c.cells \ a.cells).card) :
    ∃ p ∈ c.cells \ a.cells, S p = k := by
  have himg : (c.cells \ a.cells).image S = Finset.range (c.cells \ a.cells).card := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hS.2.2.1 p hp)
    · rw [Finset.card_image_of_injOn (fun p hp q hq h => hS.2.2.2.1 p hp q hq h), Finset.card_range]
  have hmem : k ∈ (c.cells \ a.cells).image S := himg ▸ Finset.mem_range.mpr hk
  exact Finset.mem_image.mp hmem

/-- Open a hole at an inner corner `p` of `a`, turning a skew SYT on `(a, c)` into a holed SYT on `(a \ {p}, c)`. -/
private lemma openHole_isHoledSYT {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {p : ℕ × ℕ} (hp : IsCorner a p) :
    IsHoledSYT (eraseCorner a p hp) c p S := by
  have hle : eraseCorner a p hp ≤ c := (eraseCorner_le hp).trans hS.1
  have hpc : p ∈ c.cells \ (eraseCorner a p hp).cells := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_eraseCorner]
    exact ⟨hS.1 hp.1, fun h => h.1 rfl⟩
  have hEq : (c.cells \ (eraseCorner a p hp).cells).erase p = c.cells \ a.cells := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
    by_cases hxp : x = p
    · subst hxp; simp [hp.1]
    · simp [hxp]
  refine ⟨hle, hpc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hS.2.1
  · rw [hEq]; exact hS.2.2.1
  · rw [hEq]; exact hS.2.2.2.1
  · rw [hEq]; exact hS.2.2.2.2.1
  · rw [hEq]; exact hS.2.2.2.2.2

/-- Close a hole at an outer corner `q` of `c`, turning a holed SYT on `(a, c)` into a skew SYT on `(a, c \ {q})`. -/
private lemma closeHole_isSkewSYT {a c : YoungDiagram} {q : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c q S) (hq : IsCorner c q) :
    IsSkewSYT a (eraseCorner c q hq) S := by
  have hqa : q ∉ a := fun h => (Finset.mem_sdiff.mp hS.2.1).2 ((YoungDiagram.mem_cells _).mpr h)
  have hle : a ≤ eraseCorner c q hq := fun x hx =>
    (mem_eraseCorner hq).mpr ⟨fun h => hqa (h ▸ hx), hS.1 hx⟩
  have hEq : (eraseCorner c q hq).cells \ a.cells = (c.cells \ a.cells).erase q := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
    tauto
  refine ⟨hle, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hS.2.2.1
  · rw [hEq]; exact hS.2.2.2.1
  · rw [hEq]; exact hS.2.2.2.2.1
  · rw [hEq]; exact hS.2.2.2.2.2.1
  · rw [hEq]; exact hS.2.2.2.2.2.2

/-- Open a hole at an outer addable corner `x` of `c` (for `slideOut`). -/
private lemma openOuterHole_isHoledSYT {b c : YoungDiagram} {Q : ℕ × ℕ → ℕ}
    (hQ : IsSkewSYT b c Q) {x : ℕ × ℕ} (hx : IsAddable c x) :
    IsHoledSYT b (insertCorner c x hx) x Q := by
  have hxb : x ∉ b := fun h => hx.1 (hQ.1 h)
  have hle : b ≤ insertCorner c x hx := hQ.1.trans (le_insertCorner hx)
  have hxm : x ∈ (insertCorner c x hx).cells \ b.cells := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_insertCorner]
    exact ⟨Or.inl rfl, hxb⟩
  have hEq : ((insertCorner c x hx).cells \ b.cells).erase x = c.cells \ b.cells := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_insertCorner]
    by_cases hpx : p = x
    · subst hpx; simp [hx.1]
    · simp [hpx]
  refine ⟨hle, hxm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hQ.2.1
  · rw [hEq]; exact hQ.2.2.1
  · rw [hEq]; exact hQ.2.2.2.1
  · rw [hEq]; exact hQ.2.2.2.2.1
  · rw [hEq]; exact hQ.2.2.2.2.2

/-- Close a hole at an inner addable corner `p` of `b` (end of `slideOut`). -/
private lemma closeInnerHole_isSkewSYT {b c : YoungDiagram} {p : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT b c p Q) (hp : IsAddable b p) :
    IsSkewSYT (insertCorner b p hp) c Q := by
  have hpc : p ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hQ.2.1).1
  have hle : insertCorner b p hp ≤ c := fun x hx => by
    rcases (mem_insertCorner hp).mp hx with rfl | hb
    · exact hpc
    · exact hQ.1 hb
  have hEq : c.cells \ (insertCorner b p hp).cells = (c.cells \ b.cells).erase p := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_insertCorner]
    tauto
  refine ⟨hle, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hQ.2.2.1
  · rw [hEq]; exact hQ.2.2.2.1
  · rw [hEq]; exact hQ.2.2.2.2.1
  · rw [hEq]; exact hQ.2.2.2.2.2.1
  · rw [hEq]; exact hQ.2.2.2.2.2.2

/-- Atomic inward jeu de taquin step: move hole `h` one step south or east. -/
private noncomputable def stepIn (c : YoungDiagram) (h : ℕ × ℕ) (S : ℕ × ℕ → ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ → ℕ) :=
  let d := (h.1 + 1, h.2)
  let r := (h.1, h.2 + 1)
  if d ∈ c ∧ r ∈ c then
    let nxt := if S d < S r then d else r
    (nxt, Function.update (Function.update S h (S nxt)) nxt 0)
  else if d ∈ c then
    (d, Function.update (Function.update S h (S d)) d 0)
  else if r ∈ c then
    (r, Function.update (Function.update S h (S r)) r 0)
  else
    (h, S)

/-- Atomic outward jeu de taquin step: move hole `z` one step north or west. -/
private noncomputable def stepOut (a : YoungDiagram) (z : ℕ × ℕ) (Q : ℕ × ℕ → ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ → ℕ) :=
  let hasU := 0 < z.1 ∧ (z.1 - 1, z.2) ∉ a
  let hasL := 0 < z.2 ∧ (z.1, z.2 - 1) ∉ a
  let u := (z.1 - 1, z.2)
  let le := (z.1, z.2 - 1)
  if hasU ∧ hasL then
    let nxt := if Q le < Q u then u else le
    (nxt, Function.update (Function.update Q z (Q nxt)) nxt 0)
  else if hasU then
    (u, Function.update (Function.update Q z (Q u)) u 0)
  else if hasL then
    (le, Function.update (Function.update Q z (Q le)) le 0)
  else
    (z, Q)

private lemma stepIn_transpose {c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hd_ne : (h.1 + 1, h.2) ∈ c → (h.1, h.2 + 1) ∈ c → S (h.1 + 1, h.2) ≠ S (h.1, h.2 + 1)) :
    let res := stepIn c h S
    stepIn c.transpose (h.2, h.1) (transS S) = ((res.1.2, res.1.1), transS res.2) := by
  rcases h with ⟨h1, h2⟩
  dsimp only
  have hd_iff : (h2 + 1, h1) ∈ c.transpose ↔ (h1, h2 + 1) ∈ c := YoungDiagram.mem_transpose
  have hr_iff : (h2, h1 + 1) ∈ c.transpose ↔ (h1 + 1, h2) ∈ c := YoungDiagram.mem_transpose
  have hupd : ∀ (p q : ℕ × ℕ) (v : ℕ),
      Function.update (Function.update (transS S) (p.2, p.1) v) (q.2, q.1) 0 =
        transS (Function.update (Function.update S p v) q 0) := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ v; ext ⟨i, j⟩
    simp only [transS, Function.update_apply, Prod.mk.injEq]
    by_cases hq : i = q2 ∧ j = q1
    · rcases hq with ⟨rfl, rfl⟩; simp
    · have hq' : ¬ (j = q1 ∧ i = q2) := fun ⟨a, b⟩ => hq ⟨b, a⟩
      simp only [if_neg hq, if_neg hq']
      by_cases hp : i = p2 ∧ j = p1
      · rcases hp with ⟨rfl, rfl⟩; simp
      · have hp' : ¬ (j = p1 ∧ i = p2) := fun ⟨a, b⟩ => hp ⟨b, a⟩
        simp only [if_neg hp, if_neg hp']
  by_cases hd : (h1 + 1, h2) ∈ c <;> by_cases hr : (h1, h2 + 1) ∈ c
  · have hdt : (h2 + 1, h1) ∈ c.transpose := hd_iff.mpr hr
    have hrt : (h2, h1 + 1) ∈ c.transpose := hr_iff.mpr hd
    have hne := hd_ne hd hr
    dsimp only at hne
    by_cases hlt : S (h1 + 1, h2) < S (h1, h2 + 1)
    · have hnot : ¬ transS S (h2 + 1, h1) < transS S (h2, h1 + 1) := by
        dsimp only [transS]; omega
      simp only [stepIn, hdt, hrt, hd, hr, hlt, hnot, and_self, ite_true, ite_false]
      exact Prod.ext rfl (hupd (h1, h2) (h1 + 1, h2) (S (h1 + 1, h2)))
    · have hlt' : transS S (h2 + 1, h1) < transS S (h2, h1 + 1) := by
        dsimp only [transS]; omega
      simp only [stepIn, hdt, hrt, hd, hr, hlt, hlt', and_self, ite_true, ite_false]
      exact Prod.ext rfl (hupd (h1, h2) (h1, h2 + 1) (S (h1, h2 + 1)))
  · have hdt : (h2 + 1, h1) ∉ c.transpose := fun h' => hr (hd_iff.mp h')
    have hrt : (h2, h1 + 1) ∈ c.transpose := hr_iff.mpr hd
    simp only [stepIn, hdt, hrt, hd, hr, false_and, and_false, ite_true, ite_false]
    exact Prod.ext rfl (hupd (h1, h2) (h1 + 1, h2) (S (h1 + 1, h2)))
  · have hdt : (h2 + 1, h1) ∈ c.transpose := hd_iff.mpr hr
    have hrt : (h2, h1 + 1) ∉ c.transpose := fun h' => hd (hr_iff.mp h')
    simp only [stepIn, hdt, hrt, hd, hr, false_and, and_false, ite_true, ite_false]
    exact Prod.ext rfl (hupd (h1, h2) (h1, h2 + 1) (S (h1, h2 + 1)))
  · have hdt : (h2 + 1, h1) ∉ c.transpose := fun h' => hr (hd_iff.mp h')
    have hrt : (h2, h1 + 1) ∉ c.transpose := fun h' => hd (hr_iff.mp h')
    simp only [stepIn, hdt, hrt, hd, hr, and_false, ite_false]

/-- Moving a hole from `h` into an adjacent cell `nxt` (either south or east) preserves `IsHoledSYT`
    whenever `nxt ∈ c \ a` and the choice respects the `stepIn` comparison. -/
private lemma stepIn_isHoledSYT {a c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) :
    IsHoledSYT a c (stepIn c h S).1 (stepIn c h S).2 := by
  obtain ⟨hac, hh, hzero, hlt, hinj, hrow, hcol⟩ := hS
  have hha : h ∉ a := fun hm => (Finset.mem_sdiff.mp hh).2 ((YoungDiagram.mem_cells _).mpr hm)
  have hmove_east : ∀ (hrc : (h.1, h.2 + 1) ∈ c),
      ((h.1 + 1, h.2) ∈ c → S (h.1, h.2 + 1) < S (h.1 + 1, h.2)) →
      IsHoledSYT a c (h.1, h.2 + 1)
        (Function.update (Function.update S h (S (h.1, h.2 + 1))) (h.1, h.2 + 1) 0) := by
    intro hrc hcmp
    set r := (h.1, h.2 + 1)
    set S' := Function.update (Function.update S h (S r)) r 0
    have hne : h ≠ r := fun e => by have := (Prod.mk.inj e).2; omega
    have hra : r ∉ a := fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) hm)
    have hr_mem : r ∈ c.cells \ a.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc, fun hm => hra ((YoungDiagram.mem_cells _).mp hm)⟩
    have hr_E : r ∈ (c.cells \ a.cells).erase h := Finset.mem_erase.mpr ⟨hne.symm, hr_mem⟩
    have hcardE : ((c.cells \ a.cells).erase r).card = ((c.cells \ a.cells).erase h).card := by
      rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem hh]
    have hval : ∀ p, p ≠ r → S' p = if p = h then S r else S p := by
      intro p hp
      simp only [S', Function.update_apply, if_neg hp]
    have hval_in : ∀ p ∈ (c.cells \ a.cells).erase r,
        ∃ p0 ∈ (c.cells \ a.cells).erase h, S' p = S p0 ∧
          (p = h ∧ r = p0 ∨ p ≠ h ∧ p = p0) := by
      intro p hp
      obtain ⟨hpr, hpm⟩ := Finset.mem_erase.mp hp
      by_cases hph : p = h
      · exact ⟨r, hr_E, by rw [hval p hpr, if_pos hph], Or.inl ⟨hph, rfl⟩⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨hph, hpm⟩, by rw [hval p hpr, if_neg hph], Or.inr ⟨hph, rfl⟩⟩
    refine ⟨hac, hr_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpr : p = r
      · subst hpr; simp [S']
      · have hpm : p ∉ c.cells \ a.cells := fun hm => hp (Finset.mem_erase.mpr ⟨hpr, hm⟩)
        have hph : p ≠ h := fun e => hpm (e ▸ hh)
        rw [hval p hpr, if_neg hph]
        exact hzero p (fun hm => hpm (Finset.mem_erase.mp hm).2)
    · intro p hp
      obtain ⟨p0, hp0, hEq, _⟩ := hval_in p hp
      rw [hcardE, hEq]; exact hlt p0 hp0
    · intro p hp q hq hEq
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      have h0 := hinj p0 hp0 q0 hq0 (hpE.symm.trans (hEq.trans hqE))
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hph, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqh, rfl⟩
      · exact hpe.trans hqe.symm
      · exfalso; exact (Finset.mem_erase.mp hq).1 h0.symm
      · exfalso; exact (Finset.mem_erase.mp hp).1 h0
      · exact h0
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hph, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqh, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
        have hlt2 : r.2 < q.2 := by
          have : q.2 ≠ h.2 + 1 := fun e => hqr (Prod.ext h1.symm e)
          dsimp only [r]; omega
        exact hrow r hr_E q hq0 h1 hlt2
      · rw [hqe] at h1 h2
        have hlt2 : p.2 < r.2 := by dsimp only [r]; omega
        exact hrow p hp0 r hr_E h1 hlt2
      · exact hrow p hp0 q hq0 h1 h2
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hph, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqh, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hqc : q ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
        have hdc : (h.1 + 1, h.2) ∈ c := c.up_left_mem (by omega) (by omega) hqc
        have hda : (h.1 + 1, h.2) ∉ a := fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl hm)
        have hd_E : (h.1 + 1, h.2) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc, fun hm => hda ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hSr_d := hcmp hdc
        rcases eq_or_lt_of_le (show h.1 + 1 ≤ q.1 by omega) with hq1 | hq1
        · have hqd : (h.1 + 1, h.2) = q := Prod.ext hq1 h1
          rw [← hqd]; exact hSr_d
        · exact lt_trans hSr_d (hcol (h.1 + 1, h.2) hd_E q hq0 h1 hq1)
      · rw [hqe] at h1 h2
        have hpa : p ∉ a := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).2 ((YoungDiagram.mem_cells _).mpr hm)
        have hmid_c : (p.1, h.2 + 1) ∈ c := c.up_left_mem (le_of_lt h2) le_rfl hrc
        have hmid_a : (p.1, h.2 + 1) ∉ a := fun hm => hpa (a.up_left_mem le_rfl (by omega) hm)
        have hmid_E : (p.1, h.2 + 1) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_c, fun hm => hmid_a ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have h1' : S p < S (p.1, h.2 + 1) := hrow p hp0 (p.1, h.2 + 1) hmid_E rfl (by omega)
        have h2' : S (p.1, h.2 + 1) < S r := hcol (p.1, h.2 + 1) hmid_E r hr_E rfl h2
        exact lt_trans h1' h2'
      · exact hcol p hp0 q hq0 h1 h2
  -- Now handle south move by transposing `hmove_east`, and dispatch all 4 branches of `stepIn`!
  have hd_ne : (h.1 + 1, h.2) ∈ c → (h.1, h.2 + 1) ∈ c → S (h.1 + 1, h.2) ≠ S (h.1, h.2 + 1) := by
    intro hdc hrc hEq
    have hda : (h.1 + 1, h.2) ∉ a := fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl hm)
    have hra : (h.1, h.2 + 1) ∉ a := fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) hm)
    have hdE : (h.1 + 1, h.2) ∈ (c.cells \ a.cells).erase h :=
      Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc, fun hm => hda ((YoungDiagram.mem_cells _).mp hm)⟩⟩
    have hrE : (h.1, h.2 + 1) ∈ (c.cells \ a.cells).erase h :=
      Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc, fun hm => hra ((YoungDiagram.mem_cells _).mp hm)⟩⟩
    have := hinj _ hdE _ hrE hEq
    have := (Prod.mk.inj this).1; omega
  have hmove_south : ∀ (hdc : (h.1 + 1, h.2) ∈ c),
      ((h.1, h.2 + 1) ∈ c → S (h.1 + 1, h.2) < S (h.1, h.2 + 1)) →
      IsHoledSYT a c (h.1 + 1, h.2)
        (Function.update (Function.update S h (S (h.1 + 1, h.2))) (h.1 + 1, h.2) 0) := by
    intro hdc hcmp
    set d := (h.1 + 1, h.2)
    set S' := Function.update (Function.update S h (S d)) d 0
    have hne : h ≠ d := fun e => by have := (Prod.mk.inj e).1; omega
    have hda : d ∉ a := fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl hm)
    have hd_mem : d ∈ c.cells \ a.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc, fun hm => hda ((YoungDiagram.mem_cells _).mp hm)⟩
    have hd_E : d ∈ (c.cells \ a.cells).erase h := Finset.mem_erase.mpr ⟨hne.symm, hd_mem⟩
    have hcardE : ((c.cells \ a.cells).erase d).card = ((c.cells \ a.cells).erase h).card := by
      rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem hh]
    have hval : ∀ p, p ≠ d → S' p = if p = h then S d else S p := by
      intro p hp; simp only [S', Function.update_apply, if_neg hp]
    have hval_in : ∀ p ∈ (c.cells \ a.cells).erase d,
        ∃ p0 ∈ (c.cells \ a.cells).erase h, S' p = S p0 ∧
          (p = h ∧ d = p0 ∨ p ≠ h ∧ p = p0) := by
      intro p hp
      obtain ⟨hpd, hpm⟩ := Finset.mem_erase.mp hp
      by_cases hph : p = h
      · exact ⟨d, hd_E, by rw [hval p hpd, if_pos hph], Or.inl ⟨hph, rfl⟩⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨hph, hpm⟩, by rw [hval p hpd, if_neg hph], Or.inr ⟨hph, rfl⟩⟩
    refine ⟨hac, hd_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpd : p = d
      · subst hpd; simp [S']
      · have hpm : p ∉ c.cells \ a.cells := fun hm => hp (Finset.mem_erase.mpr ⟨hpd, hm⟩)
        have hph : p ≠ h := fun e => hpm (e ▸ hh)
        rw [hval p hpd, if_neg hph]
        exact hzero p (fun hm => hpm (Finset.mem_erase.mp hm).2)
    · intro p hp
      obtain ⟨p0, hp0, hEq, _⟩ := hval_in p hp
      rw [hcardE, hEq]; exact hlt p0 hp0
    · intro p hp q hq hEq
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      have h0 := hinj p0 hp0 q0 hq0 (hpE.symm.trans (hEq.trans hqE))
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hph, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqh, rfl⟩
      · exact hpe.trans hqe.symm
      · exfalso; exact (Finset.mem_erase.mp hq).1 h0.symm
      · exfalso; exact (Finset.mem_erase.mp hp).1 h0
      · exact h0
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hph, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqh, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hqc : q ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
        have hrc : (h.1, h.2 + 1) ∈ c := c.up_left_mem (by omega) (by omega) hqc
        have hra : (h.1, h.2 + 1) ∉ a := fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) hm)
        have hr_E : (h.1, h.2 + 1) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc, fun hm => hra ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hSd_r := hcmp hrc
        rcases eq_or_lt_of_le (show h.2 + 1 ≤ q.2 by omega) with hq2 | hq2
        · have hqr : (h.1, h.2 + 1) = q := Prod.ext h1 hq2
          rw [← hqr]; exact hSd_r
        · exact lt_trans hSd_r (hrow (h.1, h.2 + 1) hr_E q hq0 h1 hq2)
      · rw [hqe] at h1 h2
        have hpa : p ∉ a := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).2 ((YoungDiagram.mem_cells _).mpr hm)
        have hmid_c : (h.1 + 1, p.2) ∈ c := c.up_left_mem le_rfl (le_of_lt h2) hdc
        have hmid_a : (h.1 + 1, p.2) ∉ a := fun hm => hpa (a.up_left_mem (by omega) le_rfl hm)
        have hmid_E : (h.1 + 1, p.2) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_c, fun hm => hmid_a ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have h1' : S p < S (h.1 + 1, p.2) := hcol p hp0 (h.1 + 1, p.2) hmid_E rfl (by omega)
        have h2' : S (h.1 + 1, p.2) < S d := hrow (h.1 + 1, p.2) hmid_E d hd_E rfl h2
        exact lt_trans h1' h2'
      · exact hrow p hp0 q hq0 h1 h2
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hph, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqh, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hqd : q ≠ d := (Finset.mem_erase.mp hq).1
        have hlt1 : d.1 < q.1 := by
          have : q.1 ≠ h.1 + 1 := fun e => hqd (Prod.ext e h1.symm)
          dsimp only [d]; omega
        exact hcol d hd_E q hq0 h1 hlt1
      · rw [hqe] at h1 h2
        have hlt1 : p.1 < d.1 := by dsimp only [d]; omega
        exact hcol p hp0 d hd_E h1 hlt1
      · exact hcol p hp0 q hq0 h1 h2
  dsimp only [stepIn]
  by_cases hd : (h.1 + 1, h.2) ∈ c <;> by_cases hr : (h.1, h.2 + 1) ∈ c
  · rw [if_pos ⟨hd, hr⟩]
    by_cases hlt' : S (h.1 + 1, h.2) < S (h.1, h.2 + 1)
    · rw [if_pos hlt']; exact hmove_south hd (fun _ => hlt')
    · rw [if_neg hlt']
      have hgt : S (h.1, h.2 + 1) < S (h.1 + 1, h.2) := by have := hd_ne hd hr; omega
      exact hmove_east hr (fun _ => hgt)
  · rw [if_neg (by tauto), if_pos hd]
    exact hmove_south hd (fun h' => (hr h').elim)
  · rw [if_neg (by tauto), if_neg hd, if_pos hr]
    exact hmove_east hr (fun h' => (hd h').elim)
  · rw [if_neg (by tauto), if_neg hd, if_neg hr]
    exact ⟨hac, hh, hzero, hlt, hinj, hrow, hcol⟩

/-- Atomic outward step preserves `IsHoledSYT`. -/
private lemma stepOut_isHoledSYT {a c : YoungDiagram} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT a c z Q) :
    IsHoledSYT a c (stepOut a z Q).1 (stepOut a z Q).2 := by
  obtain ⟨hac, hz, hzero, hlt, hinj, hrow, hcol⟩ := hQ
  have hzc : z ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hz).1
  have hmove_west : ∀ (hz2 : 0 < z.2) (hla : (z.1, z.2 - 1) ∉ a),
      ((0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) → Q (z.1 - 1, z.2) < Q (z.1, z.2 - 1)) →
      IsHoledSYT a c (z.1, z.2 - 1)
        (Function.update (Function.update Q z (Q (z.1, z.2 - 1))) (z.1, z.2 - 1) 0) := by
    intro hz2 hla hcmp
    set le := (z.1, z.2 - 1)
    set Q' := Function.update (Function.update Q z (Q le)) le 0
    have hne : z ≠ le := fun e => by have := (Prod.mk.inj e).2; omega
    have hlc : le ∈ c := c.up_left_mem le_rfl (Nat.sub_le _ _) hzc
    have hl_mem : le ∈ c.cells \ a.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hlc, fun hm => hla ((YoungDiagram.mem_cells _).mp hm)⟩
    have hl_E : le ∈ (c.cells \ a.cells).erase z := Finset.mem_erase.mpr ⟨hne.symm, hl_mem⟩
    have hcardE : ((c.cells \ a.cells).erase le).card = ((c.cells \ a.cells).erase z).card := by
      rw [Finset.card_erase_of_mem hl_mem, Finset.card_erase_of_mem hz]
    have hval : ∀ p, p ≠ le → Q' p = if p = z then Q le else Q p := by
      intro p hp; simp only [Q', Function.update_apply, if_neg hp]
    have hval_in : ∀ p ∈ (c.cells \ a.cells).erase le,
        ∃ p0 ∈ (c.cells \ a.cells).erase z, Q' p = Q p0 ∧
          (p = z ∧ le = p0 ∨ p ≠ z ∧ p = p0) := by
      intro p hp
      obtain ⟨hpl, hpm⟩ := Finset.mem_erase.mp hp
      by_cases hpz : p = z
      · exact ⟨le, hl_E, by rw [hval p hpl, if_pos hpz], Or.inl ⟨hpz, rfl⟩⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨hpz, hpm⟩, by rw [hval p hpl, if_neg hpz], Or.inr ⟨hpz, rfl⟩⟩
    refine ⟨hac, hl_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpl : p = le
      · subst hpl; simp [Q']
      · have hpm : p ∉ c.cells \ a.cells := fun hm => hp (Finset.mem_erase.mpr ⟨hpl, hm⟩)
        have hpz : p ≠ z := fun e => hpm (e ▸ hz)
        rw [hval p hpl, if_neg hpz]
        exact hzero p (fun hm => hpm (Finset.mem_erase.mp hm).2)
    · intro p hp
      obtain ⟨p0, hp0, hEq, _⟩ := hval_in p hp
      rw [hcardE, hEq]; exact hlt p0 hp0
    · intro p hp q hq hEq
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      have h0 := hinj p0 hp0 q0 hq0 (hpE.symm.trans (hEq.trans hqE))
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hpz, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqz, rfl⟩
      · exact hpe.trans hqe.symm
      · exfalso; exact (Finset.mem_erase.mp hq).1 h0.symm
      · exfalso; exact (Finset.mem_erase.mp hp).1 h0
      · exact h0
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hpz, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqz, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hlt2 : le.2 < q.2 := by dsimp only [le]; omega
        exact hrow le hl_E q hq0 h1 hlt2
      · rw [hqe] at h1 h2
        have hpl : p ≠ le := (Finset.mem_erase.mp hp).1
        have hlt2 : p.2 < le.2 := by
          have : p.2 ≠ z.2 - 1 := fun e => hpl (Prod.ext h1 e)
          dsimp only [le]; omega
        exact hrow p hp0 le hl_E h1 hlt2
      · exact hrow p hp0 q hq0 h1 h2
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hpz, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqz, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hqc : q ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
        have hmid_c : (q.1, z.2 - 1) ∈ c := c.up_left_mem le_rfl (by omega) hqc
        have hmid_a : (q.1, z.2 - 1) ∉ a := fun hm => hla (a.up_left_mem (le_of_lt h2) le_rfl hm)
        have hmid_E : (q.1, z.2 - 1) ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_c, fun hm => hmid_a ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        exact lt_trans (hcol le hl_E (q.1, z.2 - 1) hmid_E rfl h2)
          (hrow (q.1, z.2 - 1) hmid_E q hq0 rfl (by omega))
      · rw [hqe] at h1 h2
        have hpa : p ∉ a := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).2 ((YoungDiagram.mem_cells _).mpr hm)
        have hz1 : 0 < z.1 := by omega
        have hua : (z.1 - 1, z.2) ∉ a := fun hm => hpa (a.up_left_mem (by omega) (by omega) hm)
        have huc : (z.1 - 1, z.2) ∈ c := c.up_left_mem (Nat.sub_le _ _) le_rfl hzc
        have hu_E : (z.1 - 1, z.2) ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr huc, fun hm => hua ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hQu_l := hcmp ⟨hz1, hua⟩
        rcases eq_or_lt_of_le (show p.1 ≤ z.1 - 1 by omega) with hp1 | hp1
        · have hpu : p = (z.1 - 1, z.2) := Prod.ext hp1 h1
          rw [hpu]; exact hQu_l
        · exact lt_trans (hcol p hp0 (z.1 - 1, z.2) hu_E h1 hp1) hQu_l
      · exact hcol p hp0 q hq0 h1 h2
  have hmove_north : ∀ (hz1 : 0 < z.1) (hua : (z.1 - 1, z.2) ∉ a),
      ((0 < z.2 ∧ (z.1, z.2 - 1) ∉ a) → Q (z.1, z.2 - 1) < Q (z.1 - 1, z.2)) →
      IsHoledSYT a c (z.1 - 1, z.2)
        (Function.update (Function.update Q z (Q (z.1 - 1, z.2))) (z.1 - 1, z.2) 0) := by
    intro hz1 hua hcmp
    set u := (z.1 - 1, z.2)
    set Q' := Function.update (Function.update Q z (Q u)) u 0
    have hne : z ≠ u := fun e => by have := (Prod.mk.inj e).1; omega
    have huc : u ∈ c := c.up_left_mem (Nat.sub_le _ _) le_rfl hzc
    have hu_mem : u ∈ c.cells \ a.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr huc, fun hm => hua ((YoungDiagram.mem_cells _).mp hm)⟩
    have hu_E : u ∈ (c.cells \ a.cells).erase z := Finset.mem_erase.mpr ⟨hne.symm, hu_mem⟩
    have hcardE : ((c.cells \ a.cells).erase u).card = ((c.cells \ a.cells).erase z).card := by
      rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem hz]
    have hval : ∀ p, p ≠ u → Q' p = if p = z then Q u else Q p := by
      intro p hp; simp only [Q', Function.update_apply, if_neg hp]
    have hval_in : ∀ p ∈ (c.cells \ a.cells).erase u,
        ∃ p0 ∈ (c.cells \ a.cells).erase z, Q' p = Q p0 ∧
          (p = z ∧ u = p0 ∨ p ≠ z ∧ p = p0) := by
      intro p hp
      obtain ⟨hpu, hpm⟩ := Finset.mem_erase.mp hp
      by_cases hpz : p = z
      · exact ⟨u, hu_E, by rw [hval p hpu, if_pos hpz], Or.inl ⟨hpz, rfl⟩⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨hpz, hpm⟩, by rw [hval p hpu, if_neg hpz], Or.inr ⟨hpz, rfl⟩⟩
    refine ⟨hac, hu_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpu : p = u
      · subst hpu; simp [Q']
      · have hpm : p ∉ c.cells \ a.cells := fun hm => hp (Finset.mem_erase.mpr ⟨hpu, hm⟩)
        have hpz : p ≠ z := fun e => hpm (e ▸ hz)
        rw [hval p hpu, if_neg hpz]
        exact hzero p (fun hm => hpm (Finset.mem_erase.mp hm).2)
    · intro p hp
      obtain ⟨p0, hp0, hEq, _⟩ := hval_in p hp
      rw [hcardE, hEq]; exact hlt p0 hp0
    · intro p hp q hq hEq
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      have h0 := hinj p0 hp0 q0 hq0 (hpE.symm.trans (hEq.trans hqE))
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hpz, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqz, rfl⟩
      · exact hpe.trans hqe.symm
      · exfalso; exact (Finset.mem_erase.mp hq).1 h0.symm
      · exfalso; exact (Finset.mem_erase.mp hp).1 h0
      · exact h0
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hpz, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqz, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hqc : q ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
        have hmid_c : (z.1 - 1, q.2) ∈ c := c.up_left_mem (by omega) le_rfl hqc
        have hmid_a : (z.1 - 1, q.2) ∉ a := fun hm => hua (a.up_left_mem le_rfl (le_of_lt h2) hm)
        have hmid_E : (z.1 - 1, q.2) ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_c, fun hm => hmid_a ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        exact lt_trans (hrow u hu_E (z.1 - 1, q.2) hmid_E rfl h2)
          (hcol (z.1 - 1, q.2) hmid_E q hq0 rfl (by omega))
      · rw [hqe] at h1 h2
        have hpa : p ∉ a := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).2 ((YoungDiagram.mem_cells _).mpr hm)
        have hz2 : 0 < z.2 := by omega
        have hla : (z.1, z.2 - 1) ∉ a := fun hm => hpa (a.up_left_mem (by omega) (by omega) hm)
        have hlc : (z.1, z.2 - 1) ∈ c := c.up_left_mem le_rfl (Nat.sub_le _ _) hzc
        have hl_E : (z.1, z.2 - 1) ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hlc, fun hm => hla ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hQl_u := hcmp ⟨hz2, hla⟩
        rcases eq_or_lt_of_le (show p.2 ≤ z.2 - 1 by omega) with hp2 | hp2
        · have hpl : p = (z.1, z.2 - 1) := Prod.ext h1 hp2
          rw [hpl]; exact hQl_u
        · exact lt_trans (hrow p hp0 (z.1, z.2 - 1) hl_E h1 hp2) hQl_u
      · exact hrow p hp0 q hq0 h1 h2
    · intro p hp q hq h1 h2
      obtain ⟨p0, hp0, hpE, hpC⟩ := hval_in p hp
      obtain ⟨q0, hq0, hqE, hqC⟩ := hval_in q hq
      rw [hpE, hqE]
      rcases hpC with ⟨hpe, rfl⟩ | ⟨hpz, rfl⟩ <;> rcases hqC with ⟨hqe, rfl⟩ | ⟨hqz, rfl⟩
      · rw [hpe, hqe] at h2; omega
      · rw [hpe] at h1 h2
        have hlt1 : u.1 < q.1 := by dsimp only [u]; omega
        exact hcol u hu_E q hq0 h1 hlt1
      · rw [hqe] at h1 h2
        have hpu : p ≠ u := (Finset.mem_erase.mp hp).1
        have hlt1 : p.1 < u.1 := by
          have : p.1 ≠ z.1 - 1 := fun e => hpu (Prod.ext e h1)
          dsimp only [u]; omega
        exact hcol p hp0 u hu_E h1 hlt1
      · exact hcol p hp0 q hq0 h1 h2
  have hul_ne : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) → (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a) →
      Q (z.1 - 1, z.2) ≠ Q (z.1, z.2 - 1) := by
    rintro ⟨hz1, hua⟩ ⟨hz2, hla⟩ hEq
    have huE : (z.1 - 1, z.2) ∈ (c.cells \ a.cells).erase z :=
      Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (Nat.sub_le _ _) le_rfl hzc),
          fun hm => hua ((YoungDiagram.mem_cells _).mp hm)⟩⟩
    have hlE : (z.1, z.2 - 1) ∈ (c.cells \ a.cells).erase z :=
      Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (Nat.sub_le _ _) hzc),
          fun hm => hla ((YoungDiagram.mem_cells _).mp hm)⟩⟩
    have := hinj _ huE _ hlE hEq
    have := (Prod.mk.inj this).1; omega
  dsimp only [stepOut]
  by_cases hu : 0 < z.1 ∧ (z.1 - 1, z.2) ∉ a <;> by_cases hl : 0 < z.2 ∧ (z.1, z.2 - 1) ∉ a
  · rw [if_pos ⟨hu, hl⟩]
    by_cases hlt' : Q (z.1, z.2 - 1) < Q (z.1 - 1, z.2)
    · rw [if_pos hlt']; exact hmove_north hu.1 hu.2 (fun _ => hlt')
    · rw [if_neg hlt']
      have hgt : Q (z.1 - 1, z.2) < Q (z.1, z.2 - 1) := by have := hul_ne hu hl; omega
      exact hmove_west hl.1 hl.2 (fun _ => hgt)
  · rw [if_neg (by tauto), if_pos hu]
    exact hmove_north hu.1 hu.2 (fun h' => (hl h').elim)
  · rw [if_neg (by tauto), if_neg hu, if_pos hl]
    exact hmove_west hl.1 hl.2 (fun h' => (hu h').elim)
  · rw [if_neg (by tauto), if_neg hu, if_neg hl]
    exact ⟨hac, hz, hzero, hlt, hinj, hrow, hcol⟩

/-- Atomic invertibility: `stepOut` undoes `stepIn` when `h` is not an outer corner of `c`. -/
private lemma stepOut_stepIn {a c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S)
    (hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c) :
    stepOut a (stepIn c h S).1 (stepIn c h S).2 = (h, S) := by
  obtain ⟨hac, hh, hzero, hlt, hinj, hrow, hcol⟩ := hS
  have hha : h ∉ a := fun hm => (Finset.mem_sdiff.mp hh).2 ((YoungDiagram.mem_cells _).mpr hm)
  have hSh0 : S h = 0 := hzero h (Finset.notMem_erase h _)
  have hupd_cancel : ∀ (q : ℕ × ℕ), q ≠ h →
      Function.update (Function.update (Function.update (Function.update S h (S q)) q 0) q
        (Function.update (Function.update S h (S q)) q 0 h)) h 0 = S := by
    intro q hne
    ext p
    simp only [Function.update_apply]
    by_cases hph : p = h
    · subst hph; simp [hSh0]
    · rw [if_neg hph]
      by_cases hpq : p = q
      · subst hpq; simp [hne.symm]
      · simp [hpq, hph]
  have hback_south : ∀ (hdc : (h.1 + 1, h.2) ∈ c),
      stepOut a (h.1 + 1, h.2) (Function.update (Function.update S h (S (h.1 + 1, h.2))) (h.1 + 1, h.2) 0) = (h, S) := by
    intro hdc
    set d := (h.1 + 1, h.2)
    set S' := Function.update (Function.update S h (S d)) d 0
    have hne : d ≠ h := fun e => by have h1 := congrArg Prod.fst e; dsimp [d] at h1; omega
    have hu : 0 < d.1 ∧ (d.1 - 1, d.2) ∉ a := ⟨by dsimp [d]; omega, by simpa [d] using hha⟩
    have hu_eq : (d.1 - 1, d.2) = h := Prod.ext (by dsimp [d]) rfl
    dsimp only [stepOut]
    by_cases hl : 0 < d.2 ∧ (d.1, d.2 - 1) ∉ a
    · rw [if_pos ⟨hu, hl⟩]
      have hl_lt : S' (d.1, d.2 - 1) < S' (d.1 - 1, d.2) := by
        rw [hu_eq]
        have hle_ne_d : (d.1, d.2 - 1) ≠ d := fun e => by
          have h1 := congrArg Prod.snd e; have h2 := hl.1; dsimp [d] at h1 h2; omega
        have hle_ne_h : (d.1, d.2 - 1) ≠ h := fun e => by have := (Prod.mk.inj e).1; dsimp [d] at this; omega
        have h1 : S' (d.1, d.2 - 1) = S (d.1, d.2 - 1) := by simp [S', hle_ne_d, hle_ne_h]
        have h2 : S' h = S d := by simp [S', hne.symm]
        rw [h1, h2]
        have hlE : (d.1, d.2 - 1) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨hle_ne_h, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (Nat.sub_le _ _) hdc),
              fun hm => hl.2 ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hdE : d ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr hdc, fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        exact hrow (d.1, d.2 - 1) hlE d hdE rfl (by have := hl.1; omega)
      rw [if_pos hl_lt, hu_eq]
      exact Prod.ext rfl (hupd_cancel d hne)
    · rw [if_neg (by tauto), if_pos hu, hu_eq]
      exact Prod.ext rfl (hupd_cancel d hne)
  have hback_east : ∀ (hrc : (h.1, h.2 + 1) ∈ c),
      stepOut a (h.1, h.2 + 1) (Function.update (Function.update S h (S (h.1, h.2 + 1))) (h.1, h.2 + 1) 0) = (h, S) := by
    intro hrc
    set r := (h.1, h.2 + 1)
    set S' := Function.update (Function.update S h (S r)) r 0
    have hne : r ≠ h := fun e => by have h1 := congrArg Prod.snd e; dsimp [r] at h1; omega
    have hl : 0 < r.2 ∧ (r.1, r.2 - 1) ∉ a := ⟨by dsimp [r]; omega, by simpa [r] using hha⟩
    have hl_eq : (r.1, r.2 - 1) = h := Prod.ext rfl (by dsimp [r])
    dsimp only [stepOut]
    by_cases hu : 0 < r.1 ∧ (r.1 - 1, r.2) ∉ a
    · rw [if_pos ⟨hu, hl⟩]
      have hu_lt : ¬ S' (r.1, r.2 - 1) < S' (r.1 - 1, r.2) := by
        rw [hl_eq]
        have hu_ne_r : (r.1 - 1, r.2) ≠ r := fun e => by
          have h1 := congrArg Prod.fst e; have h2 := hu.1; dsimp [r] at h1 h2; omega
        have hu_ne_h : (r.1 - 1, r.2) ≠ h := fun e => by have := (Prod.mk.inj e).2; dsimp [r] at this; omega
        have h1 : S' (r.1 - 1, r.2) = S (r.1 - 1, r.2) := by simp [S', hu_ne_r, hu_ne_h]
        have h2 : S' h = S r := by simp [S', hne.symm]
        rw [h1, h2]
        have huE : (r.1 - 1, r.2) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨hu_ne_h, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (Nat.sub_le _ _) le_rfl hrc),
              fun hm => hu.2 ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hrE : r ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr hrc, fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        exact not_lt_of_gt (hcol (r.1 - 1, r.2) huE r hrE rfl (by have := hu.1; omega))
      rw [if_neg hu_lt, hl_eq]
      exact Prod.ext rfl (hupd_cancel r hne)
    · rw [if_neg (by tauto), if_neg hu, if_pos hl, hl_eq]
      exact Prod.ext rfl (hupd_cancel r hne)
  dsimp only [stepIn]
  by_cases hd : (h.1 + 1, h.2) ∈ c <;> by_cases hr : (h.1, h.2 + 1) ∈ c
  · rw [if_pos ⟨hd, hr⟩]
    split_ifs
    · exact hback_south hd
    · exact hback_east hr
  · rw [if_neg (by tauto), if_pos hd]; exact hback_south hd
  · rw [if_neg (by tauto), if_neg hd, if_pos hr]; exact hback_east hr
  · exact (hnotC.elim hd hr).elim

/-- Atomic invertibility: `stepIn` undoes `stepOut` when `z` is not an addable corner of `a`. -/
private lemma stepIn_stepOut {a c : YoungDiagram} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT a c z Q)
    (hnotA : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)) :
    stepIn c (stepOut a z Q).1 (stepOut a z Q).2 = (z, Q) := by
  obtain ⟨hac, hz, hzero, hlt, hinj, hrow, hcol⟩ := hQ
  have hzc : z ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hz).1
  have hQz0 : Q z = 0 := hzero z (Finset.notMem_erase z _)
  have hupd_cancel : ∀ (q : ℕ × ℕ), q ≠ z →
      Function.update (Function.update (Function.update (Function.update Q z (Q q)) q 0) q
        (Function.update (Function.update Q z (Q q)) q 0 z)) z 0 = Q := by
    intro q hne
    ext p
    simp only [Function.update_apply]
    by_cases hpz : p = z
    · subst hpz; simp [hQz0]
    · rw [if_neg hpz]
      by_cases hpq : p = q
      · subst hpq; simp [hne.symm]
      · simp [hpq, hpz]
  have hback_north : ∀ (hz1 : 0 < z.1) (hua : (z.1 - 1, z.2) ∉ a),
      stepIn c (z.1 - 1, z.2) (Function.update (Function.update Q z (Q (z.1 - 1, z.2))) (z.1 - 1, z.2) 0) = (z, Q) := by
    intro hz1 hua
    set u := (z.1 - 1, z.2)
    set Q' := Function.update (Function.update Q z (Q u)) u 0
    have hne : u ≠ z := fun e => by have h1 := congrArg Prod.fst e; dsimp [u] at h1; omega
    have hd_eq : (u.1 + 1, u.2) = z := Prod.ext (by dsimp [u]; omega) rfl
    have hd : (u.1 + 1, u.2) ∈ c := hd_eq ▸ hzc
    dsimp only [stepIn]
    by_cases hr : (u.1, u.2 + 1) ∈ c
    · rw [if_pos ⟨hd, hr⟩]
      have hd_lt : Q' (u.1 + 1, u.2) < Q' (u.1, u.2 + 1) := by
        rw [hd_eq]
        have hr_ne_u : (u.1, u.2 + 1) ≠ u := fun e => by have h1 := congrArg Prod.snd e; omega
        have hr_ne_z : (u.1, u.2 + 1) ≠ z := fun e => by have := (Prod.mk.inj e).1; dsimp [u] at this; omega
        have h1 : Q' (u.1, u.2 + 1) = Q (u.1, u.2 + 1) := by simp [Q', hr_ne_u, hr_ne_z]
        have h2 : Q' z = Q u := by simp [Q', hne.symm]
        rw [h1, h2]
        have hrE : (u.1, u.2 + 1) ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨hr_ne_z, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr hr, fun hm => hua (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have huE : u ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (Nat.sub_le _ _) le_rfl hzc),
              fun hm => hua ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        exact hrow u huE (u.1, u.2 + 1) hrE rfl (Nat.lt_succ_self _)
      rw [if_pos hd_lt, hd_eq]
      exact Prod.ext rfl (hupd_cancel u hne)
    · rw [if_neg (by tauto), if_pos hd, hd_eq]
      exact Prod.ext rfl (hupd_cancel u hne)
  have hback_west : ∀ (hz2 : 0 < z.2) (hla : (z.1, z.2 - 1) ∉ a),
      stepIn c (z.1, z.2 - 1) (Function.update (Function.update Q z (Q (z.1, z.2 - 1))) (z.1, z.2 - 1) 0) = (z, Q) := by
    intro hz2 hla
    set le := (z.1, z.2 - 1)
    set Q' := Function.update (Function.update Q z (Q le)) le 0
    have hne : le ≠ z := fun e => by have h1 := congrArg Prod.snd e; dsimp [le] at h1; omega
    have hr_eq : (le.1, le.2 + 1) = z := Prod.ext rfl (by dsimp [le]; omega)
    have hr : (le.1, le.2 + 1) ∈ c := hr_eq ▸ hzc
    dsimp only [stepIn]
    by_cases hd : (le.1 + 1, le.2) ∈ c
    · rw [if_pos ⟨hd, hr⟩]
      have hr_lt : ¬ Q' (le.1 + 1, le.2) < Q' (le.1, le.2 + 1) := by
        rw [hr_eq]
        have hd_ne_l : (le.1 + 1, le.2) ≠ le := fun e => by have h1 := congrArg Prod.fst e; omega
        have hd_ne_z : (le.1 + 1, le.2) ≠ z := fun e => by have := (Prod.mk.inj e).2; dsimp [le] at this; omega
        have h1 : Q' (le.1 + 1, le.2) = Q (le.1 + 1, le.2) := by simp [Q', hd_ne_l, hd_ne_z]
        have h2 : Q' z = Q le := by simp [Q', hne.symm]
        rw [h1, h2]
        have hdE : (le.1 + 1, le.2) ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨hd_ne_z, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr hd, fun hm => hla (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have hlE : le ∈ (c.cells \ a.cells).erase z :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (Nat.sub_le _ _) hzc),
              fun hm => hla ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        exact not_lt_of_gt (hcol le hlE (le.1 + 1, le.2) hdE rfl (Nat.lt_succ_self _))
      rw [if_neg hr_lt, hr_eq]
      exact Prod.ext rfl (hupd_cancel le hne)
    · rw [if_neg (by tauto), if_neg hd, if_pos hr, hr_eq]
      exact Prod.ext rfl (hupd_cancel le hne)
  dsimp only [stepOut]
  by_cases hu : 0 < z.1 ∧ (z.1 - 1, z.2) ∉ a <;> by_cases hl : 0 < z.2 ∧ (z.1, z.2 - 1) ∉ a
  · rw [if_pos ⟨hu, hl⟩]
    split_ifs
    · exact hback_north hu.1 hu.2
    · exact hback_west hl.1 hl.2
  · rw [if_neg (by tauto), if_pos hu]; exact hback_north hu.1 hu.2
  · rw [if_neg (by tauto), if_neg hu, if_pos hl]; exact hback_west hl.1 hl.2
  · exact (hnotA.elim hu hl).elim

/-- Fuel-based inward slide until reaching an outer corner of `c`. -/
private noncomputable def slideInAux (c : YoungDiagram) :
    ℕ → (ℕ × ℕ) → (ℕ × ℕ → ℕ) → (ℕ × ℕ) × (ℕ × ℕ → ℕ)
  | 0, h, S => (h, S)
  | fuel + 1, h, S =>
    if (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c then
      let res := stepIn c h S
      slideInAux c fuel res.1 res.2
    else (h, S)

/-- Fuel-based outward slide until reaching an addable corner of `a`. -/
private noncomputable def slideOutAux (a : YoungDiagram) :
    ℕ → (ℕ × ℕ) → (ℕ × ℕ → ℕ) → (ℕ × ℕ) × (ℕ × ℕ → ℕ)
  | 0, z, Q => (z, Q)
  | fuel + 1, z, Q =>
    if (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a) then
      let res := stepOut a z Q
      slideOutAux a fuel res.1 res.2
    else (z, Q)

private lemma stepIn_sum_eq {c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c) :
    (stepIn c h S).1.1 + (stepIn c h S).1.2 = h.1 + h.2 + 1 := by
  dsimp only [stepIn]
  by_cases hd : (h.1 + 1, h.2) ∈ c <;> by_cases hr : (h.1, h.2 + 1) ∈ c
  · rw [if_pos ⟨hd, hr⟩]; split_ifs <;> dsimp only <;> omega
  · rw [if_neg (by tauto), if_pos hd]; dsimp only; omega
  · rw [if_neg (by tauto), if_neg hd, if_pos hr]; dsimp only; omega
  · exact (hnotC.elim hd hr).elim

private lemma stepOut_sum_eq {a : YoungDiagram} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hnotA : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)) :
    (stepOut a z Q).1.1 + (stepOut a z Q).1.2 + 1 = z.1 + z.2 := by
  dsimp only [stepOut]
  by_cases hu : 0 < z.1 ∧ (z.1 - 1, z.2) ∉ a <;> by_cases hl : 0 < z.2 ∧ (z.1, z.2 - 1) ∉ a
  · rw [if_pos ⟨hu, hl⟩]; split_ifs <;> dsimp only <;> omega
  · rw [if_neg (by tauto), if_pos hu]; dsimp only; omega
  · rw [if_neg (by tauto), if_neg hu, if_pos hl]; dsimp only; omega
  · exact (hnotA.elim hu hl).elim

private lemma slideInAux_isHoledSYT {a c : YoungDiagram} {fuel : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) :
    IsHoledSYT a c (slideInAux c fuel h S).1 (slideInAux c fuel h S).2 ∧
    (2 * c.card ≤ h.1 + h.2 + fuel → IsCorner c (slideInAux c fuel h S).1) := by
  induction fuel generalizing h S with
  | zero =>
    refine ⟨hS, fun hbd => ?_⟩
    have hc := cell_lt_card ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hS.2.1).1)
    omega
  | succ fuel ih =>
    simp only [slideInAux]
    by_cases hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c
    · rw [if_pos hnotC]
      have hS' := stepIn_isHoledSYT hS
      have hsum := stepIn_sum_eq (S := S) hnotC
      obtain ⟨h1, h2⟩ := ih hS'
      exact ⟨h1, fun hbd => h2 (by omega)⟩
    · rw [if_neg hnotC]
      refine ⟨hS, fun _ => ?_⟩
      push Not at hnotC
      exact ⟨(YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hS.2.1).1, hnotC.1, hnotC.2⟩

private lemma slideOutAux_isHoledSYT {a c : YoungDiagram} {fuel : ℕ} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT a c z Q) :
    IsHoledSYT a c (slideOutAux a fuel z Q).1 (slideOutAux a fuel z Q).2 ∧
    (z.1 + z.2 ≤ fuel → IsAddable a (slideOutAux a fuel z Q).1) := by
  induction fuel generalizing z Q with
  | zero =>
    refine ⟨hQ, fun hbd => ?_⟩
    have hz0 : z.1 = 0 ∧ z.2 = 0 := by omega
    exact ⟨fun hm => (Finset.mem_sdiff.mp hQ.2.1).2 ((YoungDiagram.mem_cells _).mpr hm),
      Or.inl hz0.1, Or.inl hz0.2⟩
  | succ fuel ih =>
    simp only [slideOutAux]
    by_cases hnotA : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)
    · rw [if_pos hnotA]
      have hQ' := stepOut_isHoledSYT hQ
      have hsum := stepOut_sum_eq (Q := Q) hnotA
      obtain ⟨h1, h2⟩ := ih hQ'
      exact ⟨h1, fun hbd => h2 (by omega)⟩
    · rw [if_neg hnotA]
      refine ⟨hQ, fun _ => ?_⟩
      push Not at hnotA
      refine ⟨fun hm => (Finset.mem_sdiff.mp hQ.2.1).2 ((YoungDiagram.mem_cells _).mpr hm), ?_, ?_⟩
      · by_cases h0 : z.1 = 0
        · exact Or.inl h0
        · exact Or.inr (hnotA.1 (by omega))
      · by_cases h0 : z.2 = 0
        · exact Or.inl h0
        · exact Or.inr (hnotA.2 (by omega))

private lemma slideInAux_fuel_indep {c : YoungDiagram} {f1 f2 : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (h1 : IsCorner c (slideInAux c f1 h S).1) (hle : f1 ≤ f2) :
    slideInAux c f2 h S = slideInAux c f1 h S := by
  induction f1 generalizing f2 h S with
  | zero =>
    cases f2 with
    | zero => rfl
    | succ f2' =>
      simp only [slideInAux] at h1 ⊢
      rw [if_neg (by intro hc; rcases hc with hd | hr; exact h1.2.1 hd; exact h1.2.2 hr)]
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [slideInAux] at h1 ⊢
      by_cases hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c
      · simp only [if_pos hnotC] at h1 ⊢
        exact ih h1 (Nat.le_of_succ_le_succ hle)
      · simp only [if_neg hnotC]

private lemma slideOutAux_fuel_indep {a : YoungDiagram} {f1 f2 : ℕ} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (h1 : IsAddable a (slideOutAux a f1 z Q).1) (hle : f1 ≤ f2) :
    slideOutAux a f2 z Q = slideOutAux a f1 z Q := by
  induction f1 generalizing f2 z Q with
  | zero =>
    cases f2 with
    | zero => rfl
    | succ f2' =>
      simp only [slideOutAux] at h1 ⊢
      have hno : ¬ ((0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)) := by
        rintro (⟨h0, hn⟩ | ⟨h0, hn⟩)
        · rcases h1.2.1 with hz | hm <;> [omega; exact hn hm]
        · rcases h1.2.2 with hz | hm <;> [omega; exact hn hm]
      rw [if_neg hno]
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [slideOutAux] at h1 ⊢
      by_cases hnotA : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)
      · simp only [if_pos hnotA] at h1 ⊢
        exact ih h1 (Nat.le_of_succ_le_succ hle)
      · simp only [if_neg hnotA]

private lemma slideOutAux_slideInAux {a c : YoungDiagram} {fIn fOut : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) (hadd : IsAddable a h) (hfOut : fIn ≤ fOut) :
    slideOutAux a fOut (slideInAux c fIn h S).1 (slideInAux c fIn h S).2 = (h, S) := by
  -- Prove by induction on `fIn` that for any `k` steps of `stepIn` from `(h, S)`, `slideOutAux` walks all the way back!
  have hwalk : ∀ (k : ℕ) (h0 : ℕ × ℕ) (S0 : ℕ × ℕ → ℕ),
      IsHoledSYT a c h0 S0 →
      (∀ m, slideOutAux a m h0 S0 = (h, S) →
        ∀ f ≥ k, slideOutAux a (f + m) (slideInAux c k h0 S0).1 (slideInAux c k h0 S0).2 = (h, S)) := by
    intro k
    induction k with
    | zero =>
      intro h0 S0 _ m hm f _
      simp only [slideInAux]
      have hadd_end : IsAddable a (slideOutAux a m h0 S0).1 := by rw [hm]; exact hadd
      rw [slideOutAux_fuel_indep hadd_end (Nat.le_add_left m f), hm]
    | succ k ih =>
      intro h0 S0 hS0 m hm f hf
      simp only [slideInAux]
      by_cases hnotC : (h0.1 + 1, h0.2) ∈ c ∨ (h0.1, h0.2 + 1) ∈ c
      · rw [if_pos hnotC]
        set res := stepIn c h0 S0
        have hS1 := stepIn_isHoledSYT hS0
        have hback := stepOut_stepIn hS0 hnotC
        have hnotA1 : (0 < res.1.1 ∧ (res.1.1 - 1, res.1.2) ∉ a) ∨
            (0 < res.1.2 ∧ (res.1.1, res.1.2 - 1) ∉ a) := by
          have h0a : h0 ∉ a := fun h' => (Finset.mem_sdiff.mp hS0.2.1).2 ((YoungDiagram.mem_cells _).mpr h')
          dsimp only [res, stepIn]
          by_cases hd : (h0.1 + 1, h0.2) ∈ c <;> by_cases hr : (h0.1, h0.2 + 1) ∈ c
          · rw [if_pos ⟨hd, hr⟩]; split_ifs
            · dsimp only; exact Or.inl ⟨by omega, by simpa using h0a⟩
            · dsimp only; exact Or.inr ⟨by omega, by simpa using h0a⟩
          · rw [if_neg (by tauto), if_pos hd]; dsimp only; exact Or.inl ⟨by omega, by simpa using h0a⟩
          · rw [if_neg (by tauto), if_neg hd, if_pos hr]; dsimp only; exact Or.inr ⟨by omega, by simpa using h0a⟩
          · exact (hnotC.elim hd hr).elim
        have hm1 : slideOutAux a (m + 1) res.1 res.2 = (h, S) := by
          simp only [slideOutAux, if_pos hnotA1]
          dsimp only [res]
          rw [hback, hm]
        have h1 := ih res.1 res.2 hS1 (m + 1) hm1 (f - 1) (by omega)
        have hEqf : f - 1 + (m + 1) = f + m := by omega
        rw [hEqf] at h1
        exact h1
      · rw [if_neg hnotC]
        have hadd_end : IsAddable a (slideOutAux a m h0 S0).1 := by rw [hm]; exact hadd
        rw [slideOutAux_fuel_indep hadd_end (Nat.le_add_left m f), hm]
  have h0 : slideOutAux a 0 h S = (h, S) := rfl
  have hres := hwalk fIn h S hS 0 h0 fOut hfOut
  simpa using hres

private lemma slideInAux_slideOutAux {a c : YoungDiagram} {fOut fIn : ℕ} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT a c z Q) (hcor : IsCorner c z) (hfIn : fOut ≤ fIn) :
    slideInAux c fIn (slideOutAux a fOut z Q).1 (slideOutAux a fOut z Q).2 = (z, Q) := by
  have hwalk : ∀ (k : ℕ) (z0 : ℕ × ℕ) (Q0 : ℕ × ℕ → ℕ),
      IsHoledSYT a c z0 Q0 →
      (∀ m, slideInAux c m z0 Q0 = (z, Q) →
        ∀ f ≥ k, slideInAux c (f + m) (slideOutAux a k z0 Q0).1 (slideOutAux a k z0 Q0).2 = (z, Q)) := by
    intro k
    induction k with
    | zero =>
      intro z0 Q0 _ m hm f _
      simp only [slideOutAux]
      have hcor_end : IsCorner c (slideInAux c m z0 Q0).1 := by rw [hm]; exact hcor
      rw [slideInAux_fuel_indep hcor_end (Nat.le_add_left m f), hm]
    | succ k ih =>
      intro z0 Q0 hQ0 m hm f hf
      simp only [slideOutAux]
      by_cases hnotA : (0 < z0.1 ∧ (z0.1 - 1, z0.2) ∉ a) ∨ (0 < z0.2 ∧ (z0.1, z0.2 - 1) ∉ a)
      · rw [if_pos hnotA]
        set res := stepOut a z0 Q0
        have hQ1 := stepOut_isHoledSYT hQ0
        have hback := stepIn_stepOut hQ0 hnotA
        have hnotC1 : (res.1.1 + 1, res.1.2) ∈ c ∨ (res.1.1, res.1.2 + 1) ∈ c := by
          have hz0c : z0 ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hQ0.2.1).1
          dsimp only [res, stepOut]
          by_cases hu : 0 < z0.1 ∧ (z0.1 - 1, z0.2) ∉ a <;> by_cases hl : 0 < z0.2 ∧ (z0.1, z0.2 - 1) ∉ a
          · rw [if_pos ⟨hu, hl⟩]; split_ifs
            · exact Or.inl (by convert hz0c using 1; exact Prod.ext (by dsimp; omega) rfl)
            · exact Or.inr (by convert hz0c using 1; exact Prod.ext rfl (by dsimp; omega))
          · rw [if_neg (by tauto), if_pos hu]
            exact Or.inl (by convert hz0c using 1; exact Prod.ext (by dsimp; omega) rfl)
          · rw [if_neg (by tauto), if_neg hu, if_pos hl]
            exact Or.inr (by convert hz0c using 1; exact Prod.ext rfl (by dsimp; omega))
          · exact (hnotA.elim hu hl).elim
        have hm1 : slideInAux c (m + 1) res.1 res.2 = (z, Q) := by
          simp only [slideInAux, if_pos hnotC1]
          dsimp only [res]
          rw [hback, hm]
        have h1 := ih res.1 res.2 hQ1 (m + 1) hm1 (f - 1) (by omega)
        have hEqf : f - 1 + (m + 1) = f + m := by omega
        rw [hEqf] at h1
        exact h1
      · rw [if_neg hnotA]
        have hcor_end : IsCorner c (slideInAux c m z0 Q0).1 := by rw [hm]; exact hcor
        rw [slideInAux_fuel_indep hcor_end (Nat.le_add_left m f), hm]
  have h0 : slideInAux c 0 z Q = (z, Q) := rfl
  have hres := hwalk fOut z Q hQ 0 h0 fIn hfIn
  simpa using hres

private lemma slideInAux_transpose {a c : YoungDiagram} {fuel : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) :
    let res := slideInAux c fuel h S
    slideInAux c.transpose fuel (h.2, h.1) (transS S) = ((res.1.2, res.1.1), transS res.2) := by
  induction fuel generalizing h S with
  | zero => rfl
  | succ fuel ih =>
    simp only [slideInAux]
    have hiff : ((h.2 + 1, h.1) ∈ c.transpose ∨ (h.2, h.1 + 1) ∈ c.transpose) ↔
        ((h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c) := by
      simp only [YoungDiagram.mem_transpose]; tauto
    by_cases hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c
    · rw [if_pos (hiff.mpr hnotC), if_pos hnotC]
      have hd_ne : (h.1 + 1, h.2) ∈ c → (h.1, h.2 + 1) ∈ c → S (h.1 + 1, h.2) ≠ S (h.1, h.2 + 1) := by
        intro hdc hrc hEq
        have hha : h ∉ a := fun hm => (Finset.mem_sdiff.mp hS.2.1).2 ((YoungDiagram.mem_cells _).mpr hm)
        have hdE : (h.1 + 1, h.2) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc,
              fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have hrE : (h.1, h.2 + 1) ∈ (c.cells \ a.cells).erase h :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc,
              fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have := hS.2.2.2.2.1 _ hdE _ hrE hEq
        have := (Prod.mk.inj this).1; omega
      have htr := stepIn_transpose hd_ne
      dsimp only at htr
      rw [htr]
      exact ih (stepIn_isHoledSYT hS)
    · rw [if_neg (fun hm => hnotC (hiff.mp hm)), if_neg hnotC]

/- #### Reading word of skew/holed SYTs & Knuth invariance under `stepIn` -/

private noncomputable def rowCells (c a : YoungDiagram) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range' (a.rowLen r) (c.rowLen r - a.rowLen r)).map (r, ·)

private noncomputable def rowWordHoled (c a : YoungDiagram) (h? : Option (ℕ × ℕ))
    (S : ℕ × ℕ → ℕ) (r : ℕ) : List ℕ :=
  ((rowCells c a r).filter (fun p => decide (h? ≠ some p))).map S

private noncomputable def readRowOf (H : ℕ) (c a : YoungDiagram) (h? : Option (ℕ × ℕ))
    (S : ℕ × ℕ → ℕ) : List ℕ :=
  ((List.range H).reverse.flatMap (rowWordHoled c a h? S))

private noncomputable def readRow (a c : YoungDiagram) (S : ℕ × ℕ → ℕ) : List ℕ :=
  readRowOf c.card c a none S

private noncomputable def toTab (b : YoungDiagram) (P : ℕ × ℕ → ℕ) : List (List ℕ) :=
  (List.range (b.colLen 0)).map (rowWordHoled b ⊥ none P)

private lemma mem_rowCells_iff {c a : YoungDiagram} (hac : a ≤ c) {r : ℕ} {p : ℕ × ℕ} :
    p ∈ rowCells c a r ↔ p.1 = r ∧ p ∈ c.cells \ a.cells := by
  rcases p with ⟨r', j'⟩
  simp only [rowCells, List.mem_map, List.mem_range'_1, Finset.mem_sdiff, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen]
  have hle : a.rowLen r ≤ c.rowLen r := row_mono hac r
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, hc, ha⟩
    exact ⟨j', ⟨by omega, by omega⟩, rfl⟩

private lemma rowCells_nodup (c a : YoungDiagram) (r : ℕ) : (rowCells c a r).Nodup := by
  unfold rowCells
  exact (List.nodup_range').map (fun _ _ h => (Prod.mk.inj h).2)

private lemma rowWordHoled_eq_nil_of_ge {c a : YoungDiagram} {h? : Option (ℕ × ℕ)}
    {S : ℕ × ℕ → ℕ} {r : ℕ} (hr : c.colLen 0 ≤ r) :
    rowWordHoled c a h? S r = [] := by
  have h0 : c.rowLen r = 0 := by
    by_contra hpos
    have hm : (r, 0) ∈ c := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp hm
    omega
  simp [rowWordHoled, rowCells, h0]

private lemma readRowOf_eq_of_ge {c a : YoungDiagram} {h? : Option (ℕ × ℕ)}
    {S : ℕ × ℕ → ℕ} {H1 H2 : ℕ} (h1 : c.colLen 0 ≤ H1) (h2 : c.colLen 0 ≤ H2) :
    readRowOf H1 c a h? S = readRowOf H2 c a h? S := by
  have hstep : ∀ H, c.colLen 0 ≤ H → readRowOf (H + 1) c a h? S = readRowOf H c a h? S := by
    intro H hH
    simp only [readRowOf, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.flatMap_cons, rowWordHoled_eq_nil_of_ge hH]
  have hbase : ∀ H, c.colLen 0 ≤ H → readRowOf H c a h? S = readRowOf (c.colLen 0) c a h? S := by
    intro H hH
    induction H with
    | zero =>
      have h0 : c.colLen 0 = 0 := by omega
      rw [h0]
    | succ H ih =>
      rcases eq_or_lt_of_le hH with hEq | hlt
      · rw [hEq]
      · rw [hstep H (by omega), ih (by omega)]
  rw [hbase H1 h1, hbase H2 h2]

private lemma readRow_straight_eq_toTab {b : YoungDiagram} {P : ℕ × ℕ → ℕ} :
    readRow ⊥ b P = (toTab b P).reverse.flatten := by
  have hcol_le : b.colLen 0 ≤ b.card := by
    by_cases h0 : b.colLen 0 = 0
    · omega
    · have hm : (b.colLen 0 - 1, 0) ∈ b := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have := row_lt_card hm; omega
  unfold readRow toTab
  rw [readRowOf_eq_of_ge hcol_le le_rfl]
  unfold readRowOf
  have h1 : ∀ (l : List ℕ) (f : ℕ → List ℕ), l.reverse.flatMap f = (l.map f).reverse.flatten := by
    intro l f
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  exact h1 _ _

private lemma toTab_isTab {b : YoungDiagram} {P : ℕ × ℕ → ℕ} (hP : IsSkewSYT ⊥ b P) :
    IsTab (toTab b P) := by
  have hbot : ∀ r, (⊥ : YoungDiagram).rowLen r = 0 := fun r => by
    by_contra hpos
    have hm : (r, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
    exact (YoungDiagram.notMem_bot _) hm
  have hrow_eq : ∀ r, rowWordHoled b ⊥ none P r = (List.range (b.rowLen r)).map fun j => P (r, j) := by
    intro r
    simp only [rowWordHoled, rowCells, hbot r, Nat.sub_zero, ne_eq, reduceCtorEq, not_false_eq_true,
      decide_true, List.filter_true, List.map_map, ← List.range_eq_range']
    rfl
  have hmem_sdiff : ∀ r j, j < b.rowLen r → (r, j) ∈ b.cells \ (⊥ : YoungDiagram).cells := by
    intro r j hj
    exact Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj),
      fun h => (YoungDiagram.notMem_bot _) ((YoungDiagram.mem_cells _).mp h)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro row hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    rw [List.mem_range] at hr
    rw [hrow_eq r]
    have hpos : 0 < b.rowLen r := by
      have hm : (r, 0) ∈ b := YoungDiagram.mem_iff_lt_colLen.mpr hr
      exact YoungDiagram.mem_iff_lt_rowLen.mp hm
    intro hnil
    have := congrArg List.length hnil
    simp at this; omega
  · intro row hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    rw [hrow_eq r, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact hP.2.2.2.2.1 (r, i) (hmem_sdiff r i hi) (r, j) (hmem_sdiff r j hj) rfl hij
  · intro i j hi hj
    simp only [toTab, List.length_map, List.length_range] at hi
    simp only [toTab, List.getElem_map, List.getElem_range, hrow_eq, List.length_map, List.length_range] at hj ⊢
    have hj' : j < b.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (b.up_left_mem (Nat.le_succ i) le_rfl (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
    refine ⟨hj', ?_⟩
    exact hP.2.2.2.2.2 (i, j) (hmem_sdiff i j hj') (i + 1, j) (hmem_sdiff (i + 1) j hj) rfl (Nat.lt_succ_self i)

private lemma toTab_inj {b1 b2 : YoungDiagram} {P1 P2 : ℕ × ℕ → ℕ}
    (h1 : IsSkewSYT ⊥ b1 P1) (h2 : IsSkewSYT ⊥ b2 P2)
    (hEq : toTab b1 P1 = toTab b2 P2) : b1 = b2 ∧ P1 = P2 := by
  have hbot : ∀ r, (⊥ : YoungDiagram).rowLen r = 0 := fun r => by
    by_contra hpos
    have hm : (r, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
    exact (YoungDiagram.notMem_bot _) hm
  have hrow_eq : ∀ (b : YoungDiagram) (P : ℕ × ℕ → ℕ) r,
      rowWordHoled b ⊥ none P r = (List.range (b.rowLen r)).map fun j => P (r, j) := fun b P r => by
    simp only [rowWordHoled, rowCells, hbot r, Nat.sub_zero, ne_eq, reduceCtorEq, not_false_eq_true,
      decide_true, List.filter_true, List.map_map, ← List.range_eq_range']
    rfl
  have hcol : b1.colLen 0 = b2.colLen 0 := by
    have := congrArg List.length hEq; simpa [toTab] using this
  have hrows : ∀ r, b1.rowLen r = b2.rowLen r := by
    intro r
    by_cases hr : r < b1.colLen 0
    · have hr2 : r < b2.colLen 0 := hcol ▸ hr
      have hget := congrArg (fun l => l[r]?) hEq
      simp only [toTab, List.getElem?_map, List.getElem?_range hr, List.getElem?_range hr2,
        Option.map_some, Option.some.injEq, hrow_eq] at hget
      have := congrArg List.length hget; simpa using this
    · have h10 : b1.rowLen r = 0 := by
        by_contra hpos
        have hm : (r, 0) ∈ b1 := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
        exact hr (YoungDiagram.mem_iff_lt_colLen.mp hm)
      have h20 : b2.rowLen r = 0 := by
        by_contra hpos
        have hm : (r, 0) ∈ b2 := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
        exact hr (hcol ▸ YoungDiagram.mem_iff_lt_colLen.mp hm)
      omega
  have hb : b1 = b2 := YoungDiagram.ext_iff.mpr (by
    ext ⟨r, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrows])
  subst hb
  refine ⟨rfl, ?_⟩
  ext ⟨r, j⟩
  by_cases hj : j < b1.rowLen r
  · have hr : r < b1.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (b1.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
    have hget := congrArg (fun l => l[r]?) hEq
    simp only [toTab, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.some.injEq, hrow_eq] at hget
    have hjget := congrArg (fun l => l[j]?) hget
    simpa [List.getElem?_map, List.getElem?_range hj] using hjget
  · have hnot : (r, j) ∉ b1.cells \ (⊥ : YoungDiagram).cells := by
      intro hm; exact hj (YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hm).1))
    rw [h1.2.1 _ hnot, h2.2.1 _ hnot]

private lemma readRowOf_nodup {a c : YoungDiagram} {H : ℕ} {h? : Option (ℕ × ℕ)} {S : ℕ × ℕ → ℕ}
    (hac : a ≤ c)
    (hinj : ∀ p ∈ (match h? with | none => c.cells \ a.cells | some h => (c.cells \ a.cells).erase h),
      ∀ q ∈ (match h? with | none => c.cells \ a.cells | some h => (c.cells \ a.cells).erase h),
      S p = S q → p = q) :
    (readRowOf H c a h? S).Nodup := by
  unfold readRowOf
  -- Build flatMap of cells first, prove it's Nodup and all cells lie in domain, then map S!
  let cellList : List (ℕ × ℕ) :=
    (List.range H).reverse.flatMap fun r => (rowCells c a r).filter (fun p => decide (h? ≠ some p))
  have hmap : ((List.range H).reverse.flatMap (rowWordHoled c a h? S)) = cellList.map S := by
    simp only [cellList, List.map_flatMap]
    rfl
  rw [hmap]
  have hcell_nodup : cellList.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => (rowCells_nodup c a r).filter _, ?_⟩
    refine (List.nodup_range.reverse).imp fun hne p hp1 hp2 => ?_
    rw [List.mem_filter] at hp1 hp2
    have h1 := ((mem_rowCells_iff hac).mp hp1.1).1
    have h2 := ((mem_rowCells_iff hac).mp hp2.1).1
    exact hne (h2.symm.trans h1)
  have hmem_dom : ∀ p ∈ cellList, p ∈ (match h? with | none => c.cells \ a.cells | some h => (c.cells \ a.cells).erase h) := by
    intro p hp
    simp only [cellList, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨r, _, hpr, hne⟩ := hp
    have hpm := ((mem_rowCells_iff hac).mp hpr).2
    cases h? with
    | none => exact hpm
    | some h => exact Finset.mem_erase.mpr ⟨fun e => hne (congrArg some e.symm), hpm⟩
  exact hcell_nodup.map_on (fun p hp q hq hEq => hinj p (hmem_dom p hp) q (hmem_dom q hq) hEq)

/-- Opening a hole at an inner corner `p` of `a` does not change `readRowOf` (since `p` is excluded!). -/
private lemma readRowOf_openHole {a c : YoungDiagram} (hac : a ≤ c) {p : ℕ × ℕ} (hp : IsCorner a p)
    {H : ℕ} (S : ℕ × ℕ → ℕ) :
    readRowOf H c (eraseCorner a p hp) (some p) S = readRowOf H c a none S := by
  unfold readRowOf
  congr 1; funext r
  unfold rowWordHoled
  congr 1
  -- Show the filtered cell lists in row `r` are equal!
  have hmem : ∀ x, x ∈ (rowCells c (eraseCorner a p hp) r).filter (fun q => decide (some p ≠ some q)) ↔
      x ∈ (rowCells c a r).filter (fun q => decide ((none : Option (ℕ × ℕ)) ≠ some q)) := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, ne_eq, Option.some.injEq, reduceCtorEq,
      not_false_eq_true, and_true, mem_rowCells_iff ((eraseCorner_le hp).trans hac),
      mem_rowCells_iff hac, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
    by_cases hxp : x = p
    · subst hxp; simp [hp.1]
    · simp [hxp, Ne.symm hxp]
  -- Both lists are strictly increasing in `.2` with same first coordinate `r`, hence equal!
  have hsorted : ∀ (l1 l2 : List (ℕ × ℕ)),
      l1.Pairwise (fun x y => x.2 < y.2) → l2.Pairwise (fun x y => x.2 < y.2) →
      (∀ x ∈ l1, x.1 = r) → (∀ x ∈ l2, x.1 = r) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ _ _ hiff
      cases l2 with
      | nil => rfl
      | cons b bs => exfalso; exact (List.not_mem_nil (a := b)) ((hiff b).mpr (by simp))
    | cons a1 t1 ih =>
      intro l2 hp1 hp2 hr1 hr2 hiff
      cases l2 with
      | nil => exfalso; exact (List.not_mem_nil (a := a1)) ((hiff a1).mp (by simp))
      | cons a2 t2 =>
        rw [List.pairwise_cons] at hp1 hp2
        have ha1_in : a1 ∈ a2 :: t2 := (hiff a1).mp (by simp)
        have ha2_in : a2 ∈ a1 :: t1 := (hiff a2).mpr (by simp)
        have hEq : a1 = a2 := by
          rcases List.mem_cons.mp ha1_in with h | h1
          · exact h
          · rcases List.mem_cons.mp ha2_in with h | h2
            · exact h.symm
            · exfalso; exact lt_asymm (hp1.1 a2 h2) (hp2.1 a1 h1)
        subst hEq
        congr 1
        refine ih t2 hp1.2 hp2.2 (fun x hx => hr1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hr2 x (List.mem_cons_of_mem _ hx)) (fun x => ?_)
        constructor
        · intro hx
          rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with rfl | ht
          · exfalso; exact lt_irrefl _ (hp1.1 x hx)
          · exact ht
        · intro hx
          rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx)) with rfl | ht
          · exfalso; exact lt_irrefl _ (hp2.1 x hx)
          · exact ht
  have hrc_pw : ∀ (d : YoungDiagram), (rowCells c d r).Pairwise (fun x y => x.2 < y.2) := fun d => by
    unfold rowCells
    rw [List.pairwise_map]
    exact List.pairwise_lt_range' (step := 1) Nat.zero_lt_one
  exact hsorted _ _ ((hrc_pw _).filter _) ((hrc_pw _).filter _)
    (fun x hx => ((mem_rowCells_iff ((eraseCorner_le hp).trans hac)).mp (List.mem_filter.mp hx).1).1)
    (fun x hx => ((mem_rowCells_iff hac).mp (List.mem_filter.mp hx).1).1) hmem

/-- Closing a hole at an outer corner `q` of `c` does not change `readRowOf`. -/
private lemma readRowOf_closeHole {a c : YoungDiagram} {q : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c q S) (hq : IsCorner c q) {H : ℕ} :
    readRowOf H (eraseCorner c q hq) a none S = readRowOf H c a (some q) S := by
  have hle : a ≤ eraseCorner c q hq := (closeHole_isSkewSYT hS hq).1
  unfold readRowOf
  congr 1; funext r
  unfold rowWordHoled
  congr 1
  have hmem : ∀ x, x ∈ (rowCells (eraseCorner c q hq) a r).filter (fun p => decide ((none : Option (ℕ × ℕ)) ≠ some p)) ↔
      x ∈ (rowCells c a r).filter (fun p => decide (some q ≠ some p)) := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, ne_eq, Option.some.injEq, reduceCtorEq,
      not_false_eq_true, and_true, mem_rowCells_iff hle, mem_rowCells_iff hS.1,
      Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
    tauto
  have hsorted : ∀ (l1 l2 : List (ℕ × ℕ)),
      l1.Pairwise (fun x y => x.2 < y.2) → l2.Pairwise (fun x y => x.2 < y.2) →
      (∀ x ∈ l1, x.1 = r) → (∀ x ∈ l2, x.1 = r) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ _ _ hiff
      cases l2 with
      | nil => rfl
      | cons b bs => exfalso; exact (List.not_mem_nil (a := b)) ((hiff b).mpr (by simp))
    | cons a1 t1 ih =>
      intro l2 hp1 hp2 hr1 hr2 hiff
      cases l2 with
      | nil => exfalso; exact (List.not_mem_nil (a := a1)) ((hiff a1).mp (by simp))
      | cons a2 t2 =>
        rw [List.pairwise_cons] at hp1 hp2
        have hEq : a1 = a2 := by
          rcases List.mem_cons.mp ((hiff a1).mp (by simp)) with h | h1
          · exact h
          · rcases List.mem_cons.mp ((hiff a2).mpr (by simp)) with h | h2
            · exact h.symm
            · exfalso; exact lt_asymm (hp1.1 a2 h2) (hp2.1 a1 h1)
        subst hEq
        congr 1
        refine ih t2 hp1.2 hp2.2 (fun x hx => hr1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hr2 x (List.mem_cons_of_mem _ hx)) (fun x => ?_)
        constructor
        · intro hx
          rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with rfl | ht
          · exfalso; exact lt_irrefl _ (hp1.1 x hx)
          · exact ht
        · intro hx
          rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx)) with rfl | ht
          · exfalso; exact lt_irrefl _ (hp2.1 x hx)
          · exact ht
  have hrc_pw : ∀ (d : YoungDiagram), (rowCells d a r).Pairwise (fun x y => x.2 < y.2) := fun d => by
    unfold rowCells
    rw [List.pairwise_map]
    exact List.pairwise_lt_range' (step := 1) Nat.zero_lt_one
  exact hsorted _ _ ((hrc_pw _).filter _) ((hrc_pw _).filter _)
    (fun x hx => ((mem_rowCells_iff hle).mp (List.mem_filter.mp hx).1).1)
    (fun x hx => ((mem_rowCells_iff hS.1).mp (List.mem_filter.mp hx).1).1) hmem

/-- Every atomic `stepIn` preserves the Knuth equivalence class of `readRowOf`. -/
private lemma stepIn_knuthEq {a c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) {H : ℕ} (hH : c.card ≤ H) :
    KnuthEq (readRowOf H c a (some h) S)
            (readRowOf H c a (some (stepIn c h S).1) (stepIn c h S).2) := by
  obtain ⟨hac, hh, hzero, hlt, hinj, hrow, hcol⟩ := hS
  have hha : h ∉ a := fun hm => (Finset.mem_sdiff.mp hh).2 ((YoungDiagram.mem_cells _).mpr hm)
  have hhc : h ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hh).1
  have h_east : ∀ (hrc : (h.1, h.2 + 1) ∈ c),
      let r := (h.1, h.2 + 1)
      let S' := Function.update (Function.update S h (S r)) r 0
      readRowOf H c a (some h) S = readRowOf H c a (some r) S' := by
    intro hrc r S'
    unfold readRowOf
    congr 1; funext row
    by_cases hrow_eq : row = h.1
    · subst hrow_eq
      -- In row `h.1`, `h = (h.1, h.2)` and `r = (h.1, h.2 + 1)` are consecutive elements of `rowCells c a h.1`!
      have ha_le : a.rowLen h.1 ≤ h.2 := by
        by_contra hlt'; exact hha (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      have hc_gt : h.2 + 1 < c.rowLen h.1 := YoungDiagram.mem_iff_lt_rowLen.mp hrc
      -- Split `List.range' (a.rowLen h.1) (c.rowLen h.1 - a.rowLen h.1)` at `h.2` and `h.2 + 1`!
      have hsplit : List.range' (a.rowLen h.1) (c.rowLen h.1 - a.rowLen h.1) =
          List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1) ++ [h.2, h.2 + 1] ++
          List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2)) := by
        have h1 : c.rowLen h.1 - a.rowLen h.1 = (h.2 - a.rowLen h.1) + (2 + (c.rowLen h.1 - (h.2 + 2))) := by omega
        rw [h1, ← List.range'_append, ← List.range'_append]
        have he1 : a.rowLen h.1 + 1 * (h.2 - a.rowLen h.1) = h.2 := by omega
        rw [he1]
        simp [List.range', List.append_assoc]
      have hL : ∀ j ∈ List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1),
          (h.1, j) ≠ h ∧ (h.1, j) ≠ r := by
        intro j hj; rw [List.mem_range'_1] at hj
        exact ⟨fun e => by have := (Prod.mk.inj e).2; omega,
          fun e => by have := (Prod.mk.inj e).2; omega⟩
      have hR : ∀ j ∈ List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2)),
          (h.1, j) ≠ h ∧ (h.1, j) ≠ r := by
        intro j hj; rw [List.mem_range'_1] at hj
        exact ⟨fun e => by have := (Prod.mk.inj e).2; omega,
          fun e => by have := (Prod.mk.inj e).2; omega⟩
      have hfiltL1 : ((List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1)).map (h.1, ·)).filter
          (fun p => decide (some h ≠ some p)) =
          (List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1)).map (h.1, ·) := by
        rw [List.filter_eq_self]
        intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        simp [(hL j hj).1.symm]
      have hfiltL2 : ((List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1)).map (h.1, ·)).filter
          (fun p => decide (some r ≠ some p)) =
          (List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1)).map (h.1, ·) := by
        rw [List.filter_eq_self]
        intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        simp [(hL j hj).2.symm]
      have hfiltR1 : ((List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2))).map (h.1, ·)).filter
          (fun p => decide (some h ≠ some p)) =
          (List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2))).map (h.1, ·) := by
        rw [List.filter_eq_self]
        intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        simp [(hR j hj).1.symm]
      have hfiltR2 : ((List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2))).map (h.1, ·)).filter
          (fun p => decide (some r ≠ some p)) =
          (List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2))).map (h.1, ·) := by
        rw [List.filter_eq_self]
        intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        simp [(hR j hj).2.symm]
      have hmapL : ((List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1)).map (h.1, ·)).map S' =
          ((List.range' (a.rowLen h.1) (h.2 - a.rowLen h.1)).map (h.1, ·)).map S := by
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        simp [S', (hL j hj).1, (hL j hj).2]
      have hmapR : ((List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2))).map (h.1, ·)).map S' =
          ((List.range' (h.2 + 2) (c.rowLen h.1 - (h.2 + 2))).map (h.1, ·)).map S := by
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        simp [S', (hR j hj).1, (hR j hj).2]
      have hne_hr : h ≠ r := fun e => by have := (Prod.mk.inj e).2; omega
      have hS'h : S' h = S r := by simp [S', hne_hr]
      simp only [rowWordHoled, rowCells, hsplit, List.map_append, List.filter_append,
        hfiltL1, hfiltL2, hfiltR1, hfiltR2, hmapL, hmapR]
      simp [r, hne_hr, hne_hr.symm, hS'h]
    · -- Other rows: neither `h` nor `r` is in `row`!
      simp only [rowWordHoled]
      have hf1 : (rowCells c a row).filter (fun p => decide (some h ≠ some p)) = rowCells c a row := by
        rw [List.filter_eq_self]; intro p hp
        have hp1 := ((mem_rowCells_iff hac).mp hp).1
        simp [show h ≠ p from fun e => hrow_eq (by rw [← hp1, ← e])]
      have hf2 : (rowCells c a row).filter (fun p => decide (some r ≠ some p)) = rowCells c a row := by
        rw [List.filter_eq_self]; intro p hp
        have hp1 := ((mem_rowCells_iff hac).mp hp).1
        simp [show r ≠ p from fun e => hrow_eq (by rw [← hp1, ← e])]
      rw [hf1, hf2]
      refine List.map_congr_left fun p hp => ?_
      have hp1 := ((mem_rowCells_iff hac).mp hp).1
      have hph : p ≠ h := fun e => hrow_eq (by rw [← hp1, e])
      have hpr : p ≠ r := fun e => hrow_eq (by rw [← hp1, e])
      simp [S', hph, hpr]
  have h_south : ∀ (hdc : (h.1 + 1, h.2) ∈ c),
      ((h.1, h.2 + 1) ∈ c → S (h.1 + 1, h.2) < S (h.1, h.2 + 1)) →
      let d := (h.1 + 1, h.2)
      let S' := Function.update (Function.update S h (S d)) d 0
      KnuthEq (readRowOf H c a (some h) S) (readRowOf H c a (some d) S') := by
    intro hdc hcmp d S'
    have hd1_lt_H : h.1 + 1 < H := lt_of_lt_of_le (row_lt_card hdc) hH
    -- Split `(List.range H).reverse` around `[h.1 + 1, h.1]`!
    have hsplitH : (List.range H).reverse =
        (List.range' (h.1 + 2) (H - (h.1 + 2))).reverse ++ [h.1 + 1, h.1] ++
        (List.range h.1).reverse := by
      have h1 : H = h.1 + (2 + (H - (h.1 + 2))) := by omega
      conv_lhs => rw [h1, List.range_eq_range', ← List.range'_append, ← List.range'_append]
      simp only [Nat.zero_add, Nat.one_mul, List.reverse_append, List.append_assoc]
      have h2 : List.range' h.1 2 = [h.1, h.1 + 1] := rfl
      rw [h2]
      simp [← List.range_eq_range']
    have hother : ∀ row, row ≠ h.1 → row ≠ h.1 + 1 →
        rowWordHoled c a (some h) S row = rowWordHoled c a (some d) S' row := by
      intro row hr0 hr1
      simp only [rowWordHoled]
      have hf1 : (rowCells c a row).filter (fun p => decide (some h ≠ some p)) = rowCells c a row := by
        rw [List.filter_eq_self]; intro p hp
        have hp1 := ((mem_rowCells_iff hac).mp hp).1
        simp [show h ≠ p from fun e => hr0 (by rw [← hp1, ← e])]
      have hf2 : (rowCells c a row).filter (fun p => decide (some d ≠ some p)) = rowCells c a row := by
        rw [List.filter_eq_self]; intro p hp
        have hp1 := ((mem_rowCells_iff hac).mp hp).1
        simp [show d ≠ p from fun e => hr1 (by rw [← hp1, ← e])]
      rw [hf1, hf2]
      refine List.map_congr_left fun p hp => ?_
      have hp1 := ((mem_rowCells_iff hac).mp hp).1
      have hph : p ≠ h := fun e => hr0 (by rw [← hp1, e])
      have hpd : p ≠ d := fun e => hr1 (by rw [← hp1, e])
      simp [S', hph, hpd]
    have hpre_eq : (List.range' (h.1 + 2) (H - (h.1 + 2))).reverse.flatMap (rowWordHoled c a (some h) S) =
        (List.range' (h.1 + 2) (H - (h.1 + 2))).reverse.flatMap (rowWordHoled c a (some d) S') := by
      refine List.flatMap_congr fun row hrow => ?_
      rw [List.mem_reverse, List.mem_range'_1] at hrow
      exact hother row (by omega) (by omega)
    have hsuf_eq : (List.range h.1).reverse.flatMap (rowWordHoled c a (some h) S) =
        (List.range h.1).reverse.flatMap (rowWordHoled c a (some d) S') := by
      refine List.flatMap_congr fun row hrow => ?_
      rw [List.mem_reverse, List.mem_range] at hrow
      exact hother row (by omega) (by omega)
    unfold readRowOf
    rw [hsplitH, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      hpre_eq, hsuf_eq]
    refine knuthEq_append_right _ (knuthEq_append_left _ ?_)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    -- Now decompose row `h.1 + 1` and row `h.1` around column `h.2`!
    set r0 := h.1
    set s := h.2
    have ha0_le_s : a.rowLen r0 ≤ s := by
      by_contra hlt'
      dsimp [r0, s] at hlt'
      exact hha (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have ha1_le_a0 : a.rowLen (r0 + 1) ≤ a.rowLen r0 := a.rowLen_anti r0 (r0 + 1) (Nat.le_succ r0)
    have hc1_le_c0 : c.rowLen (r0 + 1) ≤ c.rowLen r0 := c.rowLen_anti r0 (r0 + 1) (Nat.le_succ r0)
    have hs_lt_c1 : s < c.rowLen (r0 + 1) := YoungDiagram.mem_iff_lt_rowLen.mp hdc
    let P_cols := List.range' (a.rowLen (r0 + 1)) (a.rowLen r0 - a.rowLen (r0 + 1))
    let Q_cols := List.range' (a.rowLen r0) (s - a.rowLen r0)
    let RB_cols := List.range' (s + 1) (c.rowLen (r0 + 1) - (s + 1))
    let V_cols := List.range' (c.rowLen (r0 + 1)) (c.rowLen r0 - c.rowLen (r0 + 1))
    let P := P_cols.map fun j => S (r0 + 1, j)
    let Q := Q_cols.map fun j => S (r0 + 1, j)
    let RB := RB_cols.map fun j => S (r0 + 1, j)
    let LA := Q_cols.map fun j => S (r0, j)
    let U := RB_cols.map fun j => S (r0, j)
    let V := V_cols.map fun j => S (r0, j)
    let z := S (r0 + 1, s)
    have hsplit1 : List.range' (a.rowLen (r0 + 1)) (c.rowLen (r0 + 1) - a.rowLen (r0 + 1)) =
        P_cols ++ Q_cols ++ [s] ++ RB_cols := by
      have he : c.rowLen (r0 + 1) - a.rowLen (r0 + 1) =
          (a.rowLen r0 - a.rowLen (r0 + 1)) + ((s - a.rowLen r0) + (1 + (c.rowLen (r0 + 1) - (s + 1)))) := by omega
      rw [he, ← List.range'_append, ← List.range'_append, ← List.range'_append]
      simp only [Nat.one_mul]
      have e1 : a.rowLen (r0 + 1) + (a.rowLen r0 - a.rowLen (r0 + 1)) = a.rowLen r0 := by omega
      have e2 : a.rowLen r0 + (s - a.rowLen r0) = s := by omega
      rw [e1, e2]
      simp [P_cols, Q_cols, RB_cols, List.range', List.append_assoc]
    have hsplit0 : List.range' (a.rowLen r0) (c.rowLen r0 - a.rowLen r0) =
        Q_cols ++ [s] ++ RB_cols ++ V_cols := by
      have he : c.rowLen r0 - a.rowLen r0 =
          (s - a.rowLen r0) + (1 + ((c.rowLen (r0 + 1) - (s + 1)) + (c.rowLen r0 - c.rowLen (r0 + 1)))) := by omega
      rw [he, ← List.range'_append, ← List.range'_append, ← List.range'_append]
      simp only [Nat.one_mul]
      have e1 : a.rowLen r0 + (s - a.rowLen r0) = s := by omega
      have e2 : s + 1 + (c.rowLen (r0 + 1) - (s + 1)) = c.rowLen (r0 + 1) := by omega
      rw [e1, e2]
      simp [Q_cols, RB_cols, V_cols, List.range', List.append_assoc]
    have hne_hd : h ≠ d := fun e => by have := (Prod.mk.inj e).1; omega
    have hS'h : S' h = z := by simp [S', hne_hd, z, d, r0, s]
    -- Helper to simplify filtered/mapped row chunks!
    have hfilt_ne : ∀ (row : ℕ) (cols : List ℕ) (pt : ℕ × ℕ), (∀ j ∈ cols, (row, j) ≠ pt) →
        (cols.map (row, ·)).filter (fun p => decide (some pt ≠ some p)) = cols.map (row, ·) := by
      intro row cols pt hne
      rw [List.filter_eq_self]
      intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      simp [(hne j hj).symm]
    have hmap_S' : ∀ (row : ℕ) (cols : List ℕ), (∀ j ∈ cols, (row, j) ≠ h ∧ (row, j) ≠ d) →
        (cols.map (row, ·)).map S' = cols.map (fun j => S (row, j)) := by
      intro row cols hne
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      simp [S', (hne j hj).1, (hne j hj).2]
    have hmap_S : ∀ (row : ℕ) (cols : List ℕ),
        (cols.map (row, ·)).map S = cols.map (fun j => S (row, j)) := by
      intro row cols; rw [List.map_map]; rfl
    have hL1 : rowWordHoled c a (some h) S (r0 + 1) = P ++ Q ++ [z] ++ RB := by
      simp only [rowWordHoled, rowCells, hsplit1, List.map_append, List.filter_append]
      rw [hfilt_ne (r0 + 1) P_cols h (fun j _ e => by have := (Prod.mk.inj e).1; omega),
        hfilt_ne (r0 + 1) Q_cols h (fun j _ e => by have := (Prod.mk.inj e).1; omega),
        hfilt_ne (r0 + 1) [s] h (fun j _ e => by have := (Prod.mk.inj e).1; omega),
        hfilt_ne (r0 + 1) RB_cols h (fun j _ e => by have := (Prod.mk.inj e).1; omega)]
      simp [hmap_S, P, Q, RB, z]
    have hL0 : rowWordHoled c a (some h) S r0 = LA ++ U ++ V := by
      simp only [rowWordHoled, rowCells, hsplit0, List.map_append, List.filter_append]
      rw [hfilt_ne r0 Q_cols h (fun j hj e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega),
        hfilt_ne r0 RB_cols h (fun j hj e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega),
        hfilt_ne r0 V_cols h (fun j hj e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega)]
      have hdrop : (([s] : List ℕ).map (r0, ·)).filter (fun p => decide (some h ≠ some p)) = [] := by
        simp [r0, s]
      rw [hdrop]
      simp [hmap_S, LA, U, V, List.append_assoc]
    have hR1 : rowWordHoled c a (some d) S' (r0 + 1) = P ++ Q ++ RB := by
      simp only [rowWordHoled, rowCells, hsplit1, List.map_append, List.filter_append]
      rw [hfilt_ne (r0 + 1) P_cols d (fun j hj e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega),
        hfilt_ne (r0 + 1) Q_cols d (fun j hj e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega),
        hfilt_ne (r0 + 1) RB_cols d (fun j hj e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega)]
      have hdrop : (([s] : List ℕ).map (r0 + 1, ·)).filter (fun p => decide (some d ≠ some p)) = [] := by
        simp [d, r0, s]
      rw [hdrop, List.map_nil, List.append_nil]
      rw [hmap_S' (r0 + 1) P_cols (fun j hj => ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            fun e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega⟩),
        hmap_S' (r0 + 1) Q_cols (fun j hj => ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            fun e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega⟩),
        hmap_S' (r0 + 1) RB_cols (fun j hj => ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            fun e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega⟩)]
    have hR0 : rowWordHoled c a (some d) S' r0 = LA ++ [z] ++ U ++ V := by
      simp only [rowWordHoled, rowCells, hsplit0, List.map_append, List.filter_append]
      rw [hfilt_ne r0 Q_cols d (fun j _ e => by have := (Prod.mk.inj e).1; omega),
        hfilt_ne r0 [s] d (fun j _ e => by have := (Prod.mk.inj e).1; omega),
        hfilt_ne r0 RB_cols d (fun j _ e => by have := (Prod.mk.inj e).1; omega),
        hfilt_ne r0 V_cols d (fun j _ e => by have := (Prod.mk.inj e).1; omega)]
      simp only [List.map_cons, List.map_nil]
      rw [hmap_S' r0 Q_cols (fun j hj => ⟨fun e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega,
            fun e => by have := (Prod.mk.inj e).1; omega⟩),
        hmap_S' r0 RB_cols (fun j hj => ⟨fun e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega,
            fun e => by have := (Prod.mk.inj e).1; omega⟩),
        hmap_S' r0 V_cols (fun j hj => ⟨fun e => by rw [List.mem_range'_1] at hj; have := (Prod.mk.inj e).2; omega,
            fun e => by have := (Prod.mk.inj e).1; omega⟩)]
      have hh_eq : (r0, s) = h := Prod.ext rfl rfl
      rw [hh_eq, hS'h]
    rw [hL1, hL0, hR1, hR0]
    -- Verify the hypotheses of `knuth_two_row_slide`!
    have hmem_E1 : ∀ j, a.rowLen (r0 + 1) ≤ j → j < c.rowLen (r0 + 1) →
        (r0 + 1, j) ∈ (c.cells \ a.cells).erase h := by
      intro j hj1 hj2
      exact Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj2),
          fun hm => by have := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hm); omega⟩⟩
    have hmem_E0 : ∀ j, a.rowLen r0 ≤ j → j < c.rowLen r0 → j ≠ s →
        (r0, j) ∈ (c.cells \ a.cells).erase h := by
      intro j hj1 hj2 hjs
      exact Finset.mem_erase.mpr ⟨fun e => hjs (Prod.mk.inj e).2,
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj2),
          fun hm => by have := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hm); omega⟩⟩
    have hd_E : (r0 + 1, s) ∈ (c.cells \ a.cells).erase h := hmem_E1 s (by omega) hs_lt_c1
    have hQ_pw : Q.Pairwise (· < ·) := by
      simp only [Q, Q_cols, List.pairwise_map]
      exact (List.pairwise_lt_range' (step := 1) Nat.zero_lt_one).imp_of_mem fun {j1 j2} hj1 hj2 hlt' => by
        rw [List.mem_range'_1] at hj1 hj2
        exact hrow _ (hmem_E1 j1 (by omega) (by omega)) _ (hmem_E1 j2 (by omega) (by omega)) rfl hlt'
    have hRB_pw : RB.Pairwise (· < ·) := by
      simp only [RB, RB_cols, List.pairwise_map]
      exact (List.pairwise_lt_range' (step := 1) Nat.zero_lt_one).imp_of_mem fun {j1 j2} hj1 hj2 hlt' => by
        rw [List.mem_range'_1] at hj1 hj2
        exact hrow _ (hmem_E1 j1 (by omega) (by omega)) _ (hmem_E1 j2 (by omega) (by omega)) rfl hlt'
    have hU_pw : U.Pairwise (· < ·) := by
      simp only [U, RB_cols, List.pairwise_map]
      exact (List.pairwise_lt_range' (step := 1) Nat.zero_lt_one).imp_of_mem fun {j1 j2} hj1 hj2 hlt' => by
        rw [List.mem_range'_1] at hj1 hj2
        exact hrow _ (hmem_E0 j1 (by omega) (by omega) (by omega)) _ (hmem_E0 j2 (by omega) (by omega) (by omega)) rfl hlt'
    have hltL : ∀ (i : ℕ) (h1 : i < Q.length) (h2 : i < LA.length), LA[i]'h2 < Q[i]'h1 := by
      intro i h1 h2
      simp only [Q, LA, Q_cols, List.length_map, List.length_range'] at h1 h2
      simp only [Q, LA, Q_cols, List.getElem_map, List.getElem_range']
      exact hcol _ (hmem_E0 _ (by omega) (by omega) (by omega)) _ (hmem_E1 _ (by omega) (by omega)) rfl (Nat.lt_succ_self _)
    have hltR : ∀ (i : ℕ) (h1 : i < RB.length) (h2 : i < U.length), U[i]'h2 < RB[i]'h1 := by
      intro i h1 h2
      simp only [RB, U, RB_cols, List.length_map, List.length_range'] at h1 h2
      simp only [RB, U, RB_cols, List.getElem_map, List.getElem_range']
      exact hcol _ (hmem_E0 _ (by omega) (by omega) (by omega)) _ (hmem_E1 _ (by omega) (by omega)) rfl (Nat.lt_succ_self _)
    have hQz : ∀ q ∈ Q, q < z := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range'_1] at hj
      exact hrow _ (hmem_E1 j (by omega) (by omega)) _ hd_E rfl (by omega)
    have hzRB : ∀ w ∈ RB, z < w := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_range'_1] at hj
      exact hrow _ hd_E _ (hmem_E1 j (by omega) (by omega)) rfl (by omega)
    have hzU : ∀ u ∈ U, z < u := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      rw [List.mem_range'_1] at hj
      have hr_c : (r0, s + 1) ∈ c := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hz_r : z < S (r0, s + 1) := hcmp hr_c
      rcases eq_or_lt_of_le (show s + 1 ≤ j by omega) with rfl | hlt'
      · exact hz_r
      · exact lt_trans hz_r (hrow _ (hmem_E0 (s + 1) (by omega) (by omega) (by omega))
          _ (hmem_E0 j (by omega) (by omega) (by omega)) rfl hlt')
    simpa [List.append_assoc] using
      knuth_two_row_slide (P := P) (Q := Q) (RB := RB) (LA := LA) (U := U) (V := V) (z := z)
        (by simp [Q, LA]) (by simp [RB, U]) hQ_pw hRB_pw hU_pw hltL hltR hQz hzRB hzU
  -- Dispatch all 4 branches of `stepIn`!
  dsimp only [stepIn]
  by_cases hd : (h.1 + 1, h.2) ∈ c <;> by_cases hr : (h.1, h.2 + 1) ∈ c
  · rw [if_pos ⟨hd, hr⟩]
    by_cases hlt' : S (h.1 + 1, h.2) < S (h.1, h.2 + 1)
    · rw [if_pos hlt']; exact h_south hd (fun _ => hlt')
    · rw [if_neg hlt']; rw [h_east hr]
  · rw [if_neg (by tauto), if_pos hd]; exact h_south hd (fun h' => (hr h').elim)
  · rw [if_neg (by tauto), if_neg hd, if_pos hr]; rw [h_east hr]
  · rw [if_neg (by tauto), if_neg hd, if_neg hr]

private lemma slideInAux_knuthEq {a c : YoungDiagram} {fuel : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) {H : ℕ} (hH : c.card ≤ H) :
    KnuthEq (readRowOf H c a (some h) S)
            (readRowOf H c a (some (slideInAux c fuel h S).1) (slideInAux c fuel h S).2) := by
  induction fuel generalizing h S with
  | zero => exact Relation.ReflTransGen.refl
  | succ fuel ih =>
    simp only [slideInAux]
    by_cases hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c
    · rw [if_pos hnotC]
      exact (stepIn_knuthEq hS hH).trans (ih (stepIn_isHoledSYT hS))
    · rw [if_neg hnotC]

private lemma slideIn_rsWord {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {p : ℕ × ℕ} (hp : IsCorner a p) :
    let a' := eraseCorner a p hp
    let res := slideInAux c (2 * c.card) p S
    ∀ (hq : IsCorner c res.1),
      rsWord (readRow a' (eraseCorner c res.1 hq) res.2) = rsWord (readRow a c S) := by
  intro a' res hq
  have hH0 : IsHoledSYT a' c p S := openHole_isHoledSYT hS hp
  have hkn : KnuthEq (readRowOf c.card c a' (some p) S)
      (readRowOf c.card c a' (some res.1) res.2) :=
    slideInAux_knuthEq hH0 le_rfl
  have hS_res := (slideInAux_isHoledSYT (fuel := 2 * c.card) hH0).1
  have hopen := readRowOf_openHole hS.1 hp (H := c.card) S
  have hclose := readRowOf_closeHole hS_res hq (H := c.card)
  have hc'_le : (eraseCorner c res.1 hq).colLen 0 ≤ (eraseCorner c res.1 hq).card := by
    by_cases h0 : (eraseCorner c res.1 hq).colLen 0 = 0
    · omega
    · have hm : ((eraseCorner c res.1 hq).colLen 0 - 1, 0) ∈ eraseCorner c res.1 hq :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have := row_lt_card hm; omega
  have hcol_le_c : (eraseCorner c res.1 hq).colLen 0 ≤ c.card :=
    le_trans hc'_le (by have := card_eraseCorner hq; omega)
  have hrw1 : readRow a' (eraseCorner c res.1 hq) res.2 =
      readRowOf c.card (eraseCorner c res.1 hq) a' none res.2 :=
    readRowOf_eq_of_ge hc'_le hcol_le_c
  rw [hrw1, hclose]
  have hnd : (readRow a c S).Nodup := readRowOf_nodup hS.1 hS.2.2.2.1
  rw [readRow, ← hopen] at hnd ⊢
  exact (rsWord_knuthEq hnd hkn).symm

/- ### Section 3: Canonical row-major SYT, `jdtPhi` involution, confluence, fiber independence & transpose -/

private noncomputable def rowOffset (μ : YoungDiagram) : ℕ → ℕ
  | 0 => 0
  | r + 1 => rowOffset μ r + μ.rowLen r

private lemma rowOffset_succ (μ : YoungDiagram) (r : ℕ) :
    rowOffset μ (r + 1) = rowOffset μ r + μ.rowLen r := rfl

private lemma rowOffset_mono (μ : YoungDiagram) {r1 r2 : ℕ} (h : r1 ≤ r2) :
    rowOffset μ r1 ≤ rowOffset μ r2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [rowOffset_succ]; omega

private lemma card_filter_row_lt (μ : YoungDiagram) (r : ℕ) :
    (μ.cells.filter fun p => p.1 < r).card = rowOffset μ r := by
  induction r with
  | zero =>
    simp [rowOffset]
  | succ r ih =>
    rw [rowOffset_succ, ← ih]
    have hEq : (μ.cells.filter fun p => p.1 < r + 1) =
        (μ.cells.filter fun p => p.1 < r) ∪ (Finset.range (μ.rowLen r)).image (r, ·) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      constructor
      · rintro ⟨hj, hi⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (⟨hj, hlt⟩ | ⟨k, hk, hEq⟩)
        · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨hk, Nat.lt_succ_self _⟩
    have hdisj : Disjoint (μ.cells.filter fun p => p.1 < r)
        ((Finset.range (μ.rowLen r)).image (r, ·)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp1
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp2
      exact lt_irrefl r hlt
    rw [hEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]

private lemma rowOffset_add_lt_card {μ : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ μ) :
    rowOffset μ p.1 + p.2 < μ.card := by
  have hsub : (μ.cells.filter fun q => q.1 < p.1) ∪ (Finset.range (p.2 + 1)).image (p.1, ·) ⊆ μ.cells := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.mem_range] at hj
      exact (YoungDiagram.mem_cells _).mpr (μ.up_left_mem le_rfl (by omega) hp)
  have hdisj : Disjoint (μ.cells.filter fun q => q.1 < p.1)
      ((Finset.range (p.2 + 1)).image (p.1, ·)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hq1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq2
    exact lt_irrefl p.1 hlt
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, card_filter_row_lt,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range] at hle
  change rowOffset μ p.1 + (p.2 + 1) ≤ μ.card at hle
  omega

/-- Canonical row-major standard Young tableau of straight shape `μ`. -/
private noncomputable def uRowSYT (μ : YoungDiagram) (p : ℕ × ℕ) : ℕ :=
  if p ∈ μ then rowOffset μ p.1 + p.2 else 0

private lemma bot_cells_empty : (⊥ : YoungDiagram).cells = ∅ := by
  ext x; simp

private lemma bot_card_zero : (⊥ : YoungDiagram).card = 0 := by
  change (⊥ : YoungDiagram).cells.card = 0
  rw [bot_cells_empty, Finset.card_empty]

private lemma bot_transpose_eq : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext x; simp [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, YoungDiagram.notMem_bot]

private lemma card_sdiff_eq_sub {a c : YoungDiagram} (hac : a ≤ c) :
    (c.cells \ a.cells).card = c.card - a.card := by
  have hsub : a.cells ⊆ c.cells := fun _ hx =>
    (YoungDiagram.mem_cells _).mpr (hac ((YoungDiagram.mem_cells _).mp hx))
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

private lemma uRowSYT_isSkewSYT (μ : YoungDiagram) : IsSkewSYT ⊥ μ (uRowSYT μ) := by
  have hsdiff : μ.cells \ (⊥ : YoungDiagram).cells = μ.cells := by
    rw [bot_cells_empty, Finset.sdiff_empty]
  have hlt_row : ∀ p q : ℕ × ℕ, p ∈ μ → q ∈ μ → p.1 < q.1 → uRowSYT μ p < uRowSYT μ q := by
    intro p q hp hq h1
    simp only [uRowSYT, if_pos hp, if_pos hq]
    have hp2 : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
    have hmo : rowOffset μ (p.1 + 1) ≤ rowOffset μ q.1 := rowOffset_mono μ h1
    rw [rowOffset_succ] at hmo
    omega
  refine ⟨bot_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [hsdiff, YoungDiagram.mem_cells] at hp; simp [uRowSYT, hp]
  · intro p hp; rw [hsdiff] at hp ⊢
    have hpm : p ∈ μ := (YoungDiagram.mem_cells _).mp hp
    simp only [uRowSYT, if_pos hpm]
    exact rowOffset_add_lt_card hpm
  · intro p hp q hq hEq
    rw [hsdiff, YoungDiagram.mem_cells] at hp hq
    rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact absurd hEq (ne_of_lt (hlt_row p q hp hq h1))
    · simp only [uRowSYT, if_pos hp, if_pos hq, h1] at hEq
      exact Prod.ext h1 (by omega)
    · exact absurd hEq (ne_of_gt (hlt_row q p hq hp h1))
  · intro p hp q hq h1 h2
    rw [hsdiff, YoungDiagram.mem_cells] at hp hq
    simp only [uRowSYT, if_pos hp, if_pos hq, h1]
    omega
  · intro p hp q hq _ h1
    rw [hsdiff, YoungDiagram.mem_cells] at hp hq
    exact hlt_row p q hp hq h1

/-- Unique cell with value `v` in a skew SYT `S` on `c \ a`. -/
private noncomputable def findVal (a c : YoungDiagram) (S : ℕ × ℕ → ℕ) (v : ℕ) : ℕ × ℕ :=
  if h : ∃ p ∈ c.cells \ a.cells, S p = v then Classical.choose h else (0, 0)

private lemma findVal_spec {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {v : ℕ} (hv : v < (c.cells \ a.cells).card) :
    findVal a c S v ∈ c.cells \ a.cells ∧ S (findVal a c S v) = v := by
  have hex : ∃ p ∈ c.cells \ a.cells, S p = v := isSkewSYT_surj hS hv
  simp only [findVal, dif_pos hex]
  exact Classical.choose_spec hex

private lemma findVal_eq_of_mem {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {p : ℕ × ℕ} (hp : p ∈ c.cells \ a.cells) {v : ℕ} (hv : S p = v) :
    findVal a c S v = p := by
  have hspec := findVal_spec hS (hv ▸ hS.2.2.1 p hp)
  exact hS.2.2.2.1 _ hspec.1 p hp (hspec.2.trans hv.symm)

private lemma findVal_max_isCorner {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) (hpos : 0 < (c.cells \ a.cells).card) :
    IsCorner c (findVal a c S ((c.cells \ a.cells).card - 1)) := by
  set p := findVal a c S ((c.cells \ a.cells).card - 1)
  have hspec := findVal_spec hS (by omega : (c.cells \ a.cells).card - 1 < (c.cells \ a.cells).card)
  have hSp : S p = (c.cells \ a.cells).card - 1 := hspec.2
  have hpc : p ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hspec.1).1
  have hpa : p ∉ a := fun h => (Finset.mem_sdiff.mp hspec.1).2 ((YoungDiagram.mem_cells _).mpr h)
  refine ⟨hpc, ?_, ?_⟩
  · intro hdc
    have hdE : (p.1 + 1, p.2) ∈ c.cells \ a.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc,
        fun h => hpa (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp h))⟩
    have h1 := hS.2.2.2.2.2 p hspec.1 (p.1 + 1, p.2) hdE rfl (Nat.lt_succ_self _)
    have h2 := hS.2.2.1 (p.1 + 1, p.2) hdE
    omega
  · intro hrc
    have hrE : (p.1, p.2 + 1) ∈ c.cells \ a.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc,
        fun h => hpa (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp h))⟩
    have h1 := hS.2.2.2.2.1 p hspec.1 (p.1, p.2 + 1) hrE rfl (Nat.lt_succ_self _)
    have h2 := hS.2.2.1 (p.1, p.2 + 1) hrE
    omega

private lemma findVal_transpose {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {v : ℕ} (hv : v < (c.cells \ a.cells).card) :
    findVal a.transpose c.transpose (transS S) v = ((findVal a c S v).2, (findVal a c S v).1) := by
  have hspec := findVal_spec hS hv
  have hmem : ((findVal a c S v).2, (findVal a c S v).1) ∈ c.transpose.cells \ a.transpose.cells := by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap]
    exact Finset.mem_sdiff.mp hspec.1
  exact findVal_eq_of_mem (isSkewSYT_transpose hS) hmem hspec.2

private lemma eraseMax_isSkewSYT {a c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) {x : ℕ × ℕ} (hx : IsCorner c x)
    (hx_mem : x ∈ c.cells \ a.cells) (hx_val : S x = (c.cells \ a.cells).card - 1) :
    IsSkewSYT a (eraseCorner c x hx) (Function.update S x 0) := by
  have hxa : x ∉ a := fun h => (Finset.mem_sdiff.mp hx_mem).2 ((YoungDiagram.mem_cells _).mpr h)
  have hle : a ≤ eraseCorner c x hx := fun p hp =>
    (mem_eraseCorner hx).mpr ⟨fun e => hxa (e ▸ hp), hS.1 hp⟩
  have hdom : (eraseCorner c x hx).cells \ a.cells = (c.cells \ a.cells).erase x := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
    tauto
  have hcard : ((eraseCorner c x hx).cells \ a.cells).card + 1 = (c.cells \ a.cells).card := by
    rw [hdom]; exact Finset.card_erase_add_one hx_mem
  refine ⟨hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hdom] at hp
    by_cases hpx : p = x
    · subst hpx; simp
    · rw [Function.update_of_ne hpx]
      exact hS.2.1 p (fun hm => hp (Finset.mem_erase.mpr ⟨hpx, hm⟩))
  · intro p hp
    rw [hdom, Finset.mem_erase] at hp
    rw [Function.update_of_ne hp.1]
    have hlt := hS.2.2.1 p hp.2
    have hne : S p ≠ S x := fun h => hp.1 (hS.2.2.2.1 p hp.2 x hx_mem h)
    omega
  · intro p hp q hq hEq
    rw [hdom, Finset.mem_erase] at hp hq
    rw [Function.update_of_ne hp.1, Function.update_of_ne hq.1] at hEq
    exact hS.2.2.2.1 p hp.2 q hq.2 hEq
  · intro p hp q hq h1 h2
    rw [hdom, Finset.mem_erase] at hp hq
    rw [Function.update_of_ne hp.1, Function.update_of_ne hq.1]
    exact hS.2.2.2.2.1 p hp.2 q hq.2 h1 h2
  · intro p hp q hq h1 h2
    rw [hdom, Finset.mem_erase] at hp hq
    rw [Function.update_of_ne hp.1, Function.update_of_ne hq.1]
    exact hS.2.2.2.2.2 p hp.2 q hq.2 h1 h2

/-- Partial recording tableau invariant for `jdtPhiAux`: `Q` holds `{k, ..., n - 1}` on `d \ c`. -/
private def IsPartialQ (d c : YoungDiagram) (k n : ℕ) (Q : ℕ × ℕ → ℕ) : Prop :=
  c ≤ d ∧
  k ≤ n ∧
  (d.cells \ c.cells).card = n - k ∧
  (∀ p, p ∉ d.cells \ c.cells → Q p = 0) ∧
  (∀ p ∈ d.cells \ c.cells, k ≤ Q p ∧ Q p < n) ∧
  (∀ p ∈ d.cells \ c.cells, ∀ q ∈ d.cells \ c.cells, Q p = Q q → p = q) ∧
  (∀ p ∈ d.cells \ c.cells, ∀ q ∈ d.cells \ c.cells, p.1 = q.1 → p.2 < q.2 → Q p < Q q) ∧
  (∀ p ∈ d.cells \ c.cells, ∀ q ∈ d.cells \ c.cells, p.2 = q.2 → p.1 < q.1 → Q p < Q q)

private lemma isPartialQ_init (d : YoungDiagram) (n : ℕ) :
    IsPartialQ d d n n (fun _ => 0) := by
  refine ⟨le_rfl, le_rfl, by simp, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma isPartialQ_step {d c : YoungDiagram} {k n : ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsPartialQ d c (k + 1) n Q) {q : ℕ × ℕ} (hq : IsCorner c q) :
    IsPartialQ d (eraseCorner c q hq) k n (Function.update Q q k) := by
  obtain ⟨hcd, hkn, hcard, hzero, hbd, hinj, hrow, hcol⟩ := hQ
  have hle : eraseCorner c q hq ≤ d := (eraseCorner_le hq).trans hcd
  have hqd : q ∈ d := hcd hq.1
  have hqnot : q ∉ d.cells \ c.cells := fun h =>
    (Finset.mem_sdiff.mp h).2 ((YoungDiagram.mem_cells _).mpr hq.1)
  have hdom : d.cells \ (eraseCorner c q hq).cells = insert q (d.cells \ c.cells) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
    by_cases hpq : p = q
    · subst hpq; simp [hqd, hq.1]
    · simp [hpq]
  have hcard' : (d.cells \ (eraseCorner c q hq).cells).card = n - k := by
    rw [hdom, Finset.card_insert_of_notMem hqnot, hcard]; omega
  refine ⟨hle, by omega, hcard', ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hdom, Finset.mem_insert, not_or] at hp
    rw [Function.update_of_ne hp.1]
    exact hzero p hp.2
  · intro p hp
    rw [hdom, Finset.mem_insert] at hp
    rcases hp with rfl | hp'
    · simp; omega
    · have hne : p ≠ q := fun e => hqnot (e ▸ hp')
      rw [Function.update_of_ne hne]
      have := hbd p hp'; omega
  · intro p hp x hx hEq
    rw [hdom, Finset.mem_insert] at hp hx
    rcases hp with hpq | hp' <;> rcases hx with hxq | hx'
    · exact hpq.trans hxq.symm
    · have hne : x ≠ q := fun e => hqnot (e ▸ hx')
      rw [hpq, Function.update_self, Function.update_of_ne hne] at hEq
      have := hbd x hx'; omega
    · have hne : p ≠ q := fun e => hqnot (e ▸ hp')
      rw [hxq, Function.update_self, Function.update_of_ne hne] at hEq
      have := hbd p hp'; omega
    · have hnep : p ≠ q := fun e => hqnot (e ▸ hp')
      have hnex : x ≠ q := fun e => hqnot (e ▸ hx')
      rw [Function.update_of_ne hnep, Function.update_of_ne hnex] at hEq
      exact hinj p hp' x hx' hEq
  · intro p hp x hx h1 h2
    rw [hdom, Finset.mem_insert] at hp hx
    rcases hp with hpq | hp' <;> rcases hx with hxq | hx'
    · rw [hpq, hxq] at h2; omega
    · have hne : x ≠ q := fun e => hqnot (e ▸ hx')
      rw [hpq, Function.update_self, Function.update_of_ne hne]
      have := hbd x hx'; omega
    · exfalso
      rw [hxq] at h1 h2
      have hpc : p ∉ c := fun h => (Finset.mem_sdiff.mp hp').2 ((YoungDiagram.mem_cells _).mpr h)
      exact hpc (c.up_left_mem (le_of_eq h1) (le_of_lt h2) hq.1)
    · have hnep : p ≠ q := fun e => hqnot (e ▸ hp')
      have hnex : x ≠ q := fun e => hqnot (e ▸ hx')
      rw [Function.update_of_ne hnep, Function.update_of_ne hnex]
      exact hrow p hp' x hx' h1 h2
  · intro p hp x hx h1 h2
    rw [hdom, Finset.mem_insert] at hp hx
    rcases hp with hpq | hp' <;> rcases hx with hxq | hx'
    · rw [hpq, hxq] at h2; omega
    · have hne : x ≠ q := fun e => hqnot (e ▸ hx')
      rw [hpq, Function.update_self, Function.update_of_ne hne]
      have := hbd x hx'; omega
    · exfalso
      rw [hxq] at h1 h2
      have hpc : p ∉ c := fun h => (Finset.mem_sdiff.mp hp').2 ((YoungDiagram.mem_cells _).mpr h)
      exact hpc (c.up_left_mem (le_of_lt h2) (le_of_eq h1) hq.1)
    · have hnep : p ≠ q := fun e => hqnot (e ▸ hp')
      have hnex : x ≠ q := fun e => hqnot (e ▸ hx')
      rw [Function.update_of_ne hnep, Function.update_of_ne hnex]
      exact hcol p hp' x hx' h1 h2

private lemma isPartialQ_to_isSkewSYT {d b : YoungDiagram} {n : ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsPartialQ d b 0 n Q) : IsSkewSYT b d Q := by
  obtain ⟨hbd, _, hcard, hzero, hlim, hinj, hrow, hcol⟩ := hQ
  rw [Nat.sub_zero] at hcard
  refine ⟨hbd, hzero, fun p hp => ?_, hinj, hrow, hcol⟩
  rw [hcard]; exact (hlim p hp).2

/-- Full jeu de taquin rectification + recording map `jdtPhiAux`:
    peels `A` from `k - 1` down to `0`, sliding each hole outward and recording in `Q`. -/
private noncomputable def jdtPhiAux :
    ℕ → YoungDiagram → YoungDiagram → (ℕ × ℕ → ℕ) → (ℕ × ℕ → ℕ) → (ℕ × ℕ → ℕ) →
    YoungDiagram × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)
  | 0, _, c, _, S, Q => (c, S, Q)
  | k + 1, a, c, A, S, Q =>
    let p := findVal ⊥ a A k
    if hp : IsCorner a p then
      let a' := eraseCorner a p hp
      let A' := Function.update A p 0
      let res := slideInAux c (2 * c.card) p S
      if hq : IsCorner c res.1 then
        let c' := eraseCorner c res.1 hq
        let Q' := Function.update Q res.1 k
        jdtPhiAux k a' c' A' res.2 Q'
      else (c, S, Q)
    else (c, S, Q)

private noncomputable def jdtPhi (a c : YoungDiagram) (A S : ℕ × ℕ → ℕ) :
    YoungDiagram × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) :=
  jdtPhiAux a.card a c A S (fun _ => 0)

/-- `jdtPhiAux` never reads `Q`, and only writes to cells inside `c`. -/
private lemma jdtPhiAux_Q_disj {k : ℕ} {a c : YoungDiagram} {A S Q1 Q2 : ℕ × ℕ → ℕ}
    (h : ∀ y ∈ c, Q1 y = Q2 y) :
    let r1 := jdtPhiAux k a c A S Q1
    let r2 := jdtPhiAux k a c A S Q2
    r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧
    (∀ y ∈ c, r1.2.2 y = r2.2.2 y) ∧ (∀ y ∉ c, r1.2.2 y = Q1 y ∧ r2.2.2 y = Q2 y) := by
  induction k generalizing a c A S Q1 Q2 with
  | zero =>
    exact ⟨rfl, rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    simp only [jdtPhiAux]
    set p := findVal ⊥ a A k
    by_cases hp : IsCorner a p
    · rw [dif_pos hp, dif_pos hp]
      set res := slideInAux c (2 * c.card) p S
      by_cases hq : IsCorner c res.1
      · rw [dif_pos hq, dif_pos hq]
        have h' : ∀ y ∈ eraseCorner c res.1 hq,
            Function.update Q1 res.1 k y = Function.update Q2 res.1 k y := by
          intro y hy
          have hyc : y ∈ c := eraseCorner_le hq hy
          have hne : y ≠ res.1 := ((mem_eraseCorner hq).mp hy).1
          rw [Function.update_of_ne hne, Function.update_of_ne hne, h y hyc]
        obtain ⟨h1, h2, h3, h4⟩ := ih h'
        refine ⟨h1, h2, ?_, ?_⟩
        · intro y hyc
          by_cases hyq : y = res.1
          · subst hyq
            have hnot : res.1 ∉ eraseCorner c res.1 hq := fun hm => ((mem_eraseCorner hq).mp hm).1 rfl
            obtain ⟨e1, e2⟩ := h4 res.1 hnot
            rw [e1, e2, Function.update_self, Function.update_self]
          · exact h3 y ((mem_eraseCorner hq).mpr ⟨hyq, hyc⟩)
        · intro y hyc
          have hnot : y ∉ eraseCorner c res.1 hq := fun hm => hyc (eraseCorner_le hq hm)
          have hne : y ≠ res.1 := fun e => hyc (e ▸ hq.1)
          obtain ⟨e1, e2⟩ := h4 y hnot
          rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
          exact ⟨rfl, rfl⟩
      · rw [dif_neg hq, dif_neg hq]
        exact ⟨rfl, rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩
    · rw [dif_neg hp, dif_neg hp]
      exact ⟨rfl, rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma jdtPhiAux_Q_update_outside {k : ℕ} {a c : YoungDiagram} {A S Q : ℕ × ℕ → ℕ}
    {x : ℕ × ℕ} (hx : x ∉ c) (v : ℕ) :
    let r := jdtPhiAux k a c A S Q
    jdtPhiAux k a c A S (Function.update Q x v) = (r.1, r.2.1, Function.update r.2.2 x v) := by
  have h := jdtPhiAux_Q_disj (k := k) (a := a) (c := c) (A := A) (S := S)
    (Q1 := Function.update Q x v) (Q2 := Q)
    (fun y hy => Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) v Q)
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Prod.ext h1 (Prod.ext h2 ?_)
  dsimp only
  ext y
  by_cases hyx : y = x
  · subst hyx; rw [(h4 y hx).1, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hyx]
    by_cases hyc : y ∈ c
    · exact h3 y hyc
    · rw [(h4 y hyc).1, (h4 y hyc).2, Function.update_of_ne hyx]

/-- Validity + RSK confluence for `jdtPhiAux` in one induction on `k`. -/
private lemma jdtPhiAux_valid {k : ℕ} {d a c : YoungDiagram} {n : ℕ} {A S Q : ℕ × ℕ → ℕ}
    (hak : a.card = k) (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S)
    (hQ : IsPartialQ d c k n Q) :
    let res := jdtPhiAux k a c A S Q
    IsSkewSYT ⊥ res.1 res.2.1 ∧
    IsPartialQ d res.1 0 n res.2.2 ∧
    res.1.card + k = c.card ∧
    toTab res.1 res.2.1 = rsWord (readRow a c S) := by
  induction k generalizing a c A S Q with
  | zero =>
    have habot : a = ⊥ := by
      ext p; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hp
      have hpos : 0 < a.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    subst habot
    dsimp only [jdtPhiAux]
    refine ⟨hS, hQ, Nat.add_zero c.card, ?_⟩
    rw [readRow_straight_eq_toTab, rsWord_readRow_straight (toTab_isTab hS)]
  | succ k ih =>
    dsimp only [jdtPhiAux]
    have ha_sdiff : (a.cells \ (⊥ : YoungDiagram).cells).card = k + 1 := by
      rw [card_sdiff_eq_sub bot_le, bot_card_zero, Nat.sub_zero, hak]
    have hspec := findVal_spec hA (by omega : k < (a.cells \ (⊥ : YoungDiagram).cells).card)
    have hp : IsCorner a (findVal ⊥ a A k) := by
      have h := findVal_max_isCorner hA (by omega)
      rw [ha_sdiff, Nat.add_sub_cancel] at h; exact h
    rw [dif_pos hp]
    set p := findVal ⊥ a A k
    set a' := eraseCorner a p hp
    set A' := Function.update A p 0
    have hH0 : IsHoledSYT a' c p S := openHole_isHoledSYT hS hp
    have hslide := slideInAux_isHoledSYT (fuel := 2 * c.card) hH0
    have hq : IsCorner c (slideInAux c (2 * c.card) p S).1 := hslide.2 (by omega)
    rw [dif_pos hq]
    set res := slideInAux c (2 * c.card) p S
    set c' := eraseCorner c res.1 hq
    set Q' := Function.update Q res.1 k
    have ha'k : a'.card = k := by have := card_eraseCorner hp; dsimp [a']; omega
    have hA' : IsSkewSYT ⊥ a' A' := eraseMax_isSkewSYT hA hp hspec.1 (by rw [ha_sdiff]; exact hspec.2)
    have hS' : IsSkewSYT a' c' res.2 := closeHole_isSkewSYT hslide.1 hq
    have hQ' : IsPartialQ d c' k n Q' := isPartialQ_step hQ hq
    obtain ⟨h1, h2, h3, h4⟩ := ih ha'k hA' hS' hQ'
    have hc' : c'.card + 1 = c.card := card_eraseCorner hq
    have hrs : rsWord (readRow a' c' res.2) = rsWord (readRow a c S) :=
      slideIn_rsWord hS hp hq
    have hcard_eq : (jdtPhiAux k a' c' A' res.2 Q').1.card + (k + 1) = c.card := by omega
    exact ⟨h1, h2, hcard_eq, h4.trans hrs⟩

private lemma jdtPhi_valid {a c : YoungDiagram} {A S : ℕ × ℕ → ℕ}
    (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S) :
    let res := jdtPhi a c A S
    IsSkewSYT ⊥ res.1 res.2.1 ∧
    IsSkewSYT res.1 c res.2.2 ∧
    res.1.card + a.card = c.card ∧
    toTab res.1 res.2.1 = rsWord (readRow a c S) := by
  obtain ⟨h1, h2, h3, h4⟩ := jdtPhiAux_valid rfl hA hS (isPartialQ_init c a.card)
  exact ⟨h1, isPartialQ_to_isSkewSYT h2, h3, h4⟩

/-- `jdtPhiAux` commutes with simultaneous transposition of shapes and tableaux. -/
private lemma jdtPhiAux_transpose {k : ℕ} {a c : YoungDiagram} {A S Q : ℕ × ℕ → ℕ}
    (hak : a.card = k) (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S) :
    let res := jdtPhiAux k a c A S Q
    jdtPhiAux k a.transpose c.transpose (transS A) (transS S) (transS Q) =
      (res.1.transpose, transS res.2.1, transS res.2.2) := by
  induction k generalizing a c A S Q with
  | zero => rfl
  | succ k ih =>
    have hupd_tr : ∀ (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) (v : ℕ),
        Function.update (transS f) (p.2, p.1) v = transS (Function.update f p v) := by
      intro f p v; ext ⟨i, j⟩
      simp only [transS, Function.update_apply]
      by_cases h : (i, j) = (p.2, p.1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
      · have h' : (j, i) ≠ p := fun e => h (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
        simp [h, h']
    have ha_sdiff : (a.cells \ (⊥ : YoungDiagram).cells).card = k + 1 := by
      rw [card_sdiff_eq_sub bot_le, bot_card_zero, Nat.sub_zero, hak]
    have hspec := findVal_spec hA (by omega : k < (a.cells \ (⊥ : YoungDiagram).cells).card)
    set p := findVal ⊥ a A k
    have hp : IsCorner a p := by
      have h := findVal_max_isCorner hA (by omega)
      rw [ha_sdiff, Nat.add_sub_cancel] at h; exact h
    have hfp : findVal ⊥ a.transpose (transS A) k = (p.2, p.1) := by
      have h := findVal_transpose hA (by omega : k < (a.cells \ (⊥ : YoungDiagram).cells).card)
      simpa [bot_transpose_eq] using h
    have hpt : IsCorner a.transpose (p.2, p.1) := isCorner_transpose hp
    have hH0 : IsHoledSYT (eraseCorner a p hp) c p S := openHole_isHoledSYT hS hp
    have hslide := slideInAux_isHoledSYT (fuel := 2 * c.card) hH0
    have hq : IsCorner c (slideInAux c (2 * c.card) p S).1 := hslide.2 (by omega)
    have hstr := slideInAux_transpose (fuel := 2 * c.card) hH0
    have hqt : IsCorner c.transpose ((slideInAux c (2 * c.card) p S).1.2, (slideInAux c (2 * c.card) p S).1.1) :=
      isCorner_transpose hq
    dsimp only [jdtPhiAux]
    rw [hfp, dif_pos hpt, dif_pos hp, card_transpose, hstr, dif_pos hqt, dif_pos hq]
    dsimp only
    rw [← eraseCorner_transpose hp, ← eraseCorner_transpose hq, hupd_tr A p 0, hupd_tr Q _ k]
    have ha'k : (eraseCorner a p hp).card = k := by have := card_eraseCorner hp; omega
    have hA' := eraseMax_isSkewSYT hA hp hspec.1 (by rw [ha_sdiff]; exact hspec.2)
    have hS' := closeHole_isSkewSYT hslide.1 hq
    exact ih ha'k hA' hS'

private lemma jdtPhi_transpose {a c : YoungDiagram} {A S : ℕ × ℕ → ℕ}
    (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S) :
    let res := jdtPhi a c A S
    jdtPhi a.transpose c.transpose (transS A) (transS S) =
      (res.1.transpose, transS res.2.1, transS res.2.2) := by
  dsimp only [jdtPhi]
  rw [card_transpose]
  exact jdtPhiAux_transpose (Q := fun _ => 0) rfl hA hS

/-- Base case when `a = c` and `S = 0`: `jdtPhi a a A 0 = (⊥, 0, A)`. -/
private lemma jdtPhiAux_eq_self {k : ℕ} {a : YoungDiagram} {A : ℕ × ℕ → ℕ}
    (hak : a.card = k) (hA : IsSkewSYT ⊥ a A) :
    jdtPhiAux k a a A (fun _ => 0) (fun _ => 0) = (⊥, fun _ => 0, A) := by
  induction k generalizing a A with
  | zero =>
    have habot : a = ⊥ := by
      ext p; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hp
      have hpos : 0 < a.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    subst habot
    have hA0 : A = fun _ => 0 := by
      ext p; exact hA.2.1 p (by simp)
    subst hA0; rfl
  | succ k ih =>
    have ha_sdiff : (a.cells \ (⊥ : YoungDiagram).cells).card = k + 1 := by
      rw [card_sdiff_eq_sub bot_le, bot_card_zero, Nat.sub_zero, hak]
    have hspec := findVal_spec hA (by omega : k < (a.cells \ (⊥ : YoungDiagram).cells).card)
    set p := findVal ⊥ a A k
    have hp : IsCorner a p := by
      have h := findVal_max_isCorner hA (by omega)
      rw [ha_sdiff, Nat.add_sub_cancel] at h; exact h
    have hstop : slideInAux a (2 * a.card) p (fun _ => 0) = (p, fun _ => 0) :=
      slideInAux_fuel_indep (f1 := 0) hp (Nat.zero_le _)
    dsimp only [jdtPhiAux]
    rw [dif_pos hp, hstop, dif_pos hp]
    have ha'k : (eraseCorner a p hp).card = k := by have := card_eraseCorner hp; omega
    have hA' : IsSkewSYT ⊥ (eraseCorner a p hp) (Function.update A p 0) :=
      eraseMax_isSkewSYT hA hp hspec.1 (by rw [ha_sdiff]; exact hspec.2)
    have hpnot : p ∉ eraseCorner a p hp := fun h => ((mem_eraseCorner hp).mp h).1 rfl
    rw [jdtPhiAux_Q_update_outside hpnot k, ih ha'k hA']
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    ext x
    by_cases hxp : x = p
    · subst hxp; rw [Function.update_self, hspec.2]
    · rw [Function.update_of_ne hxp, Function.update_of_ne hxp]

/-- `slideOutAux` starting inside a Young diagram `c` never leaves `c` and never reads outside `c`. -/
private lemma slideOutAux_eq_on_lower {a c : YoungDiagram} {fuel : ℕ} {z : ℕ × ℕ} {Q1 Q2 : ℕ × ℕ → ℕ}
    (hzc : z ∈ c) (h : ∀ y ∈ c, Q1 y = Q2 y) :
    let r1 := slideOutAux a fuel z Q1
    let r2 := slideOutAux a fuel z Q2
    r1.1 = r2.1 ∧ (∀ y ∈ c, r1.2 y = r2.2 y) ∧ (∀ y ∉ c, r1.2 y = Q1 y ∧ r2.2 y = Q2 y) := by
  induction fuel generalizing z Q1 Q2 with
  | zero => exact ⟨rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ fuel ih =>
    simp only [slideOutAux]
    by_cases hnotA : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)
    · rw [if_pos hnotA, if_pos hnotA]
      have huc : (z.1 - 1, z.2) ∈ c := c.up_left_mem (Nat.sub_le _ _) le_rfl hzc
      have hlc : (z.1, z.2 - 1) ∈ c := c.up_left_mem le_rfl (Nat.sub_le _ _) hzc
      have hstep_same :
          (stepOut a z Q1).1 = (stepOut a z Q2).1 ∧
          (stepOut a z Q1).1 ∈ c ∧
          (∀ y ∈ c, (stepOut a z Q1).2 y = (stepOut a z Q2).2 y) ∧
          (∀ y ∉ c, (stepOut a z Q1).2 y = Q1 y ∧ (stepOut a z Q2).2 y = Q2 y) := by
        have hupd : ∀ (nxt : ℕ × ℕ), nxt ∈ c →
            (∀ y ∈ c, Function.update (Function.update Q1 z (Q1 nxt)) nxt 0 y =
                      Function.update (Function.update Q2 z (Q2 nxt)) nxt 0 y) ∧
            (∀ y ∉ c, Function.update (Function.update Q1 z (Q1 nxt)) nxt 0 y = Q1 y ∧
                      Function.update (Function.update Q2 z (Q2 nxt)) nxt 0 y = Q2 y) := by
          intro nxt hnxt
          refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · simp only [Function.update_apply]
            split_ifs <;> [rfl; exact h nxt hnxt; exact h y hy]
          · have hyn : y ≠ nxt := fun e => hy (e ▸ hnxt)
            have hyz : y ≠ z := fun e => hy (e ▸ hzc)
            simp [Function.update_of_ne hyn, Function.update_of_ne hyz]
        by_cases hu : 0 < z.1 ∧ (z.1 - 1, z.2) ∉ a <;> by_cases hl : 0 < z.2 ∧ (z.1, z.2 - 1) ∉ a
        · have h1 : stepOut a z Q1 = (if Q1 (z.1, z.2 - 1) < Q1 (z.1 - 1, z.2) then
              ((z.1 - 1, z.2), Function.update (Function.update Q1 z (Q1 (z.1 - 1, z.2))) (z.1 - 1, z.2) 0)
            else ((z.1, z.2 - 1), Function.update (Function.update Q1 z (Q1 (z.1, z.2 - 1))) (z.1, z.2 - 1) 0)) := by
            dsimp only [stepOut]; rw [if_pos ⟨hu, hl⟩]; split_ifs <;> rfl
          have h2 : stepOut a z Q2 = (if Q1 (z.1, z.2 - 1) < Q1 (z.1 - 1, z.2) then
              ((z.1 - 1, z.2), Function.update (Function.update Q2 z (Q2 (z.1 - 1, z.2))) (z.1 - 1, z.2) 0)
            else ((z.1, z.2 - 1), Function.update (Function.update Q2 z (Q2 (z.1, z.2 - 1))) (z.1, z.2 - 1) 0)) := by
            dsimp only [stepOut]; rw [if_pos ⟨hu, hl⟩, h _ hlc, h _ huc]; split_ifs <;> rfl
          rw [h1, h2]
          split_ifs
          · exact ⟨rfl, huc, hupd _ huc⟩
          · exact ⟨rfl, hlc, hupd _ hlc⟩
        · have h1 : stepOut a z Q1 = ((z.1 - 1, z.2), Function.update (Function.update Q1 z (Q1 (z.1 - 1, z.2))) (z.1 - 1, z.2) 0) := by
            dsimp only [stepOut]; rw [if_neg (by tauto), if_pos hu]
          have h2 : stepOut a z Q2 = ((z.1 - 1, z.2), Function.update (Function.update Q2 z (Q2 (z.1 - 1, z.2))) (z.1 - 1, z.2) 0) := by
            dsimp only [stepOut]; rw [if_neg (by tauto), if_pos hu]
          rw [h1, h2]
          exact ⟨rfl, huc, hupd _ huc⟩
        · have h1 : stepOut a z Q1 = ((z.1, z.2 - 1), Function.update (Function.update Q1 z (Q1 (z.1, z.2 - 1))) (z.1, z.2 - 1) 0) := by
            dsimp only [stepOut]; rw [if_neg (by tauto), if_neg hu, if_pos hl]
          have h2 : stepOut a z Q2 = ((z.1, z.2 - 1), Function.update (Function.update Q2 z (Q2 (z.1, z.2 - 1))) (z.1, z.2 - 1) 0) := by
            dsimp only [stepOut]; rw [if_neg (by tauto), if_neg hu, if_pos hl]
          rw [h1, h2]
          exact ⟨rfl, hlc, hupd _ hlc⟩
        · exact (hnotA.elim hu hl).elim
      obtain ⟨h1, h2, h3, h4⟩ := hstep_same
      rw [← h1]
      obtain ⟨ih1, ih2, ih3⟩ := ih h2 h3
      exact ⟨ih1, ih2, fun y hy => ⟨(ih3 y hy).1.trans (h4 y hy).1, (ih3 y hy).2.trans (h4 y hy).2⟩⟩
    · rw [if_neg hnotA, if_neg hnotA]
      exact ⟨rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma slideOutAux_update_outside {a c : YoungDiagram} {fuel : ℕ} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    {w : ℕ × ℕ} (hzc : z ∈ c) (hw : w ∉ c) (v : ℕ) :
    let r := slideOutAux a fuel z Q
    slideOutAux a fuel z (Function.update Q w v) = (r.1, Function.update r.2 w v) := by
  have h := slideOutAux_eq_on_lower (a := a) (c := c) (fuel := fuel) (z := z)
    (Q1 := Function.update Q w v) (Q2 := Q) hzc
    (fun y hy => Function.update_of_ne (show y ≠ w from fun e => hw (e ▸ hy)) v Q)
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext h1 ?_
  dsimp only
  ext y
  by_cases hyw : y = w
  · subst hyw; rw [(h3 y hw).1, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hyw]
    by_cases hyc : y ∈ c
    · exact h2 y hyc
    · rw [(h3 y hyc).1, (h3 y hyc).2, Function.update_of_ne hyw]

/-- Interaction of one inward slide `slideInAux` with a strictly maximal corner cell `x` of value `m`. -/
private lemma slideInAux_step_max {a c : YoungDiagram} {x : ℕ × ℕ} (hx : IsCorner c x)
    {fuel : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ} {m : ℕ}
    (hS : IsHoledSYT a c h S) (hhx : h ≠ x)
    (hSx : S x = m) (hmax : ∀ y ∈ (c.cells \ a.cells).erase h, y ≠ x → S y < m)
    (hcor0 : IsCorner (eraseCorner c x hx) (slideInAux (eraseCorner c x hx) fuel h (Function.update S x 0)).1) :
    let c0 := eraseCorner c x hx
    let S0 := Function.update S x 0
    let res0 := slideInAux c0 fuel h S0
    if IsCorner c res0.1 then
      slideInAux c (fuel + 1) h S = (res0.1, Function.update res0.2 x m)
    else
      ((res0.1.1 + 1, res0.1.2) = x ∨ (res0.1.1, res0.1.2 + 1) = x) ∧
      slideInAux c (fuel + 1) h S = (x, Function.update res0.2 res0.1 m) := by
  have hbase : ∀ (h : ℕ × ℕ) (S : ℕ × ℕ → ℕ) (f : ℕ), 1 ≤ f →
      h ≠ x → S x = m → IsCorner (eraseCorner c x hx) h →
      if IsCorner c h then
        slideInAux c f h S = (h, Function.update (Function.update S x 0) x m)
      else
        ((h.1 + 1, h.2) = x ∨ (h.1, h.2 + 1) = x) ∧
        slideInAux c f h S = (x, Function.update (Function.update S x 0) h m) := by
    intro h S f hf hhx' hSx' hcorh
    have hhc : h ∈ c := eraseCorner_le hx hcorh.1
    have hS_upd : Function.update (Function.update S x 0) x m = S := by
      ext y
      by_cases hy : y = x
      · subst hy; simp [hSx']
      · simp [hy]
    have hnotd0 : (h.1 + 1, h.2) ∉ eraseCorner c x hx := hcorh.2.1
    have hnotr0 : (h.1, h.2 + 1) ∉ eraseCorner c x hx := hcorh.2.2
    by_cases hc_cor : IsCorner c h
    · rw [if_pos hc_cor, hS_upd]
      exact slideInAux_fuel_indep (f1 := 0) hc_cor (Nat.zero_le f)
    · rw [if_neg hc_cor]
      have hstep_x : ((h.1 + 1, h.2) ∈ c ∧ (h.1 + 1, h.2) = x ∧ (h.1, h.2 + 1) ∉ c) ∨
                     ((h.1, h.2 + 1) ∈ c ∧ (h.1, h.2 + 1) = x ∧ (h.1 + 1, h.2) ∉ c) := by
        by_cases hd : (h.1 + 1, h.2) ∈ c
        · have hdx : (h.1 + 1, h.2) = x := by
            by_contra hne; exact hnotd0 ((mem_eraseCorner hx).mpr ⟨hne, hd⟩)
          have hnr : (h.1, h.2 + 1) ∉ c := by
            intro hr
            have hrx : (h.1, h.2 + 1) = x := by
              by_contra hne; exact hnotr0 ((mem_eraseCorner hx).mpr ⟨hne, hr⟩)
            have := congrArg Prod.fst (hdx.trans hrx.symm); dsimp at this; omega
          exact Or.inl ⟨hd, hdx, hnr⟩
        · have hr : (h.1, h.2 + 1) ∈ c := by
            by_contra hnr; exact hc_cor ⟨hhc, hd, hnr⟩
          have hrx : (h.1, h.2 + 1) = x := by
            by_contra hne; exact hnotr0 ((mem_eraseCorner hx).mpr ⟨hne, hr⟩)
          exact Or.inr ⟨hr, hrx, hd⟩
      have hupd_eq : Function.update (Function.update S h (S x)) x 0 =
          Function.update (Function.update S x 0) h m := by
        ext y
        simp only [Function.update_apply]
        by_cases hyx : y = x
        · subst hyx; simp [hhx'.symm]
        · by_cases hyh : y = h
          · subst hyh; simp [hyx, hSx']
          · simp [hyx, hyh]
      have hone : ((h.1 + 1, h.2) = x ∨ (h.1, h.2 + 1) = x) ∧
          slideInAux c 1 h S = (x, Function.update (Function.update S x 0) h m) := by
        rcases hstep_x with ⟨hd, hdx, hnr⟩ | ⟨hr, hrx, hnd⟩
        · refine ⟨Or.inl hdx, ?_⟩
          have h1 : slideInAux c 1 h S = stepIn c h S := by
            unfold slideInAux; rw [if_pos (Or.inl hd)]; rfl
          rw [h1]
          dsimp only [stepIn]
          rw [if_neg (by tauto), if_pos hd, hdx, hupd_eq]
        · refine ⟨Or.inr hrx, ?_⟩
          have h1 : slideInAux c 1 h S = stepIn c h S := by
            unfold slideInAux; rw [if_pos (Or.inr hr)]; rfl
          rw [h1]
          dsimp only [stepIn]
          rw [if_neg (by tauto), if_neg hnd, if_pos hr, hrx, hupd_eq]
      have hcor1 : IsCorner c (slideInAux c 1 h S).1 := by rw [hone.2]; exact hx
      exact ⟨hone.1, (slideInAux_fuel_indep hcor1 hf).trans hone.2⟩
  induction fuel generalizing h S with
  | zero =>
    exact hbase h S 1 le_rfl hhx hSx hcor0
  | succ fuel ih =>
    set c0 := eraseCorner c x hx
    set S0 := Function.update S x 0
    have hha : h ∉ a := fun hm => (Finset.mem_sdiff.mp hS.2.1).2 ((YoungDiagram.mem_cells _).mpr hm)
    by_cases hnotC0 : (h.1 + 1, h.2) ∈ c0 ∨ (h.1, h.2 + 1) ∈ c0
    · have hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c :=
        hnotC0.imp (fun hm => eraseCorner_le hx hm) (fun hm => eraseCorner_le hx hm)
      have hmove_ok : ∀ (nxt : ℕ × ℕ), nxt ∈ c0 → nxt ∈ (c.cells \ a.cells).erase h →
          (Function.update (Function.update S h (S nxt)) nxt 0) x = m ∧
          Function.update (Function.update (Function.update S h (S nxt)) nxt 0) x 0 =
            Function.update (Function.update S0 h (S0 nxt)) nxt 0 ∧
          (∀ y ∈ (c.cells \ a.cells).erase nxt, y ≠ x →
            (Function.update (Function.update S h (S nxt)) nxt 0) y < m) := by
        intro nxt hnxt hnxt_E
        have hnx : nxt ≠ x := ((mem_eraseCorner hx).mp hnxt).1
        have hS0_nxt : S0 nxt = S nxt := Function.update_of_ne hnx 0 S
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne hnx.symm, Function.update_of_ne hhx.symm, hSx]
        · ext y
          simp only [Function.update_apply, S0]
          by_cases hyx : y = x
          · subst hyx; simp [hnx.symm, hhx.symm]
          · by_cases hyn : y = nxt
            · subst hyn; simp [hyx]
            · by_cases hyh : y = h
              · subst hyh; simp [hyx, hyn, hnx]
              · simp [hyx, hyn, hyh]
        · intro y hy hyx
          have hyn : y ≠ nxt := (Finset.mem_erase.mp hy).1
          rw [Function.update_of_ne hyn]
          by_cases hyh : y = h
          · subst hyh; rw [Function.update_self]; exact hmax nxt hnxt_E hnx
          · rw [Function.update_of_ne hyh]
            exact hmax y (Finset.mem_erase.mpr ⟨hyh, (Finset.mem_erase.mp hy).2⟩) hyx
      have hd_E : (h.1 + 1, h.2) ∈ c → (h.1 + 1, h.2) ∈ (c.cells \ a.cells).erase h := fun hdc =>
        Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
          Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc,
            fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
      have hr_E : (h.1, h.2 + 1) ∈ c → (h.1, h.2 + 1) ∈ (c.cells \ a.cells).erase h := fun hrc =>
        Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
          Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc,
            fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
      have hstep_same :
          (stepIn c h S).1 = (stepIn c0 h S0).1 ∧
          (stepIn c h S).1 ≠ x ∧
          (stepIn c h S).2 x = m ∧
          Function.update (stepIn c h S).2 x 0 = (stepIn c0 h S0).2 ∧
          ∀ y ∈ (c.cells \ a.cells).erase (stepIn c h S).1, y ≠ x → (stepIn c h S).2 y < m := by
        by_cases hd0 : (h.1 + 1, h.2) ∈ c0 <;> by_cases hr0 : (h.1, h.2 + 1) ∈ c0
        · have hd : (h.1 + 1, h.2) ∈ c := eraseCorner_le hx hd0
          have hr : (h.1, h.2 + 1) ∈ c := eraseCorner_le hx hr0
          have hdx : (h.1 + 1, h.2) ≠ x := ((mem_eraseCorner hx).mp hd0).1
          have hrx : (h.1, h.2 + 1) ≠ x := ((mem_eraseCorner hx).mp hr0).1
          have hS0d : S0 (h.1 + 1, h.2) = S (h.1 + 1, h.2) := Function.update_of_ne hdx 0 S
          have hS0r : S0 (h.1, h.2 + 1) = S (h.1, h.2 + 1) := Function.update_of_ne hrx 0 S
          by_cases hlt : S (h.1 + 1, h.2) < S (h.1, h.2 + 1)
          · have h1 : stepIn c h S = ((h.1 + 1, h.2), Function.update (Function.update S h (S (h.1 + 1, h.2))) (h.1 + 1, h.2) 0) := by
              dsimp only [stepIn]; rw [if_pos ⟨hd, hr⟩, if_pos hlt]
            have h2 : stepIn c0 h S0 = ((h.1 + 1, h.2), Function.update (Function.update S0 h (S0 (h.1 + 1, h.2))) (h.1 + 1, h.2) 0) := by
              dsimp only [stepIn]; rw [if_pos ⟨hd0, hr0⟩, hS0d, hS0r, if_pos hlt, ← hS0d]
            rw [h1, h2]
            obtain ⟨a1, a2, a3⟩ := hmove_ok _ hd0 (hd_E hd)
            exact ⟨rfl, hdx, a1, a2, a3⟩
          · have h1 : stepIn c h S = ((h.1, h.2 + 1), Function.update (Function.update S h (S (h.1, h.2 + 1))) (h.1, h.2 + 1) 0) := by
              dsimp only [stepIn]; rw [if_pos ⟨hd, hr⟩, if_neg hlt]
            have h2 : stepIn c0 h S0 = ((h.1, h.2 + 1), Function.update (Function.update S0 h (S0 (h.1, h.2 + 1))) (h.1, h.2 + 1) 0) := by
              dsimp only [stepIn]; rw [if_pos ⟨hd0, hr0⟩, hS0d, hS0r, if_neg hlt, ← hS0r]
            rw [h1, h2]
            obtain ⟨a1, a2, a3⟩ := hmove_ok _ hr0 (hr_E hr)
            exact ⟨rfl, hrx, a1, a2, a3⟩
        · have hd : (h.1 + 1, h.2) ∈ c := eraseCorner_le hx hd0
          have hdx : (h.1 + 1, h.2) ≠ x := ((mem_eraseCorner hx).mp hd0).1
          have h2 : stepIn c0 h S0 = ((h.1 + 1, h.2), Function.update (Function.update S0 h (S0 (h.1 + 1, h.2))) (h.1 + 1, h.2) 0) := by
            dsimp only [stepIn]; rw [if_neg (by tauto), if_pos hd0]
          have h1 : stepIn c h S = ((h.1 + 1, h.2), Function.update (Function.update S h (S (h.1 + 1, h.2))) (h.1 + 1, h.2) 0) := by
            dsimp only [stepIn]
            by_cases hr : (h.1, h.2 + 1) ∈ c
            · have hrx : (h.1, h.2 + 1) = x := by
                by_contra hne; exact hr0 ((mem_eraseCorner hx).mpr ⟨hne, hr⟩)
              have hlt_dr : S (h.1 + 1, h.2) < S (h.1, h.2 + 1) := by
                rw [hrx, hSx]; exact hmax _ (hd_E hd) hdx
              rw [if_pos ⟨hd, hr⟩, if_pos hlt_dr]
            · rw [if_neg (by tauto), if_pos hd]
          rw [h1, h2]
          obtain ⟨a1, a2, a3⟩ := hmove_ok _ hd0 (hd_E hd)
          exact ⟨rfl, hdx, a1, a2, a3⟩
        · have hr : (h.1, h.2 + 1) ∈ c := eraseCorner_le hx hr0
          have hrx : (h.1, h.2 + 1) ≠ x := ((mem_eraseCorner hx).mp hr0).1
          have h2 : stepIn c0 h S0 = ((h.1, h.2 + 1), Function.update (Function.update S0 h (S0 (h.1, h.2 + 1))) (h.1, h.2 + 1) 0) := by
            dsimp only [stepIn]; rw [if_neg (by tauto), if_neg hd0, if_pos hr0]
          have h1 : stepIn c h S = ((h.1, h.2 + 1), Function.update (Function.update S h (S (h.1, h.2 + 1))) (h.1, h.2 + 1) 0) := by
            dsimp only [stepIn]
            by_cases hd : (h.1 + 1, h.2) ∈ c
            · have hdx : (h.1 + 1, h.2) = x := by
                by_contra hne; exact hd0 ((mem_eraseCorner hx).mpr ⟨hne, hd⟩)
              have hnot_dr : ¬ S (h.1 + 1, h.2) < S (h.1, h.2 + 1) := by
                rw [hdx, hSx]; exact not_lt_of_gt (hmax _ (hr_E hr) hrx)
              rw [if_pos ⟨hd, hr⟩, if_neg hnot_dr]
            · rw [if_neg (by tauto), if_neg hd, if_pos hr]
          rw [h1, h2]
          obtain ⟨a1, a2, a3⟩ := hmove_ok _ hr0 (hr_E hr)
          exact ⟨rfl, hrx, a1, a2, a3⟩
        · exact (hnotC0.elim hd0 hr0).elim
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hstep_same
      simp only [slideInAux, if_pos hnotC0, if_pos hnotC] at hcor0 ⊢
      have hcor0' : IsCorner c0 (slideInAux c0 fuel (stepIn c h S).1 (Function.update (stepIn c h S).2 x 0)).1 := by
        rw [hs1, hs4]; exact hcor0
      rw [← hs1, ← hs4]
      exact ih (stepIn_isHoledSYT hS) hs2 hs3 hs5 hcor0'
    · -- `h` is already a corner of `c0`!
      have hcorh : IsCorner c0 h := by
        push Not at hnotC0
        exact ⟨(mem_eraseCorner hx).mpr ⟨hhx, (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hS.2.1).1⟩,
          hnotC0.1, hnotC0.2⟩
      have hstop0 : slideInAux c0 (fuel + 1) h S0 = (h, S0) := by
        simp only [slideInAux, if_neg hnotC0]
      dsimp only
      rw [hstop0]
      exact hbase h S (fuel + 2) (by omega) hhx hSx hcorh

private lemma eraseCorner_comm {c : YoungDiagram} {x q : ℕ × ℕ}
    (hx : IsCorner c x) (hq : IsCorner c q)
    (hq' : IsCorner (eraseCorner c x hx) q) (hx' : IsCorner (eraseCorner c q hq) x) :
    eraseCorner (eraseCorner c q hq) x hx' = eraseCorner (eraseCorner c x hx) q hq' := by
  ext z; simp only [YoungDiagram.mem_cells, mem_eraseCorner]; tauto

private lemma eraseCorner_congr {c : YoungDiagram} {p q : ℕ × ℕ} (hp : IsCorner c p)
    (hq : IsCorner c q) (h : p = q) :
    eraseCorner c p hp = eraseCorner c q hq := by
  subst h; rfl

/-- Removing the maximum cell `x` of `S` corresponds to one `slideOutAux` on `Q0`! -/
private lemma jdtPhiAux_step_max {k : ℕ} {a c : YoungDiagram} {A S : ℕ × ℕ → ℕ}
    {x : ℕ × ℕ} (hx : IsCorner c x)
    (hak : a.card = k) (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S)
    (hx_mem : x ∈ c.cells \ a.cells) (hx_val : S x = (c.cells \ a.cells).card - 1) :
    let c0 := eraseCorner c x hx
    let S0 := Function.update S x 0
    let r0 := jdtPhiAux k a c0 A S0 (fun _ => 0)
    let r := jdtPhiAux k a c A S (fun _ => 0)
    let resOut := slideOutAux r0.1 (x.1 + x.2) x r0.2.2
    ∃ (hadd : IsAddable r0.1 resOut.1),
      r.1 = insertCorner r0.1 resOut.1 hadd ∧
      r.2.1 = Function.update r0.2.1 resOut.1 ((c.cells \ a.cells).card - 1) ∧
      r.2.2 = resOut.2 := by
  induction k generalizing a c A S x with
  | zero =>
    have habot : a = ⊥ := by
      ext p; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hp
      have hpos : 0 < a.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    subst habot
    dsimp only [jdtPhiAux]
    have hadd : IsAddable (eraseCorner c x hx) x := isAddable_eraseCorner hx
    have hstop : slideOutAux (eraseCorner c x hx) (x.1 + x.2) x (fun _ => 0) = (x, fun _ => 0) :=
      slideOutAux_fuel_indep (f1 := 0) hadd (Nat.zero_le _)
    generalize hro : slideOutAux (eraseCorner c x hx) (x.1 + x.2) x (fun _ => 0) = ro
    rw [hstop] at hro
    subst hro
    refine ⟨hadd, (insertCorner_eraseCorner hx).symm, ?_, rfl⟩
    ext y
    by_cases hyx : y = x
    · subst hyx; rw [Function.update_self, hx_val]
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
  | succ k ih =>
    set m := (c.cells \ a.cells).card - 1
    set c0 := eraseCorner c x hx
    set S0 := Function.update S x 0
    have hS0 : IsSkewSYT a c0 S0 := eraseMax_isSkewSYT hS hx hx_mem hx_val
    have ha_sdiff : (a.cells \ (⊥ : YoungDiagram).cells).card = k + 1 := by
      rw [card_sdiff_eq_sub bot_le, bot_card_zero, Nat.sub_zero, hak]
    have hspec := findVal_spec hA (by omega : k < (a.cells \ (⊥ : YoungDiagram).cells).card)
    set p := findVal ⊥ a A k
    have hp : IsCorner a p := by
      have h := findVal_max_isCorner hA (by omega)
      rw [ha_sdiff, Nat.add_sub_cancel] at h; exact h
    set a' := eraseCorner a p hp
    set A' := Function.update A p 0
    have ha'k : a'.card = k := by have := card_eraseCorner hp; dsimp [a']; omega
    have hA' : IsSkewSYT ⊥ a' A' := eraseMax_isSkewSYT hA hp hspec.1 (by rw [ha_sdiff]; exact hspec.2)
    have hpx : p ≠ x := fun e => (Finset.mem_sdiff.mp hx_mem).2 ((YoungDiagram.mem_cells _).mpr (e ▸ hp.1))
    have hH0 : IsHoledSYT a' c p S := openHole_isHoledSYT hS hp
    have hH0_0 : IsHoledSYT a' c0 p S0 := openHole_isHoledSYT hS0 hp
    have hslide0 := slideInAux_isHoledSYT (fuel := 2 * c0.card) hH0_0
    have hq0 : IsCorner c0 (slideInAux c0 (2 * c0.card) p S0).1 := hslide0.2 (by omega)
    set res0 := slideInAux c0 (2 * c0.card) p S0
    have hslide := slideInAux_isHoledSYT (fuel := 2 * c.card) hH0
    have hq : IsCorner c (slideInAux c (2 * c.card) p S).1 := hslide.2 (by omega)
    have hmax : ∀ y ∈ (c.cells \ a'.cells).erase p, y ≠ x → S y < m := by
      intro y hy hyx
      have hy_orig : y ∈ c.cells \ a.cells := by
        rw [Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_eraseCorner] at hy
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
        exact ⟨hy.2.1, fun ha => hy.2.2 ⟨hy.1, ha⟩⟩
      have hlt := hS.2.2.1 y hy_orig
      have hne : S y ≠ S x := fun e => hyx (hS.2.2.2.1 y hy_orig x hx_mem e)
      omega
    have hstep := slideInAux_step_max hx (fuel := 2 * c0.card) hH0 hpx hx_val hmax hq0
    dsimp only at hstep
    have hc_card_eq : c0.card + 1 = c.card := card_eraseCorner hx
    have hfuel_le : 2 * c0.card + 1 ≤ 2 * c.card := by omega
    have hS0' : IsSkewSYT a' (eraseCorner c0 res0.1 hq0) res0.2 := closeHole_isSkewSYT hslide0.1 hq0
    set c0' := eraseCorner c0 res0.1 hq0
    set r0_sub := jdtPhiAux k a' c0' A' res0.2 (fun _ => 0)
    have hq0_not_c0' : res0.1 ∉ c0' := fun h => ((mem_eraseCorner hq0).mp h).1 rfl
    have hr0_eq : jdtPhiAux (k + 1) a c0 A S0 (fun _ => 0) =
        (r0_sub.1, r0_sub.2.1, Function.update r0_sub.2.2 res0.1 k) := by
      dsimp only [jdtPhiAux]
      rw [dif_pos hp, dif_pos hq0]
      exact jdtPhiAux_Q_update_outside hq0_not_c0' k
    have hv0 := jdtPhiAux_valid ha'k hA' hS0' (isPartialQ_init c0' k)
    have hQ0_sub_syt : IsSkewSYT r0_sub.1 c0' r0_sub.2.2 := isPartialQ_to_isSkewSYT hv0.2.1
    have hQ0_sub_card : (c0'.cells \ r0_sub.1.cells).card = k := by
      rw [card_sdiff_eq_sub hQ0_sub_syt.1]; have := hv0.2.2.1; dsimp only [r0_sub]; omega
    -- Split on whether `res0.1` is still a corner of `c` (Case A) or adjacent to `x` (Case B)!
    by_cases hq0_c : IsCorner c res0.1
    · -- Case A: `q = res0.1`, `x` stays at `x`!
      rw [if_pos hq0_c] at hstep
      have hcor1 : IsCorner c (slideInAux c (2 * c0.card + 1) p S).1 := by rw [hstep]; exact hq0_c
      have hres_eq : slideInAux c (2 * c.card) p S = (res0.1, Function.update res0.2 x m) :=
        (slideInAux_fuel_indep hcor1 hfuel_le).trans hstep
      have hres1_eq : (slideInAux c (2 * c.card) p S).1 = res0.1 := by rw [hres_eq]
      have hres2_eq : (slideInAux c (2 * c.card) p S).2 = Function.update res0.2 x m := by rw [hres_eq]
      set c' := eraseCorner c res0.1 hq0_c
      have hxq0 : x ≠ res0.1 := fun e => ((mem_eraseCorner hx).mp hq0.1).1 e.symm
      have hx_c' : IsCorner c' x :=
        ⟨(mem_eraseCorner hq0_c).mpr ⟨hxq0, hx.1⟩,
          fun h => hx.2.1 (eraseCorner_le hq0_c h),
          fun h => hx.2.2 (eraseCorner_le hq0_c h)⟩
      have hc'_erase : eraseCorner c' x hx_c' = c0' := eraseCorner_comm hx hq0_c hq0 hx_c'
      have hS' : IsSkewSYT a' c' (Function.update res0.2 x m) := by
        have h := closeHole_isSkewSYT hslide.1 hq
        have hc_eq : eraseCorner c (slideInAux c (2 * c.card) p S).1 hq = c' :=
          eraseCorner_congr hq hq0_c hres1_eq
        rw [hc_eq, hres2_eq] at h; exact h
      have hcard_sdiff' : (c'.cells \ a'.cells).card = (c.cells \ a.cells).card := by
        rw [card_sdiff_eq_sub hS'.1, card_sdiff_eq_sub hS.1]
        have h1 := card_eraseCorner hq0_c
        have h2 := card_eraseCorner hp
        have h3 : a.card ≤ c.card := Finset.card_le_card (fun _ hz => (YoungDiagram.mem_cells _).mpr (hS.1 ((YoungDiagram.mem_cells _).mp hz)))
        dsimp [c', a'] at h1 h2 ⊢; omega
      have hx_mem' : x ∈ c'.cells \ a'.cells :=
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hx_c'.1,
          fun h => (Finset.mem_sdiff.mp hx_mem).2 ((YoungDiagram.mem_cells _).mpr (eraseCorner_le hp ((YoungDiagram.mem_cells _).mp h)))⟩
      have hupd_back : Function.update (Function.update res0.2 x m) x 0 = res0.2 := by
        ext z
        by_cases hzx : z = x
        · rw [hzx]
          have hnot : x ∉ c0'.cells \ a'.cells := fun h =>
            ((mem_eraseCorner hx).mp (eraseCorner_le hq0 ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h).1))).1 rfl
          rw [Function.update_self, hS0'.2.1 x hnot]
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      have hih := ih hx_c' ha'k hA' hS' hx_mem' (by rw [Function.update_self, hcard_sdiff'])
      dsimp only at hih
      rw [hc'_erase, hupd_back, hcard_sdiff'] at hih
      obtain ⟨hadd, hih1, hih2, hih3⟩ := hih
      have hr_eq : jdtPhiAux (k + 1) a c A S (fun _ => 0) =
          ((jdtPhiAux k a' c' A' (Function.update res0.2 x m) (fun _ => 0)).1,
           (jdtPhiAux k a' c' A' (Function.update res0.2 x m) (fun _ => 0)).2.1,
           Function.update (jdtPhiAux k a' c' A' (Function.update res0.2 x m) (fun _ => 0)).2.2 res0.1 k) := by
        dsimp only [jdtPhiAux]
        rw [dif_pos hp, dif_pos hq]
        have hce : eraseCorner c (slideInAux c (2 * c.card) p S).1 hq = c' :=
          eraseCorner_congr hq hq0_c hres1_eq
        rw [hce, hres1_eq, hres2_eq]
        exact jdtPhiAux_Q_update_outside (fun h => ((mem_eraseCorner hq0_c).mp h).1 rfl) k
      have hq0_not_c' : res0.1 ∉ c' := fun h => ((mem_eraseCorner hq0_c).mp h).1 rfl
      have hout := slideOutAux_update_outside (a := r0_sub.1) (c := c') (fuel := x.1 + x.2)
        (z := x) (Q := r0_sub.2.2) hx_c'.1 hq0_not_c' k
      dsimp only at hout ⊢
      rw [hr0_eq, hr_eq]
      dsimp only
      generalize hro : slideOutAux r0_sub.1 (x.1 + x.2) x (Function.update r0_sub.2.2 res0.1 k) = ro
      rw [hout] at hro
      subst hro
      refine ⟨hadd, hih1, hih2, ?_⟩
      dsimp only
      rw [hih3]
    · -- Case B: `res0.1` is adjacent to `x`, so `q = x`, `c' = c0`, new max is at `res0.1`!
      rw [if_neg hq0_c] at hstep
      obtain ⟨hadj, hstep_eq⟩ := hstep
      change (res0.1.1 + 1, res0.1.2) = x ∨ (res0.1.1, res0.1.2 + 1) = x at hadj
      have hcor1 : IsCorner c (slideInAux c (2 * c0.card + 1) p S).1 := by rw [hstep_eq]; exact hx
      have hres_eq : slideInAux c (2 * c.card) p S = (x, Function.update res0.2 res0.1 m) :=
        (slideInAux_fuel_indep hcor1 hfuel_le).trans hstep_eq
      have hres1_eq : (slideInAux c (2 * c.card) p S).1 = x := congrArg Prod.fst hres_eq
      have hres2_eq : (slideInAux c (2 * c.card) p S).2 = Function.update res0.2 res0.1 m := congrArg Prod.snd hres_eq
      have hS' : IsSkewSYT a' c0 (Function.update res0.2 res0.1 m) := by
        have h := closeHole_isSkewSYT hslide.1 hq
        have hc_eq : eraseCorner c (slideInAux c (2 * c.card) p S).1 hq = c0 :=
          eraseCorner_congr hq hx hres1_eq
        rw [hc_eq, hres2_eq] at h; exact h
      have hcard_sdiff' : (c0.cells \ a'.cells).card = (c.cells \ a.cells).card := by
        rw [card_sdiff_eq_sub hS'.1, card_sdiff_eq_sub hS.1]
        have h2 := card_eraseCorner hp
        have h3 : a.card ≤ c.card := Finset.card_le_card (fun _ hz => (YoungDiagram.mem_cells _).mpr (hS.1 ((YoungDiagram.mem_cells _).mp hz)))
        dsimp [a'] at h2 ⊢; omega
      have hq0_mem' : res0.1 ∈ c0.cells \ a'.cells := hslide0.1.2.1
      have hupd_back : Function.update (Function.update res0.2 res0.1 m) res0.1 0 = res0.2 := by
        ext z
        by_cases hzq : z = res0.1
        · subst hzq
          have hnot : res0.1 ∉ c0'.cells \ a'.cells := fun h =>
            ((mem_eraseCorner hq0).mp ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h).1)).1 rfl
          rw [Function.update_self, hS0'.2.1 res0.1 hnot]
        · rw [Function.update_of_ne hzq, Function.update_of_ne hzq]
      have hih := ih hq0 ha'k hA' hS' hq0_mem' (by rw [Function.update_self, hcard_sdiff'])
      dsimp only at hih
      rw [hupd_back, hcard_sdiff'] at hih
      obtain ⟨hadd, hih1, hih2, hih3⟩ := hih
      have hr_eq : jdtPhiAux (k + 1) a c A S (fun _ => 0) =
          ((jdtPhiAux k a' c0 A' (Function.update res0.2 res0.1 m) (fun _ => 0)).1,
           (jdtPhiAux k a' c0 A' (Function.update res0.2 res0.1 m) (fun _ => 0)).2.1,
           Function.update (jdtPhiAux k a' c0 A' (Function.update res0.2 res0.1 m) (fun _ => 0)).2.2 x k) := by
        dsimp only [jdtPhiAux]
        rw [dif_pos hp, dif_pos hq]
        have hce : eraseCorner c (slideInAux c (2 * c.card) p S).1 hq = c0 :=
          eraseCorner_congr hq hx hres1_eq
        rw [hce, hres1_eq, hres2_eq]
        exact jdtPhiAux_Q_update_outside (fun h => ((mem_eraseCorner hx).mp h).1 rfl) k
      -- Now evaluate the FIRST step of `slideOutAux r0_sub.1 (x.1 + x.2) x (Function.update r0_sub.2.2 res0.1 k)`!
      have hq0_not_b0 : res0.1 ∉ r0_sub.1 := fun h => hq0_not_c0' (hQ0_sub_syt.1 h)
      have hq0_ne_x : res0.1 ≠ x := ((mem_eraseCorner hx).mp hq0.1).1
      have hQ0_q0 : r0_sub.2.2 res0.1 = 0 :=
        hQ0_sub_syt.2.1 res0.1 (fun h => hq0_not_c0' ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h).1))
      have hupd_step : Function.update (Function.update (Function.update r0_sub.2.2 res0.1 k) x
            (Function.update r0_sub.2.2 res0.1 k res0.1)) res0.1 0 =
          Function.update r0_sub.2.2 x k := by
        ext z
        simp only [Function.update_apply]
        by_cases hzq : z = res0.1
        · subst hzq; simp [hq0_ne_x, hQ0_q0]
        · by_cases hzx : z = x
          · subst hzx; simp [hzq]
          · simp [hzq, hzx]
      have hfirst :
          x.1 + x.2 = res0.1.1 + res0.1.2 + 1 ∧
          ((0 < x.1 ∧ (x.1 - 1, x.2) ∉ r0_sub.1) ∨ (0 < x.2 ∧ (x.1, x.2 - 1) ∉ r0_sub.1)) ∧
          stepOut r0_sub.1 x (Function.update r0_sub.2.2 res0.1 k) =
            (res0.1, Function.update r0_sub.2.2 x k) := by
        rcases hadj with hdx | hrx
        · have hx1 : 0 < x.1 := by rw [← hdx]; omega
          have hu_eq : (x.1 - 1, x.2) = res0.1 := by rw [← hdx]; exact Prod.ext (by dsimp only; omega) rfl
          have hu : 0 < x.1 ∧ (x.1 - 1, x.2) ∉ r0_sub.1 := ⟨hx1, hu_eq ▸ hq0_not_b0⟩
          refine ⟨by rw [← hdx]; dsimp only; omega, Or.inl hu, ?_⟩
          dsimp only [stepOut]
          by_cases hl : 0 < x.2 ∧ (x.1, x.2 - 1) ∉ r0_sub.1
          · rw [if_pos ⟨hu, hl⟩]
            have hw_ne_x : (x.1, x.2 - 1) ≠ x := fun e => by have := (Prod.mk.inj e).2; have := hl.1; omega
            have hw_ne_q0 : (x.1, x.2 - 1) ≠ res0.1 := fun e => by
              have h1 := congrArg Prod.fst e; rw [← hdx] at h1; dsimp only at h1; omega
            have hw_c0' : (x.1, x.2 - 1) ∈ c0'.cells \ r0_sub.1.cells :=
              Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
                ((mem_eraseCorner hq0).mpr ⟨hw_ne_q0, (mem_eraseCorner hx).mpr ⟨hw_ne_x,
                  c.up_left_mem le_rfl (Nat.sub_le _ _) hx.1⟩⟩),
                fun hm => hl.2 ((YoungDiagram.mem_cells _).mp hm)⟩
            have hlt_w : Function.update r0_sub.2.2 res0.1 k (x.1, x.2 - 1) <
                Function.update r0_sub.2.2 res0.1 k (x.1 - 1, x.2) := by
              rw [hu_eq, Function.update_self, Function.update_of_ne hw_ne_q0]
              have := hQ0_sub_syt.2.2.1 _ hw_c0'
              omega
            rw [if_pos hlt_w, hu_eq, hupd_step]
          · rw [if_neg (by tauto), if_pos hu, hu_eq, hupd_step]
        · have hx2 : 0 < x.2 := by rw [← hrx]; omega
          have hl_eq : (x.1, x.2 - 1) = res0.1 := by rw [← hrx]; exact Prod.ext rfl (by dsimp only; omega)
          have hl : 0 < x.2 ∧ (x.1, x.2 - 1) ∉ r0_sub.1 := ⟨hx2, hl_eq ▸ hq0_not_b0⟩
          refine ⟨by rw [← hrx]; dsimp only; omega, Or.inr hl, ?_⟩
          dsimp only [stepOut]
          by_cases hu : 0 < x.1 ∧ (x.1 - 1, x.2) ∉ r0_sub.1
          · rw [if_pos ⟨hu, hl⟩]
            have hw_ne_x : (x.1 - 1, x.2) ≠ x := fun e => by have := (Prod.mk.inj e).1; have := hu.1; omega
            have hw_ne_q0 : (x.1 - 1, x.2) ≠ res0.1 := fun e => by
              have h1 := congrArg Prod.snd e; rw [← hrx] at h1; dsimp only at h1; omega
            have hw_c0' : (x.1 - 1, x.2) ∈ c0'.cells \ r0_sub.1.cells :=
              Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
                ((mem_eraseCorner hq0).mpr ⟨hw_ne_q0, (mem_eraseCorner hx).mpr ⟨hw_ne_x,
                  c.up_left_mem (Nat.sub_le _ _) le_rfl hx.1⟩⟩),
                fun hm => hu.2 ((YoungDiagram.mem_cells _).mp hm)⟩
            have hnot_lt : ¬ Function.update r0_sub.2.2 res0.1 k (x.1, x.2 - 1) <
                Function.update r0_sub.2.2 res0.1 k (x.1 - 1, x.2) := by
              rw [hl_eq, Function.update_self, Function.update_of_ne hw_ne_q0]
              have := hQ0_sub_syt.2.2.1 _ hw_c0'
              omega
            rw [if_neg hnot_lt, hl_eq, hupd_step]
          · rw [if_neg (by tauto), if_neg hu, if_pos hl, hl_eq, hupd_step]
      have hx_not_c0 : x ∉ c0 := fun h => ((mem_eraseCorner hx).mp h).1 rfl
      have hout_rem := slideOutAux_update_outside (a := r0_sub.1) (c := c0) (fuel := res0.1.1 + res0.1.2)
        (z := res0.1) (Q := r0_sub.2.2) hq0.1 hx_not_c0 k
      have hslide_all : slideOutAux r0_sub.1 (x.1 + x.2) x (Function.update r0_sub.2.2 res0.1 k) =
          ((slideOutAux r0_sub.1 (res0.1.1 + res0.1.2) res0.1 r0_sub.2.2).1,
           Function.update (slideOutAux r0_sub.1 (res0.1.1 + res0.1.2) res0.1 r0_sub.2.2).2 x k) := by
        rw [hfirst.1, slideOutAux, if_pos hfirst.2.1, hfirst.2.2]
        exact hout_rem
      dsimp only
      rw [hr0_eq, hr_eq]
      dsimp only
      generalize hro : slideOutAux r0_sub.1 (x.1 + x.2) x (Function.update r0_sub.2.2 res0.1 k) = ro
      rw [hslide_all] at hro
      subst hro
      refine ⟨hadd, hih1, hih2, ?_⟩
      dsimp only
      rw [hih3]

/-- Main jeu de taquin duality theorem: `jdtPhi` is an exact involution! -/
private lemma jdtPhi_invol {a c : YoungDiagram} {A S : ℕ × ℕ → ℕ}
    (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S) :
    let res := jdtPhi a c A S
    jdtPhi res.1 c res.2.1 res.2.2 = (a, A, S) := by
  suffices h : ∀ (n : ℕ) (a c : YoungDiagram) (A S : ℕ × ℕ → ℕ),
      c.card = n → IsSkewSYT ⊥ a A → IsSkewSYT a c S →
      let res := jdtPhi a c A S
      jdtPhi res.1 c res.2.1 res.2.2 = (a, A, S) by
    exact h c.card a c A S rfl hA hS
  intro n
  induction n with
  | zero =>
    intro a c A S hcn hA hS
    have hc : c = ⊥ := by
      ext p; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hp
      have hpos : 0 < c.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    have ha : a = ⊥ := le_bot_iff.mp (hc ▸ hS.1)
    subst hc; subst ha
    have hA0 : A = fun _ => 0 := by ext p; exact hA.2.1 p (by simp)
    have hS0 : S = fun _ => 0 := by ext p; exact hS.2.1 p (by simp)
    subst hA0; subst hS0
    simp [jdtPhi, jdtPhiAux, bot_card_zero]
  | succ n ih =>
    intro a c A S hcn hA hS
    have hca : a.card ≤ c.card := Finset.card_le_card (fun _ hz => (YoungDiagram.mem_cells _).mpr (hS.1 ((YoungDiagram.mem_cells _).mp hz)))
    by_cases hEq_card : a.card = c.card
    · -- `a = c` and `S = 0`!
      have hac : a = c := by
        have hle : c.cells.card ≤ a.cells.card := by change c.card ≤ a.card; omega
        have hce : a.cells = c.cells := Finset.eq_of_subset_of_card_le
          (fun _ hz => (YoungDiagram.mem_cells _).mpr (hS.1 ((YoungDiagram.mem_cells _).mp hz))) hle
        exact YoungDiagram.ext_iff.mpr hce
      subst hac
      have hS0 : S = fun _ => 0 := by
        ext p; exact hS.2.1 p (by simp)
      subst hS0
      have hphi : jdtPhi a a A (fun _ => 0) = (⊥, fun _ => 0, A) :=
        jdtPhiAux_eq_self rfl hA
      dsimp only
      rw [hphi]
      simp [jdtPhi, jdtPhiAux, bot_card_zero]
    · -- `0 < (c.cells \ a.cells).card`, so remove max cell `x` of `S`!
      have hpos : 0 < (c.cells \ a.cells).card := by
        rw [card_sdiff_eq_sub hS.1]; omega
      set m := (c.cells \ a.cells).card - 1
      set x := findVal a c S m
      have hspec := findVal_spec hS (by omega : m < (c.cells \ a.cells).card)
      have hx : IsCorner c x := findVal_max_isCorner hS hpos
      set c0 := eraseCorner c x hx
      set S0 := Function.update S x 0
      have hc0_card : c0.card = n := by have := card_eraseCorner hx; dsimp [c0]; omega
      have hS0 : IsSkewSYT a c0 S0 := eraseMax_isSkewSYT hS hx hspec.1 hspec.2
      set r0 := jdtPhi a c0 A S0
      have hr0_valid := jdtPhi_valid hA hS0
      have hih : jdtPhi r0.1 c0 r0.2.1 r0.2.2 = (a, A, S0) := ih a c0 A S0 hc0_card hA hS0
      have hstep := jdtPhiAux_step_max hx rfl hA hS hspec.1 hspec.2
      dsimp only at hstep
      obtain ⟨hadd, hr1, hr2, hr3⟩ := hstep
      set pstar := (slideOutAux r0.1 (x.1 + x.2) x r0.2.2).1
      set Q := (slideOutAux r0.1 (x.1 + x.2) x r0.2.2).2
      have hb_eq : (jdtPhi a c A S).1 = insertCorner r0.1 pstar hadd := hr1
      have hP_eq : (jdtPhi a c A S).2.1 = Function.update r0.2.1 pstar m := hr2
      have hQ_eq : (jdtPhi a c A S).2.2 = Q := hr3
      have hr0_card : r0.1.card = m := by
        have h1 := hr0_valid.2.2.1
        have hsd := card_sdiff_eq_sub hS.1
        dsimp only [r0, c0, m] at h1 hc0_card ⊢; omega
      have hb_card : (insertCorner r0.1 pstar hadd).card = m + 1 := by
        have h1 := card_insertCorner hadd
        change (insertCorner r0.1 pstar hadd).card = r0.1.card + 1 at h1
        rw [h1, hr0_card]
      have hP_syt : IsSkewSYT ⊥ (insertCorner r0.1 pstar hadd) (Function.update r0.2.1 pstar m) := by
        rw [← hb_eq, ← hP_eq]; exact (jdtPhi_valid hA hS).1
      have hpstar_mem : pstar ∈ (insertCorner r0.1 pstar hadd).cells \ (⊥ : YoungDiagram).cells := by
        rw [bot_cells_empty, Finset.sdiff_empty, YoungDiagram.mem_cells]
        exact (mem_insertCorner hadd).mpr (Or.inl rfl)
      have hfp : findVal ⊥ (insertCorner r0.1 pstar hadd) (Function.update r0.2.1 pstar m) m = pstar :=
        findVal_eq_of_mem hP_syt hpstar_mem (Function.update_self _ _ _)
      have hpcor : IsCorner (insertCorner r0.1 pstar hadd) pstar := isCorner_insertCorner hadd
      have hQ0_holed : IsHoledSYT r0.1 c x r0.2.2 := by
        have h := openOuterHole_isHoledSYT hr0_valid.2.1 (isAddable_eraseCorner hx)
        rwa [insertCorner_eraseCorner hx] at h
      have hfuel_le : x.1 + x.2 ≤ 2 * c.card := by
        have := cell_lt_card hx.1; omega
      have hback : slideInAux c (2 * c.card) pstar Q = (x, r0.2.2) :=
        slideInAux_slideOutAux hQ0_holed hx hfuel_le
      have hP_back : Function.update (Function.update r0.2.1 pstar m) pstar 0 = r0.2.1 := by
        ext z
        by_cases hzp : z = pstar
        · rw [hzp]
          have hnot : pstar ∉ r0.1.cells \ (⊥ : YoungDiagram).cells := fun h =>
            hadd.1 ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h).1)
          rw [Function.update_self, hr0_valid.1.2.1 pstar hnot]
        · rw [Function.update_of_ne hzp, Function.update_of_ne hzp]
      have hx_not_c0 : x ∉ c0 := fun h => ((mem_eraseCorner hx).mp h).1 rfl
      have her : eraseCorner (insertCorner r0.1 pstar hadd) pstar hpcor = r0.1 :=
        eraseCorner_insertCorner hadd
      dsimp only
      rw [hb_eq, hP_eq, hQ_eq]
      unfold jdtPhi
      rw [hb_card]
      dsimp only [jdtPhiAux]
      rw [hfp, dif_pos hpcor, her, hP_back, hback, dif_pos hx]
      change jdtPhiAux m r0.1 c0 r0.2.1 r0.2.2 (Function.update (fun _ => 0) x m) = (a, A, S)
      rw [jdtPhiAux_Q_update_outside hx_not_c0 m]
      have hih' : jdtPhiAux m r0.1 c0 r0.2.1 r0.2.2 (fun _ => 0) = (a, A, S0) := by
        rw [← hr0_card]; exact hih
      rw [hih']
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      ext z
      by_cases hzx : z = x
      · subst hzx; rw [Function.update_self, hspec.2]
      · rw [Function.update_of_ne hzx]; dsimp only [S0]; rw [Function.update_of_ne hzx]

/-- Conjugation bijection on SYT rectification fibers (`S ↦ transS S`). -/
private noncomputable def equiv_fiber_transpose (a b c : YoungDiagram) (P : ℕ × ℕ → ℕ)
    (hP : IsSkewSYT ⊥ b P) :
    { S : ℕ × ℕ → ℕ // IsSkewSYT a c S ∧ rsWord (readRow a c S) = toTab b P } ≃
    { S' : ℕ × ℕ → ℕ // IsSkewSYT a.transpose c.transpose S' ∧
      rsWord (readRow a.transpose c.transpose S') = toTab b.transpose (transS P) } := by
  have hfwd : ∀ (a b c : YoungDiagram) (P S : ℕ × ℕ → ℕ),
      IsSkewSYT ⊥ b P → IsSkewSYT a c S → rsWord (readRow a c S) = toTab b P →
      IsSkewSYT a.transpose c.transpose (transS S) ∧
      rsWord (readRow a.transpose c.transpose (transS S)) = toTab b.transpose (transS P) := by
    intro a b c P S hP hS hrs
    refine ⟨isSkewSYT_transpose hS, ?_⟩
    set A := uRowSYT a
    have hA : IsSkewSYT ⊥ a A := uRowSYT_isSkewSYT a
    have hv := jdtPhi_valid hA hS
    have hEq_tab : toTab (jdtPhi a c A S).1 (jdtPhi a c A S).2.1 = toTab b P := hv.2.2.2.trans hrs
    obtain ⟨hb_eq, hP_eq⟩ := toTab_inj hv.1 hP hEq_tab
    have htr := jdtPhi_transpose hA hS
    have hv_tr := jdtPhi_valid (isSkewSYT_transpose hA) (isSkewSYT_transpose hS)
    have hEq_rs : rsWord (readRow a.transpose c.transpose (transS S)) =
        toTab (jdtPhi a.transpose c.transpose (transS A) (transS S)).1
              (jdtPhi a.transpose c.transpose (transS A) (transS S)).2.1 := hv_tr.2.2.2.symm
    rw [hEq_rs, htr, hb_eq, hP_eq]
  refine
    { toFun := fun x => ⟨transS x.1, hfwd a b c P x.1 hP x.2.1 x.2.2⟩
      invFun := fun x =>
        ⟨transS x.1, by
          have h := hfwd a.transpose b.transpose c.transpose (transS P) x.1 (isSkewSYT_transpose hP) x.2.1 x.2.2
          simpa [YoungDiagram.transpose_transpose, transS_transS] using h⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- Independence of the SYT rectification fiber from the choice of straight SYT `P` of shape `b`. -/
private noncomputable def equiv_fiber_indep (a b c : YoungDiagram) (P1 P2 : ℕ × ℕ → ℕ)
    (hP1 : IsSkewSYT ⊥ b P1) (hP2 : IsSkewSYT ⊥ b P2) :
    { S : ℕ × ℕ → ℕ // IsSkewSYT a c S ∧ rsWord (readRow a c S) = toTab b P1 } ≃
    { S : ℕ × ℕ → ℕ // IsSkewSYT a c S ∧ rsWord (readRow a c S) = toTab b P2 } := by
  set A0 := uRowSYT a
  have hA0 : IsSkewSYT ⊥ a A0 := uRowSYT_isSkewSYT a
  have heq : ∀ (P : ℕ × ℕ → ℕ), IsSkewSYT ⊥ b P →
      { S : ℕ × ℕ → ℕ // IsSkewSYT a c S ∧ rsWord (readRow a c S) = toTab b P } ≃
      { Q : ℕ × ℕ → ℕ // IsSkewSYT b c Q ∧ rsWord (readRow b c Q) = toTab a A0 } := by
    intro P hP
    refine
      { toFun := fun x =>
          ⟨(jdtPhi a c A0 x.1).2.2, by
            have hv := jdtPhi_valid hA0 x.2.1
            obtain ⟨hb_eq, hP_eq⟩ := toTab_inj hv.1 hP (hv.2.2.2.trans x.2.2)
            have hQ_syt : IsSkewSYT b c (jdtPhi a c A0 x.1).2.2 := by
              have hv21 := hv.2.1; rw [hb_eq] at hv21; exact hv21
            have hinv := jdtPhi_invol hA0 x.2.1
            dsimp only at hinv
            rw [hb_eq, hP_eq] at hinv
            have hv2 := jdtPhi_valid hP hQ_syt
            have hrsQ : rsWord (readRow b c (jdtPhi a c A0 x.1).2.2) = toTab a A0 := by
              rw [← hv2.2.2.2, hinv]
            exact ⟨hQ_syt, hrsQ⟩⟩
        invFun := fun x =>
          ⟨(jdtPhi b c P x.1).2.2, by
            have hv := jdtPhi_valid hP x.2.1
            obtain ⟨ha_eq, hA_eq⟩ := toTab_inj hv.1 hA0 (hv.2.2.2.trans x.2.2)
            have hS_syt : IsSkewSYT a c (jdtPhi b c P x.1).2.2 := by
              have hv21 := hv.2.1; rw [ha_eq] at hv21; exact hv21
            have hinv := jdtPhi_invol hP x.2.1
            dsimp only at hinv
            rw [ha_eq, hA_eq] at hinv
            have hv2 := jdtPhi_valid hA0 hS_syt
            have hrsS : rsWord (readRow a c (jdtPhi b c P x.1).2.2) = toTab b P := by
              rw [← hv2.2.2.2, hinv]
            exact ⟨hS_syt, hrsS⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          have hv := jdtPhi_valid hA0 x.2.1
          obtain ⟨hb_eq, hP_eq⟩ := toTab_inj hv.1 hP (hv.2.2.2.trans x.2.2)
          have hinv := jdtPhi_invol hA0 x.2.1
          dsimp only at hinv
          rw [hb_eq, hP_eq] at hinv
          change (jdtPhi b c P (jdtPhi a c A0 x.1).2.2).2.2 = x.1
          rw [hinv]
        right_inv := fun x => by
          apply Subtype.ext
          have hv := jdtPhi_valid hP x.2.1
          obtain ⟨ha_eq, hA_eq⟩ := toTab_inj hv.1 hA0 (hv.2.2.2.trans x.2.2)
          have hinv := jdtPhi_invol hP x.2.1
          dsimp only at hinv
          rw [ha_eq, hA_eq] at hinv
          change (jdtPhi a c A0 (jdtPhi b c P x.1).2.2).2.2 = x.1
          rw [hinv] }
  exact (heq P1 hP1).trans (heq P2 hP2).symm

/- ### Section 4: Littlewood-Richardson standardization bijection & main conjugation symmetry theorem -/

private noncomputable def rowOf (b : YoungDiagram) (v : ℕ) : ℕ :=
  (findVal ⊥ b (uRowSYT b) v).1

private noncomputable def colOf (b : YoungDiagram) (v : ℕ) : ℕ :=
  (findVal ⊥ b (uRowSYT b) v).2

private lemma rowOf_colOf_mem {b : YoungDiagram} {v : ℕ} (hv : v < b.card) :
    (rowOf b v, colOf b v) ∈ b ∧ rowOffset b (rowOf b v) + colOf b v = v := by
  have hb_sdiff : (b.cells \ (⊥ : YoungDiagram).cells).card = b.card := by
    rw [card_sdiff_eq_sub bot_le, bot_card_zero, Nat.sub_zero]
  have hspec := findVal_spec (uRowSYT_isSkewSYT b) (by rw [hb_sdiff]; exact hv)
  have hmem : findVal ⊥ b (uRowSYT b) v ∈ b :=
    (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hspec.1).1
  refine ⟨hmem, ?_⟩
  have heq := hspec.2
  simp only [uRowSYT, if_pos hmem] at heq
  exact heq

private lemma rowOf_uRowSYT {b : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ b) :
    rowOf b (uRowSYT b p) = p.1 ∧ colOf b (uRowSYT b p) = p.2 := by
  have hmem : p ∈ b.cells \ (⊥ : YoungDiagram).cells := by
    rw [bot_cells_empty, Finset.sdiff_empty, YoungDiagram.mem_cells]; exact hp
  have hf := findVal_eq_of_mem (uRowSYT_isSkewSYT b) hmem rfl
  exact ⟨congrArg Prod.fst hf, congrArg Prod.snd hf⟩

private lemma rowOf_mono {b : YoungDiagram} {v1 v2 : ℕ} (h12 : v1 ≤ v2) (hv2 : v2 < b.card) :
    rowOf b v1 ≤ rowOf b v2 := by
  by_contra hlt
  have hgt : rowOf b v2 < rowOf b v1 := by omega
  obtain ⟨hm1, he1⟩ := rowOf_colOf_mem (lt_of_le_of_lt h12 hv2)
  obtain ⟨hm2, he2⟩ := rowOf_colOf_mem hv2
  have hc2 : colOf b v2 < b.rowLen (rowOf b v2) := YoungDiagram.mem_iff_lt_rowLen.mp hm2
  have hmo : rowOffset b (rowOf b v2 + 1) ≤ rowOffset b (rowOf b v1) := rowOffset_mono b hgt
  rw [rowOffset_succ] at hmo
  omega

private lemma rowOf_lt_card {b : YoungDiagram} {v : ℕ} (hv : v < b.card) :
    rowOf b v < b.card :=
  row_lt_card (rowOf_colOf_mem hv).1

private lemma rowOf_eq_iff {b : YoungDiagram} {v : ℕ} (hv : v < b.card) (i : ℕ) :
    rowOf b v = i ↔ rowOffset b i ≤ v ∧ v < rowOffset b i + b.rowLen i := by
  obtain ⟨hm, he⟩ := rowOf_colOf_mem hv
  have hcol : colOf b v < b.rowLen (rowOf b v) := YoungDiagram.mem_iff_lt_rowLen.mp hm
  constructor
  · rintro rfl; omega
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (rowOf b v) i with hlt | hEq | hgt
    · have hmo := rowOffset_mono b hlt
      rw [rowOffset_succ] at hmo; omega
    · exact hEq
    · have hmo := rowOffset_mono b hgt
      rw [rowOffset_succ] at hmo; omega

private lemma card_filter_range_rowOf (b : YoungDiagram) (i : ℕ) :
    ((Finset.range b.card).filter fun v => rowOf b v = i).card = b.rowLen i := by
  have hEq : ((Finset.range b.card).filter fun v => rowOf b v = i) =
      (Finset.range (b.rowLen i)).image (fun j => rowOffset b i + j) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hv, hrow⟩
      rw [rowOf_eq_iff hv] at hrow
      exact ⟨v - rowOffset b i, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hmem : (i, j) ∈ b := YoungDiagram.mem_iff_lt_rowLen.mpr hj
      have hv : rowOffset b i + j < b.card := rowOffset_add_lt_card hmem
      exact ⟨hv, (rowOf_eq_iff hv i).mpr ⟨by omega, by omega⟩⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

/-- Combined LR + left-to-right standardization invariant on any domain `D` (skew or holed). -/
private def IsLRStd (b : YoungDiagram) (D : Finset (ℕ × ℕ)) (S : ℕ × ℕ → ℕ) : Prop :=
  D.card = b.card ∧
  (∀ x ∈ D, ∀ y ∈ D, x.2 = y.2 → x.1 < y.1 → rowOf b (S x) < rowOf b (S y)) ∧
  (∀ x ∈ D, ∀ y ∈ D, rowOf b (S x) = rowOf b (S y) → (S x < S y ↔ x.2 < y.2)) ∧
  (∀ (last : ℕ × ℕ) (i : ℕ),
    (D.filter fun p => inReadingPrefix p last ∧ rowOf b (S p) = i + 1).card ≤
    (D.filter fun p => inReadingPrefix p last ∧ rowOf b (S p) = i).card)

/-- `IsLRStd` for the canonical straight SYT `uRowSYT b` on `b.cells \ ⊥.cells`. -/
private lemma uRowSYT_isLRStd (b : YoungDiagram) :
    IsLRStd b (b.cells \ (⊥ : YoungDiagram).cells) (uRowSYT b) := by
  have hsdiff : b.cells \ (⊥ : YoungDiagram).cells = b.cells := by
    rw [bot_cells_empty, Finset.sdiff_empty]
  have hrow_u : ∀ p ∈ b.cells, rowOf b (uRowSYT b p) = p.1 := fun p hp =>
    (rowOf_uRowSYT ((YoungDiagram.mem_cells _).mp hp)).1
  refine ⟨by rw [hsdiff], ?_, ?_, ?_⟩
  · intro x hx y hy _ h1
    rw [hsdiff] at hx hy; rw [hrow_u x hx, hrow_u y hy]; exact h1
  · intro x hx y hy hEq
    rw [hsdiff] at hx hy
    rw [hrow_u x hx, hrow_u y hy] at hEq
    have hxm : x ∈ b := (YoungDiagram.mem_cells _).mp hx
    have hym : y ∈ b := (YoungDiagram.mem_cells _).mp hy
    simp only [uRowSYT, if_pos hxm, if_pos hym, hEq]
    omega
  · intro last i
    rw [hsdiff]
    have hsub : ((b.cells.filter fun p => inReadingPrefix p last ∧ rowOf b (uRowSYT b p) = i + 1).image
        (fun p => (i, p.2))) ⊆
        (b.cells.filter fun p => inReadingPrefix p last ∧ rowOf b (uRowSYT b p) = i) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpb, hpre, hrow⟩ := Finset.mem_filter.mp hp
      rw [hrow_u p hpb] at hrow
      have hpm : p ∈ b := (YoungDiagram.mem_cells _).mp hpb
      have hqm : (i, p.2) ∈ b := b.up_left_mem (by omega) le_rfl hpm
      have hqb : (i, p.2) ∈ b.cells := (YoungDiagram.mem_cells _).mpr hqm
      refine Finset.mem_filter.mpr ⟨hqb, ?_, by rw [hrow_u _ hqb]⟩
      rcases hpre with hlt | ⟨heq, hcol⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    have hcard := Finset.card_le_card hsub
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (i, p.2))
        ↑(b.cells.filter fun p => inReadingPrefix p last ∧ rowOf b (uRowSYT b p) = i + 1) := by
      intro p hp q hq hEq
      have hp1 : p.1 = i + 1 := by
        have := Finset.mem_filter.mp hp; rw [← hrow_u p this.1]; exact this.2.2
      have hq1 : q.1 = i + 1 := by
        have := Finset.mem_filter.mp hq; rw [← hrow_u q this.1]; exact this.2.2
      exact Prod.ext (hp1.trans hq1.symm) (Prod.mk.inj hEq).2
    rwa [Finset.card_image_of_injOn hinj] at hcard

/-- Helper: moving a single cell `src` to `dst` in `D` relates filtered cardinalities cleanly without `Decidable` mismatches. -/
private lemma filter_card_move {D : Finset (ℕ × ℕ)} {src dst : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hsrc : src ∈ D) (hdst : dst ∉ D) (P : ℕ × ℕ → ℕ → Prop)
    [DecidablePred (fun p => P p (S p))]
    [DecidablePred (fun p => P p (Function.update (Function.update S dst (S src)) src 0 p))] :
    let D' := insert dst (D.erase src)
    let S' := Function.update (Function.update S dst (S src)) src 0
    ((P dst (S src) ↔ P src (S src)) →
      (D'.filter fun p => P p (S' p)).card = (D.filter fun p => P p (S p)).card) ∧
    ((P dst (S src) → P src (S src)) →
      (D'.filter fun p => P p (S' p)).card ≤ (D.filter fun p => P p (S p)).card) ∧
    ((P src (S src) → P dst (S src)) →
      (D.filter fun p => P p (S p)).card ≤ (D'.filter fun p => P p (S' p)).card) ∧
    (P dst (S src) → ¬ P src (S src) →
      (D'.filter fun p => P p (S' p)).card = (D.filter fun p => P p (S p)).card + 1) ∧
    (¬ P dst (S src) → P src (S src) →
      (D'.filter fun p => P p (S' p)).card + 1 = (D.filter fun p => P p (S p)).card) := by
  intro D' S'
  have hne : dst ≠ src := fun e => hdst (e ▸ hsrc)
  have hS'dst : S' dst = S src := by simp [S', hne]
  have hS'other : ∀ p ∈ D.erase src, S' p = S p := by
    intro p hp
    have hps : p ≠ src := (Finset.mem_erase.mp hp).1
    have hpd : p ≠ dst := fun e => hdst (e ▸ (Finset.mem_erase.mp hp).2)
    simp [S', hps, hpd]
  have hsame : ((D.erase src).filter fun p => P p (S' p)) = ((D.erase src).filter fun p => P p (S p)) := by
    apply Finset.ext; intro p
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor <;> rintro ⟨hp, hP⟩ <;> [rw [hS'other p hp] at hP; rw [hS'other p hp]] <;> exact ⟨hp, hP⟩
  have hdnot : dst ∉ D.erase src := fun h => hdst (Finset.mem_erase.mp h).2
  have hD'_pos : P dst (S src) → (D'.filter fun p => P p (S' p)).card = ((D.erase src).filter fun p => P p (S p)).card + 1 := by
    intro hP
    have hP' : P dst (S' dst) := by rwa [hS'dst]
    rw [Finset.filter_insert, if_pos hP', hsame, Finset.card_insert_of_notMem (fun h => hdnot (Finset.mem_filter.mp h).1)]
  have hD'_neg : ¬ P dst (S src) → (D'.filter fun p => P p (S' p)).card = ((D.erase src).filter fun p => P p (S p)).card := by
    intro hP
    have hP' : ¬ P dst (S' dst) := by rwa [hS'dst]
    rw [Finset.filter_insert, if_neg hP', hsame]
  have hD_pos : P src (S src) → (D.filter fun p => P p (S p)).card = ((D.erase src).filter fun p => P p (S p)).card + 1 := by
    intro hP
    have hEqD : D = insert src (D.erase src) := (Finset.insert_erase hsrc).symm
    conv_lhs => rw [hEqD, Finset.filter_insert, if_pos hP]
    rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
  have hD_neg : ¬ P src (S src) → (D.filter fun p => P p (S p)).card = ((D.erase src).filter fun p => P p (S p)).card := by
    intro hP
    have hEqD : D = insert src (D.erase src) := (Finset.insert_erase hsrc).symm
    conv_lhs => rw [hEqD, Finset.filter_insert, if_neg hP]
  refine ⟨fun hiff => ?_, fun himp => ?_, fun himp => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · by_cases h1 : P src (S src)
    · rw [hD'_pos (hiff.mpr h1), hD_pos h1]
    · rw [hD'_neg (fun h => h1 (hiff.mp h)), hD_neg h1]
  · by_cases h1 : P dst (S src)
    · rw [hD'_pos h1, hD_pos (himp h1)]
    · rw [hD'_neg h1]
      by_cases h2 : P src (S src)
      · rw [hD_pos h2]; omega
      · rw [hD_neg h2]
  · by_cases h1 : P src (S src)
    · rw [hD_pos h1, hD'_pos (himp h1)]
    · rw [hD_neg h1]
      by_cases h2 : P dst (S src)
      · rw [hD'_pos h2]; omega
      · rw [hD'_neg h2]
  · rw [hD'_pos h1, hD_neg h2]
  · rw [hD'_neg h1, hD_pos h2]

/-- Atomic `stepIn` preserves `IsLRStd`! -/
private lemma stepIn_preserves_LRStd {a b c : YoungDiagram} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) (hLR : IsLRStd b ((c.cells \ a.cells).erase h) S) :
    IsLRStd b ((c.cells \ a.cells).erase (stepIn c h S).1) (stepIn c h S).2 := by
  obtain ⟨hac, hh, hzero, hlt, hinj, hrow, hcol⟩ := hS
  obtain ⟨hcard, hcolR, hstd, hlat⟩ := hLR
  have hha : h ∉ a := fun hm => (Finset.mem_sdiff.mp hh).2 ((YoungDiagram.mem_cells _).mpr hm)
  have hhc : h ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hh).1
  set D := (c.cells \ a.cells).erase h
  -- Helper for domain equality when moving hole from `h` to `nxt ∈ D`.
  have hD_eq : ∀ (nxt : ℕ × ℕ), nxt ∈ D →
      (c.cells \ a.cells).erase nxt = insert h (D.erase nxt) := by
    intro nxt hnxt
    have hne : nxt ≠ h := (Finset.mem_erase.mp hnxt).1
    ext p
    simp only [D, Finset.mem_insert, Finset.mem_erase]
    by_cases hph : p = h
    · subst hph; simp [hne.symm, hh]
    · simp [hph]
  -- Case 1: Horizontal move east `nxt = (h.1, h.2 + 1)`.
  have h_east : ∀ (hrc : (h.1, h.2 + 1) ∈ c),
      ((h.1 + 1, h.2) ∈ c → S (h.1, h.2 + 1) < S (h.1 + 1, h.2)) →
      let r := (h.1, h.2 + 1)
      let S' := Function.update (Function.update S h (S r)) r 0
      IsLRStd b ((c.cells \ a.cells).erase r) S' := by
    intro hrc hcmp r S'
    have hne_rh : r ≠ h := fun e => by have := (Prod.mk.inj e).2; omega
    have hrD : r ∈ D := Finset.mem_erase.mpr ⟨hne_rh, Finset.mem_sdiff.mpr
      ⟨(YoungDiagram.mem_cells _).mpr hrc,
        fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
    have hhnotD : h ∉ D := Finset.notMem_erase h _
    have hD' : (c.cells \ a.cells).erase r = insert h (D.erase r) := hD_eq r hrD
    have hcard' : ((c.cells \ a.cells).erase r).card = b.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hrD).2, ← Finset.card_erase_of_mem hh]; exact hcard
    have hS'h : S' h = S r := by simp [S', hne_rh.symm]
    have hS'oth : ∀ p ∈ D.erase r, S' p = S p := by
      intro p hp
      have h1 : p ≠ r := (Finset.mem_erase.mp hp).1
      have h2 : p ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [S', h1, h2]
    -- Key fact: no cell `y ∈ D.erase r` in column `h.2` or `h.2 + 1` has `rowOf b (S y) = rowOf b (S r)`!
    have hno_same_col : ∀ y ∈ D.erase r, y.2 = h.2 →
        (y.1 < h.1 → rowOf b (S y) < rowOf b (S r)) ∧
        (h.1 < y.1 → rowOf b (S r) < rowOf b (S y)) := by
      intro y hy hy2
      have hyD : y ∈ D := (Finset.mem_erase.mp hy).2
      have hyc : y ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hyD).2).1
      have hya : y ∉ a := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hyD).2).2 ((YoungDiagram.mem_cells _).mpr hm)
      refine ⟨fun hlt1 => ?_, fun hgt1 => ?_⟩
      · have hyr_D : (y.1, h.2 + 1) ∈ D :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (le_of_lt hlt1) le_rfl hrc),
              fun hm => hya (a.up_left_mem le_rfl (by omega) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have h1 : S y < S (y.1, h.2 + 1) := hrow y hyD _ hyr_D rfl (by omega)
        have h2 : rowOf b (S y) ≤ rowOf b (S (y.1, h.2 + 1)) :=
          rowOf_mono (le_of_lt h1) (by rw [← hcard]; exact hlt _ hyr_D)
        have h3 : rowOf b (S (y.1, h.2 + 1)) < rowOf b (S r) := hcolR _ hyr_D r hrD rfl hlt1
        omega
      · have hdc : (h.1 + 1, h.2) ∈ c := c.up_left_mem hgt1 (by omega) hyc
        have hdD : (h.1 + 1, h.2) ∈ D :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hdc,
              fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have hlt_rd : S r < S (h.1 + 1, h.2) := hcmp hdc
        have hle_r : rowOf b (S r) ≤ rowOf b (S (h.1 + 1, h.2)) :=
          rowOf_mono (le_of_lt hlt_rd) (by rw [← hcard]; exact hlt _ hdD)
        have hne_r : rowOf b (S r) ≠ rowOf b (S (h.1 + 1, h.2)) := by
          intro hEq
          have hbad : S (h.1 + 1, h.2) < S r := (hstd _ hdD r hrD hEq.symm).mpr (by dsimp [r]; omega)
          omega
        have hle_dy : rowOf b (S (h.1 + 1, h.2)) ≤ rowOf b (S y) := by
          rcases eq_or_lt_of_le (show h.1 + 1 ≤ y.1 by omega) with hEq1 | hlt1
          · have hye : y = (h.1 + 1, h.2) := Prod.ext hEq1.symm hy2
            rw [hye]
          · exact le_of_lt (hcolR _ hdD y hyD hy2.symm hlt1)
        omega
    refine ⟨hcard', ?_, ?_, ?_⟩
    · intro x hx y hy hxy2 hxy1
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · omega
      · rw [hS'h, hS'oth y hy']; exact (hno_same_col y hy' hxy2.symm).2 hxy1
      · rw [hS'h, hS'oth x hx']; exact (hno_same_col x hx' hxy2).1 hxy1
      · rw [hS'oth x hx', hS'oth y hy']; exact hcolR x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy2 hxy1
    · intro x hx y hy hEq
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with hxh | hx' <;> rcases hy with hyh | hy'
      · rw [hxh, hyh]; simp
      · rw [hxh, hS'h, hS'oth y hy'] at hEq ⊢
        have hyD : y ∈ D := (Finset.mem_erase.mp hy').2
        have hy_ne2 : y.2 ≠ h.2 := by
          intro h2
          rcases lt_trichotomy y.1 h.1 with h1 | h1 | h1
          · have := (hno_same_col y hy' h2).1 h1; omega
          · exact (Finset.mem_erase.mp hyD).1 (Prod.ext h1 h2)
          · have := (hno_same_col y hy' h2).2 h1; omega
        have hy_ne2' : y.2 ≠ h.2 + 1 := by
          intro h2
          rcases lt_trichotomy y.1 h.1 with h1 | h1 | h1
          · have := hcolR y hyD r hrD h2 h1; omega
          · exact (Finset.mem_erase.mp hy').1 (Prod.ext h1 h2)
          · have := hcolR r hrD y hyD h2.symm h1; omega
        rw [hstd r hrD y hyD hEq]; dsimp [r]; omega
      · rw [hyh, hS'h, hS'oth x hx'] at hEq ⊢
        have hxD : x ∈ D := (Finset.mem_erase.mp hx').2
        have hx_ne2 : x.2 ≠ h.2 := by
          intro h2
          rcases lt_trichotomy x.1 h.1 with h1 | h1 | h1
          · have := (hno_same_col x hx' h2).1 h1; omega
          · exact (Finset.mem_erase.mp hxD).1 (Prod.ext h1 h2)
          · have := (hno_same_col x hx' h2).2 h1; omega
        have hx_ne2' : x.2 ≠ h.2 + 1 := by
          intro h2
          rcases lt_trichotomy x.1 h.1 with h1 | h1 | h1
          · have := hcolR x hxD r hrD h2 h1; omega
          · exact (Finset.mem_erase.mp hx').1 (Prod.ext h1 h2)
          · have := hcolR r hrD x hxD h2.symm h1; omega
        rw [hstd x hxD r hrD hEq]; dsimp [r]; omega
      · rw [hS'oth x hx', hS'oth y hy'] at hEq ⊢
        exact hstd x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hEq
    · intro last i
      by_cases hlast : last = r
      · subst hlast
        have hEq_f : ∀ j, ((c.cells \ a.cells).erase r).filter (fun p => inReadingPrefix p r ∧ rowOf b (S' p) = j) =
            D.filter (fun p => inReadingPrefix p (h.1, h.2 + 2) ∧ rowOf b (S p) = j) := by
          intro j
          apply Finset.ext
          intro p
          rw [hD', Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          simp only [inReadingPrefix]
          by_cases hph : p = h
          · rw [hph]; simp only [r, hhnotD, false_and, iff_false]; omega
          · by_cases hpr : p = r
            · rw [hpr]
              constructor
              · rintro ⟨(h1 | ⟨h1, _⟩), _⟩
                · exact (hne_rh h1).elim
                · exact (h1 rfl).elim
              · rintro ⟨_, hpre, _⟩
                dsimp [r] at hpre; omega
            · have hS'p : p ∈ D → S' p = S p := fun hpD => hS'oth p (Finset.mem_erase.mpr ⟨hpr, hpD⟩)
              constructor
              · rintro ⟨(hEq' | ⟨_, hpD⟩), hpre, hrow'⟩
                · exact (hph hEq').elim
                · rw [hS'p hpD] at hrow'
                  refine ⟨hpD, ?_, hrow'⟩
                  rcases hpre with h1 | ⟨h1, h2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨h1, by
                      have : p.2 ≠ h.2 + 1 := fun e => hpr (Prod.ext h1 e)
                      dsimp [r] at h2; omega⟩
              · rintro ⟨hpD, hpre, hrow'⟩
                refine ⟨Or.inr ⟨hpr, hpD⟩, ?_, by rw [hS'p hpD]; exact hrow'⟩
                rcases hpre with h1 | ⟨h1, h2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨h1, by dsimp [r]; omega⟩
        rw [hEq_f (i + 1), hEq_f i]
        exact hlat (h.1, h.2 + 2) i
      · have hpre_iff : inReadingPrefix h last ↔ inReadingPrefix r last := by
          simp only [inReadingPrefix, r]
          by_cases h1 : h.1 = last.1
          · have h2 : last.2 ≠ h.2 + 1 := fun e => hlast (Prod.ext h1.symm e)
            constructor <;> rintro (hlt1 | ⟨_, hle⟩) <;> [omega; exact Or.inr ⟨h1, by omega⟩; omega; exact Or.inr ⟨h1, by omega⟩]
          · constructor <;> rintro (hlt1 | ⟨heq, _⟩) <;> [exact Or.inl hlt1; exact (h1 heq).elim; exact Or.inl hlt1; exact (h1 heq).elim]
        have hm1 := (filter_card_move (D := D) (src := r) (dst := h) (S := S) hrD hhnotD
          (fun p v => inReadingPrefix p last ∧ rowOf b v = i + 1)).1 (by simp [hpre_iff])
        have hm0 := (filter_card_move (D := D) (src := r) (dst := h) (S := S) hrD hhnotD
          (fun p v => inReadingPrefix p last ∧ rowOf b v = i)).1 (by simp [hpre_iff])
        rw [hD']; dsimp only [S']
        rw [hm1, hm0]
        exact hlat last i
  -- Case 2: Vertical move south `nxt = (h.1 + 1, h.2)`.
  have h_south : ∀ (hdc : (h.1 + 1, h.2) ∈ c),
      ((h.1, h.2 + 1) ∈ c → S (h.1 + 1, h.2) < S (h.1, h.2 + 1)) →
      let d := (h.1 + 1, h.2)
      let S' := Function.update (Function.update S h (S d)) d 0
      IsLRStd b ((c.cells \ a.cells).erase d) S' := by
    intro hdc hcmp d S'
    have hne_dh : d ≠ h := fun e => by have := (Prod.mk.inj e).1; omega
    have hdD : d ∈ D := Finset.mem_erase.mpr ⟨hne_dh, Finset.mem_sdiff.mpr
      ⟨(YoungDiagram.mem_cells _).mpr hdc,
        fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
    have hhnotD : h ∉ D := Finset.notMem_erase h _
    have hD' : (c.cells \ a.cells).erase d = insert h (D.erase d) := hD_eq d hdD
    have hcard' : ((c.cells \ a.cells).erase d).card = b.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hdD).2, ← Finset.card_erase_of_mem hh]; exact hcard
    have hS'h : S' h = S d := by simp [S', hne_dh.symm]
    have hS'oth : ∀ p ∈ D.erase d, S' p = S p := by
      intro p hp
      have h1 : p ≠ d := (Finset.mem_erase.mp hp).1
      have h2 : p ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [S', h1, h2]
    refine ⟨hcard', ?_, ?_, ?_⟩
    · intro x hx y hy hxy2 hxy1
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with hxh | hx' <;> rcases hy with hyh | hy'
      · rw [hxh, hyh] at hxy1; omega
      · rw [hxh, hS'h, hS'oth y hy']
        rw [hxh] at hxy2 hxy1
        have hne_yd : y ≠ d := (Finset.mem_erase.mp hy').1
        have hgt : d.1 < y.1 := by
          have : y.1 ≠ h.1 + 1 := fun e => hne_yd (Prod.ext e hxy2.symm)
          dsimp [d]; omega
        exact hcolR d hdD y (Finset.mem_erase.mp hy').2 hxy2 hgt
      · rw [hyh, hS'h, hS'oth x hx']
        rw [hyh] at hxy2 hxy1
        exact hcolR x (Finset.mem_erase.mp hx').2 d hdD hxy2 (by dsimp [d]; omega)
      · rw [hS'oth x hx', hS'oth y hy']
        exact hcolR x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy2 hxy1
    · intro x hx y hy hEq
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with hxh | hx' <;> rcases hy with hyh | hy'
      · rw [hxh, hyh]; simp
      · rw [hxh, hS'h, hS'oth y hy'] at hEq ⊢
        exact hstd d hdD y (Finset.mem_erase.mp hy').2 hEq
      · rw [hyh, hS'h, hS'oth x hx'] at hEq ⊢
        exact hstd x (Finset.mem_erase.mp hx').2 d hdD hEq
      · rw [hS'oth x hx', hS'oth y hy'] at hEq ⊢
        exact hstd x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hEq
    · intro last i
      have hm1 := filter_card_move (D := D) (src := d) (dst := h) (S := S) hdD hhnotD
        (fun p v => inReadingPrefix p last ∧ rowOf b v = i + 1)
      have hm0 := filter_card_move (D := D) (src := d) (dst := h) (S := S) hdD hhnotD
        (fun p v => inReadingPrefix p last ∧ rowOf b v = i)
      dsimp only at hm1 hm0
      have hl_base := hlat last i
      -- Only case that could tighten is `inReadingPrefix h last`, `¬ inReadingPrefix d last`, and `rowOf b (S d) = i + 1`!
      by_cases hcrit : inReadingPrefix h last ∧ ¬ inReadingPrefix d last ∧ rowOf b (S d) = i + 1
      · obtain ⟨hph, hnpd, hrowd⟩ := hcrit
        have hlast_cases : (last.1 = h.1 ∧ last.2 ≤ h.2) ∨ (last.1 = h.1 + 1 ∧ h.2 < last.2) := by
          simp only [inReadingPrefix, d] at hph hnpd
          omega
        -- Find minimum `j0` such that `(h.1 + 1, j0) ∈ D ∧ rowOf b (S (h.1 + 1, j0)) = i + 1`!
        have hex_j0 : ∃ j, j ≤ h.2 ∧ (h.1 + 1, j) ∈ D ∧ rowOf b (S (h.1 + 1, j)) = i + 1 :=
          ⟨h.2, le_rfl, hdD, hrowd⟩
        let j0 := Nat.find hex_j0
        have hj0_spec := Nat.find_spec hex_j0
        have hj0_le_s : j0 ≤ h.2 := hj0_spec.1
        have hj0_D : (h.1 + 1, j0) ∈ D := hj0_spec.2.1
        have hj0_row : rowOf b (S (h.1 + 1, j0)) = i + 1 := hj0_spec.2.2
        have hj0_min : ∀ j ≤ h.2, (h.1 + 1, j) ∈ D → rowOf b (S (h.1 + 1, j)) = i + 1 → j0 ≤ j :=
          fun j hle h1 h2 => Nat.find_min' hex_j0 ⟨hle, h1, h2⟩
        let last0 := (h.1 + 1, j0)
        have hsub_pre : ∀ p, inReadingPrefix p last → inReadingPrefix p last0 := by
          intro p hp
          simp only [inReadingPrefix, last0] at hp ⊢
          rcases hlast_cases with ⟨hl1, _⟩ | ⟨hl1, hl2⟩ <;> omega
        -- Compare counts at `last` vs `last0`!
        let A1 := D.filter fun p => inReadingPrefix p last ∧ rowOf b (S p) = i + 1
        let B1 := D.filter fun p => inReadingPrefix p last0 ∧ rowOf b (S p) = i + 1
        let A0 := D.filter fun p => inReadingPrefix p last ∧ rowOf b (S p) = i
        let B0 := D.filter fun p => inReadingPrefix p last0 ∧ rowOf b (S p) = i
        have hA1_sub : A1 ⊆ B1 := fun p hp => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨h1, hsub_pre p h2, h3⟩
        have hA0_sub : A0 ⊆ B0 := fun p hp => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨h1, hsub_pre p h2, h3⟩
        -- Lower bound on `(B1 \ A1).card`: all `(h.1 + 1, j)` for `j ∈ [j0, h.2]` lie in `B1 \ A1`!
        have hB1_lb : h.2 + 1 - j0 ≤ (B1 \ A1).card := by
          have hsub : ((Finset.range (h.2 + 1 - j0)).image fun t => (h.1 + 1, j0 + t)) ⊆ B1 \ A1 := by
            intro q hq
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_range] at ht
            have hqD : (h.1 + 1, j0 + t) ∈ D :=
              Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
                Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (by omega) hdc),
                  fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj0_D).2).2
                    ((YoungDiagram.mem_cells _).mpr (a.up_left_mem le_rfl (by omega) ((YoungDiagram.mem_cells _).mp hm)))⟩⟩
            have hq_row : rowOf b (S (h.1 + 1, j0 + t)) = i + 1 := by
              have hle1 : S (h.1 + 1, j0) ≤ S (h.1 + 1, j0 + t) := by
                rcases Nat.eq_zero_or_pos t with rfl | hpos
                · exact le_rfl
                · exact le_of_lt (hrow _ hj0_D _ hqD rfl (by omega))
              have hle2 : S (h.1 + 1, j0 + t) ≤ S d := by
                rcases eq_or_lt_of_le (show j0 + t ≤ h.2 by omega) with hEq | hlt'
                · have : (h.1 + 1, j0 + t) = d := Prod.ext rfl hEq
                  rw [this]
                · exact le_of_lt (hrow _ hqD d hdD rfl hlt')
              have hr1 := rowOf_mono hle1 (by rw [← hcard]; exact hlt _ hqD)
              have hr2 := rowOf_mono hle2 (by rw [← hcard]; exact hlt d hdD)
              omega
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqD, Or.inr ⟨rfl, by dsimp only [last0]; omega⟩, hq_row⟩, ?_⟩
            intro hmem
            have hpre := (Finset.mem_filter.mp hmem).2.1
            simp only [inReadingPrefix] at hpre
            rcases hlast_cases with ⟨hl1, _⟩ | ⟨hl1, hl2⟩ <;> omega
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ (fun _ _ e => by have := (Prod.mk.inj e).2; omega),
            Finset.card_range] at hle
        -- Upper bound on `(B0 \ A0).card`: every `p ∈ B0 \ A0` is `(h.1, j)` with `j0 ≤ j < h.2`!
        have hB0_ub : (B0 \ A0).card ≤ h.2 - j0 := by
          have hsub : B0 \ A0 ⊆ (Finset.range (h.2 - j0)).image (fun t => (h.1, j0 + t)) := by
            intro p hp
            obtain ⟨hpB, hpnotA⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨hpD, hp_pre0, hp_row⟩ := Finset.mem_filter.mp hpB
            have hp_notpre : ¬ inReadingPrefix p last := fun h1 =>
              hpnotA (Finset.mem_filter.mpr ⟨hpD, h1, hp_row⟩)
            have hp_cases : (p.1 = h.1 ∧ p.2 < h.2) ∨ (p.1 = h.1 + 1 ∧ j0 ≤ p.2) := by
              simp only [inReadingPrefix, last0] at hp_pre0 hp_notpre
              rcases hlast_cases with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;> omega
            rcases hp_cases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · -- `p = (h.1, p.2)` with `p.2 < h.2` and `rowOf b (S p) = i`: must have `j0 ≤ p.2`!
              have hpb_D : (h.1 + 1, p.2) ∈ D :=
                Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
                  Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (le_of_lt hp2) hdc),
                    fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpD).2).2
                      ((YoungDiagram.mem_cells _).mpr (a.up_left_mem (by omega) le_rfl ((YoungDiagram.mem_cells _).mp hm)))⟩⟩
              have hr1 : rowOf b (S p) < rowOf b (S (h.1 + 1, p.2)) := hcolR p hpD _ hpb_D rfl (by omega)
              have hr2 : rowOf b (S (h.1 + 1, p.2)) ≤ rowOf b (S d) :=
                rowOf_mono (le_of_lt (hrow _ hpb_D d hdD rfl hp2)) (by rw [← hcard]; exact hlt d hdD)
              have hge : j0 ≤ p.2 := hj0_min p.2 (le_of_lt hp2) hpb_D (by omega)
              exact Finset.mem_image.mpr ⟨p.2 - j0, Finset.mem_range.mpr (by omega),
                Prod.ext hp1.symm (by omega)⟩
            · -- `p = (h.1 + 1, p.2)` with `j0 ≤ p.2`: impossible to have `rowOf b (S p) = i`!
              exfalso
              rcases le_or_gt p.2 h.2 with hle | hgt
              · have hleS : S (h.1 + 1, j0) ≤ S p := by
                  rcases eq_or_lt_of_le hp2 with hEq | hlt'
                  · have : p = (h.1 + 1, j0) := Prod.ext hp1 hEq.symm
                    rw [this]
                  · exact le_of_lt (hrow _ hj0_D p hpD hp1.symm hlt')
                have := rowOf_mono hleS (by rw [← hcard]; exact hlt p hpD)
                omega
              · have hpc : p ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpD).2).1
                have hrc : (h.1, h.2 + 1) ∈ c := c.up_left_mem (by omega) hgt hpc
                have hr_D : (h.1, h.2 + 1) ∈ D :=
                  Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
                    Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hrc,
                      fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
                have hup_D : (h.1, p.2) ∈ D :=
                  Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
                    Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (by omega) le_rfl hpc),
                      fun hm => hha (a.up_left_mem le_rfl (by omega) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
                have h1 : S d < S (h.1, h.2 + 1) := hcmp hrc
                have h2 : S (h.1, h.2 + 1) ≤ S (h.1, p.2) := by
                  rcases eq_or_lt_of_le (show h.2 + 1 ≤ p.2 by omega) with hEq | hlt'
                  · rw [hEq]
                  · exact le_of_lt (hrow _ hr_D _ hup_D rfl hlt')
                have h3 : rowOf b (S d) ≤ rowOf b (S (h.1, p.2)) :=
                  rowOf_mono (le_of_lt (lt_of_lt_of_le h1 h2)) (by rw [← hcard]; exact hlt _ hup_D)
                have h4 : rowOf b (S (h.1, p.2)) < rowOf b (S p) := hcolR _ hup_D p hpD rfl (by omega)
                omega
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ (fun _ _ e => by have := (Prod.mk.inj e).2; omega),
            Finset.card_range] at hle
        have hlat0 : B1.card ≤ B0.card := hlat last0 i
        have hB1_eq : B1.card = A1.card + (B1 \ A1).card := by
          have := Finset.card_sdiff_add_card_eq_card hA1_sub; omega
        have hB0_eq : B0.card = A0.card + (B0 \ A0).card := by
          have := Finset.card_sdiff_add_card_eq_card hA0_sub; omega
        have hstrict : A1.card + 1 ≤ A0.card := by omega
        have hc1 := hm1.2.2.2.1 ⟨hph, hrowd⟩ (fun hm => hnpd hm.1)
        have hc0 := hm0.1 ⟨fun hm => by omega, fun hm => by omega⟩
        rw [hD']; dsimp only [S']
        rw [hc1, hc0]
        exact hstrict
      · -- Not the critical case: `card1' ≤ card1 ≤ card0 ≤ card0'`!
        have himp : inReadingPrefix d last → inReadingPrefix h last := by
          simp only [inReadingPrefix, d]; omega
        have hc1 := hm1.2.1 (fun ⟨h1, h3⟩ => ⟨by by_contra h2; exact hcrit ⟨h1, h2, h3⟩, h3⟩)
        have hc0 := hm0.2.2.1 (fun ⟨h2, h4⟩ => ⟨himp h2, h4⟩)
        rw [hD']; dsimp only [S']
        exact le_trans (le_trans hc1 hl_base) hc0
  -- Dispatch all 4 branches of `stepIn`!
  dsimp only [stepIn]
  by_cases hd : (h.1 + 1, h.2) ∈ c <;> by_cases hr : (h.1, h.2 + 1) ∈ c
  · rw [if_pos ⟨hd, hr⟩]
    by_cases hlt' : S (h.1 + 1, h.2) < S (h.1, h.2 + 1)
    · rw [if_pos hlt']; exact h_south hd (fun _ => hlt')
    · rw [if_neg hlt']
      have hne : S (h.1, h.2 + 1) ≠ S (h.1 + 1, h.2) := by
        intro hEq
        have hdD : (h.1 + 1, h.2) ∈ D := Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
          Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hd,
            fun hm => hha (a.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have hrD : (h.1, h.2 + 1) ∈ D := Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; omega,
          Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hr,
            fun hm => hha (a.up_left_mem le_rfl (Nat.le_succ _) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have := hinj _ hrD _ hdD hEq
        have := (Prod.mk.inj this).1; omega
      exact h_east hr (fun _ => by omega)
  · rw [if_neg (by tauto), if_pos hd]; exact h_south hd (fun h' => (hr h').elim)
  · rw [if_neg (by tauto), if_neg hd, if_pos hr]; exact h_east hr (fun h' => (hd h').elim)
  · rw [if_neg (by tauto), if_neg hd, if_neg hr]; exact ⟨hcard, hcolR, hstd, hlat⟩

/-- Atomic `stepOut` preserves `IsLRStd`! -/
private lemma stepOut_preserves_LRStd {a b c : YoungDiagram} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT a c z Q) (hLR : IsLRStd b ((c.cells \ a.cells).erase z) Q) :
    IsLRStd b ((c.cells \ a.cells).erase (stepOut a z Q).1) (stepOut a z Q).2 := by
  obtain ⟨hac, hz, hzero, hlt, hinj, hrow, hcol⟩ := hQ
  obtain ⟨hcard, hcolR, hstd, hlat⟩ := hLR
  have hzc : z ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hz).1
  have hza : z ∉ a := fun hm => (Finset.mem_sdiff.mp hz).2 ((YoungDiagram.mem_cells _).mpr hm)
  set D := (c.cells \ a.cells).erase z
  have hD_eq : ∀ (nxt : ℕ × ℕ), nxt ∈ D →
      (c.cells \ a.cells).erase nxt = insert z (D.erase nxt) := by
    intro nxt hnxt
    have hne : nxt ≠ z := (Finset.mem_erase.mp hnxt).1
    ext p
    simp only [D, Finset.mem_insert, Finset.mem_erase]
    by_cases hpz : p = z
    · subst hpz; simp [hne.symm, hz]
    · simp [hpz]
  -- Case 1: Horizontal move west `nxt = (z.1, z.2 - 1)` moves east into `z`.
  have h_west : ∀ (hz2 : 0 < z.2) (hla : (z.1, z.2 - 1) ∉ a),
      (0 < z.1 → (z.1 - 1, z.2) ∉ a → Q (z.1 - 1, z.2) < Q (z.1, z.2 - 1)) →
      let l := (z.1, z.2 - 1)
      let Q' := Function.update (Function.update Q z (Q l)) l 0
      IsLRStd b ((c.cells \ a.cells).erase l) Q' := by
    intro hz2 hla hcmp l Q'
    have hne_lz : l ≠ z := fun e => by have := (Prod.mk.inj e).2; omega
    have hlD : l ∈ D := Finset.mem_erase.mpr ⟨hne_lz, Finset.mem_sdiff.mpr
      ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (Nat.sub_le _ _) hzc),
        fun hm => hla ((YoungDiagram.mem_cells _).mp hm)⟩⟩
    have hznotD : z ∉ D := Finset.notMem_erase z _
    have hD' : (c.cells \ a.cells).erase l = insert z (D.erase l) := hD_eq l hlD
    have hcard' : ((c.cells \ a.cells).erase l).card = b.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hlD).2, ← Finset.card_erase_of_mem hz]; exact hcard
    have hQ'z : Q' z = Q l := by simp [Q', hne_lz.symm]
    have hQ'oth : ∀ p ∈ D.erase l, Q' p = Q p := by
      intro p hp
      have h1 : p ≠ l := (Finset.mem_erase.mp hp).1
      have h2 : p ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [Q', h1, h2]
    have hno_same_col : ∀ y ∈ D.erase l, y.2 = z.2 →
        (y.1 < z.1 → rowOf b (Q y) < rowOf b (Q l)) ∧
        (z.1 < y.1 → rowOf b (Q l) < rowOf b (Q y)) := by
      intro y hy hy2
      have hyD : y ∈ D := (Finset.mem_erase.mp hy).2
      have hyc : y ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hyD).2).1
      have hya : y ∉ a := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hyD).2).2 ((YoungDiagram.mem_cells _).mpr hm)
      refine ⟨fun hlt1 => ?_, fun hgt1 => ?_⟩
      · have hz1 : 0 < z.1 := by omega
        have hua : (z.1 - 1, z.2) ∉ a := fun hm => hya (a.up_left_mem (by omega) (by omega) hm)
        have huD : (z.1 - 1, z.2) ∈ D :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (Nat.sub_le _ _) le_rfl hzc),
              fun hm => hua ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hlt_ul : Q (z.1 - 1, z.2) < Q l := hcmp hz1 hua
        have hle_u : rowOf b (Q (z.1 - 1, z.2)) ≤ rowOf b (Q l) :=
          rowOf_mono (le_of_lt hlt_ul) (by rw [← hcard]; exact hlt l hlD)
        have hne_u : rowOf b (Q (z.1 - 1, z.2)) ≠ rowOf b (Q l) := by
          intro hEq
          have hbad : Q l < Q (z.1 - 1, z.2) := (hstd l hlD _ huD hEq.symm).mpr (by dsimp [l]; omega)
          omega
        have hle_yu : rowOf b (Q y) ≤ rowOf b (Q (z.1 - 1, z.2)) := by
          rcases eq_or_lt_of_le (show y.1 ≤ z.1 - 1 by omega) with hEq1 | hlt1'
          · have hye : y = (z.1 - 1, z.2) := Prod.ext hEq1 hy2
            rw [hye]
          · exact le_of_lt (hcolR y hyD _ huD hy2 hlt1')
        omega
      · have hyl_D : (y.1, z.2 - 1) ∈ D :=
          Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (by omega) hyc),
              fun hm => hla (a.up_left_mem (le_of_lt hgt1) le_rfl ((YoungDiagram.mem_cells _).mp hm))⟩⟩
        have h1 : rowOf b (Q l) < rowOf b (Q (y.1, z.2 - 1)) := hcolR l hlD _ hyl_D rfl hgt1
        have h2 : rowOf b (Q (y.1, z.2 - 1)) ≤ rowOf b (Q y) :=
          rowOf_mono (le_of_lt (hrow _ hyl_D y hyD rfl (by omega))) (by rw [← hcard]; exact hlt y hyD)
        omega
    refine ⟨hcard', ?_, ?_, ?_⟩
    · intro x hx y hy hxy2 hxy1
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · omega
      · rw [hQ'z, hQ'oth y hy']; exact (hno_same_col y hy' hxy2.symm).2 hxy1
      · rw [hQ'z, hQ'oth x hx']; exact (hno_same_col x hx' hxy2).1 hxy1
      · rw [hQ'oth x hx', hQ'oth y hy']; exact hcolR x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy2 hxy1
    · intro x hx y hy hEq
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with hxz | hx' <;> rcases hy with hyz | hy'
      · rw [hxz, hyz]; simp
      · rw [hxz, hQ'z, hQ'oth y hy'] at hEq ⊢
        have hyD : y ∈ D := (Finset.mem_erase.mp hy').2
        have hy_ne2 : y.2 ≠ z.2 := by
          intro h2
          rcases lt_trichotomy y.1 z.1 with h1 | h1 | h1
          · have := (hno_same_col y hy' h2).1 h1; omega
          · exact (Finset.mem_erase.mp hyD).1 (Prod.ext h1 h2)
          · have := (hno_same_col y hy' h2).2 h1; omega
        have hy_ne2' : y.2 ≠ z.2 - 1 := by
          intro h2
          rcases lt_trichotomy y.1 z.1 with h1 | h1 | h1
          · have := hcolR y hyD l hlD h2 h1; omega
          · exact (Finset.mem_erase.mp hy').1 (Prod.ext h1 h2)
          · have := hcolR l hlD y hyD h2.symm h1; omega
        rw [hstd l hlD y hyD hEq]; dsimp [l]; omega
      · rw [hyz, hQ'z, hQ'oth x hx'] at hEq ⊢
        have hxD : x ∈ D := (Finset.mem_erase.mp hx').2
        have hx_ne2 : x.2 ≠ z.2 := by
          intro h2
          rcases lt_trichotomy x.1 z.1 with h1 | h1 | h1
          · have := (hno_same_col x hx' h2).1 h1; omega
          · exact (Finset.mem_erase.mp hxD).1 (Prod.ext h1 h2)
          · have := (hno_same_col x hx' h2).2 h1; omega
        have hx_ne2' : x.2 ≠ z.2 - 1 := by
          intro h2
          rcases lt_trichotomy x.1 z.1 with h1 | h1 | h1
          · have := hcolR x hxD l hlD h2 h1; omega
          · exact (Finset.mem_erase.mp hx').1 (Prod.ext h1 h2)
          · have := hcolR l hlD x hxD h2.symm h1; omega
        rw [hstd x hxD l hlD hEq]; dsimp [l]; omega
      · rw [hQ'oth x hx', hQ'oth y hy'] at hEq ⊢
        exact hstd x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hEq
    · intro last i
      by_cases hlast : last = z
      · rw [hlast]
        have hEq_f : ∀ j, (((c.cells \ a.cells).erase l).filter fun p => inReadingPrefix p z ∧ rowOf b (Q' p) = j).card =
            (D.filter fun p => inReadingPrefix p l ∧ rowOf b (Q p) = j).card := by
          intro j
          have hm := filter_card_move (D := D) (src := l) (dst := z) (S := Q) hlD hznotD
            (fun p v => inReadingPrefix p z ∧ rowOf b v = j)
          dsimp only at hm
          have hnot_lz : ¬ inReadingPrefix l z := by simp only [inReadingPrefix, l]; omega
          have hdiff : (D.filter fun p => inReadingPrefix p l ∧ rowOf b (Q p) = j) =
              if rowOf b (Q l) = j then insert l (D.filter fun p => inReadingPrefix p z ∧ rowOf b (Q p) = j)
              else (D.filter fun p => inReadingPrefix p z ∧ rowOf b (Q p) = j) := by
            split_ifs with hrow_l
            · apply Finset.ext; intro p
              rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
              simp only [inReadingPrefix]
              by_cases hpl : p = l
              · rw [hpl]; simp [hlD, hrow_l]
              · simp only [hpl, false_or]
                constructor <;> rintro ⟨hpD, hpre, hrow'⟩
                · refine ⟨hpD, ?_, hrow'⟩
                  rcases hpre with h1' | ⟨h1', h2'⟩
                  · exact Or.inl h1'
                  · exact Or.inr ⟨h1', by
                      have : p.2 ≠ z.2 - 1 := fun e => hpl (Prod.ext h1' e)
                      dsimp [l] at h2'; omega⟩
                · refine ⟨hpD, ?_, hrow'⟩
                  rcases hpre with h1' | ⟨h1', h2'⟩
                  · exact Or.inl h1'
                  · exact Or.inr ⟨h1', by dsimp [l]; omega⟩
            · apply Finset.ext; intro p
              rw [Finset.mem_filter, Finset.mem_filter]
              simp only [inReadingPrefix]
              constructor <;> rintro ⟨hpD, hpre, hrow'⟩
              · have hpl : p ≠ l := fun e => hrow_l (e ▸ hrow')
                refine ⟨hpD, ?_, hrow'⟩
                rcases hpre with h1' | ⟨h1', h2'⟩
                · exact Or.inl h1'
                · exact Or.inr ⟨h1', by
                    have : p.2 ≠ z.2 - 1 := fun e => hpl (Prod.ext h1' e)
                    dsimp [l] at h2'; omega⟩
              · refine ⟨hpD, ?_, hrow'⟩
                rcases hpre with h1' | ⟨h1', h2'⟩
                · exact Or.inl h1'
                · exact Or.inr ⟨h1', by dsimp [l]; omega⟩
          rw [hD', hdiff]; dsimp only [Q']
          split_ifs with hrow_l
          · have hnot : l ∉ D.filter (fun p => inReadingPrefix p z ∧ rowOf b (Q p) = j) := fun hm' =>
              hnot_lz (Finset.mem_filter.mp hm').2.1
            rw [Finset.card_insert_of_notMem hnot]
            exact hm.2.2.2.1 ⟨Or.inr ⟨rfl, le_rfl⟩, hrow_l⟩ (fun h => hnot_lz h.1)
          · exact hm.1 ⟨fun h => (hrow_l h.2).elim, fun h => (hrow_l h.2).elim⟩
        rw [hEq_f (i + 1), hEq_f i]
        exact hlat l i
      · have hpre_iff : inReadingPrefix z last ↔ inReadingPrefix l last := by
          simp only [inReadingPrefix, l]
          by_cases h1 : z.1 = last.1
          · have h2 : last.2 ≠ z.2 := fun e => hlast (Prod.ext h1.symm e)
            constructor <;> rintro (hlt1 | ⟨_, hle⟩) <;> [omega; exact Or.inr ⟨h1, by omega⟩; omega; exact Or.inr ⟨h1, by omega⟩]
          · constructor <;> rintro (hlt1 | ⟨heq, _⟩) <;> [exact Or.inl hlt1; exact (h1 heq).elim; exact Or.inl hlt1; exact (h1 heq).elim]
        have hm1 := (filter_card_move (D := D) (src := l) (dst := z) (S := Q) hlD hznotD
          (fun p v => inReadingPrefix p last ∧ rowOf b v = i + 1)).1 (by simp [hpre_iff])
        have hm0 := (filter_card_move (D := D) (src := l) (dst := z) (S := Q) hlD hznotD
          (fun p v => inReadingPrefix p last ∧ rowOf b v = i)).1 (by simp [hpre_iff])
        rw [hD']; dsimp only [Q']
        rw [hm1, hm0]
        exact hlat last i
  -- Case 2: Vertical move north `nxt = (z.1 - 1, z.2)` moves south into `z`.
  have h_north : ∀ (hz1 : 0 < z.1) (hua : (z.1 - 1, z.2) ∉ a),
      let u := (z.1 - 1, z.2)
      let Q' := Function.update (Function.update Q z (Q u)) u 0
      IsLRStd b ((c.cells \ a.cells).erase u) Q' := by
    intro hz1 hua u Q'
    have hne_uz : u ≠ z := fun e => by have := (Prod.mk.inj e).1; omega
    have huD : u ∈ D := Finset.mem_erase.mpr ⟨hne_uz, Finset.mem_sdiff.mpr
      ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (Nat.sub_le _ _) le_rfl hzc),
        fun hm => hua ((YoungDiagram.mem_cells _).mp hm)⟩⟩
    have hznotD : z ∉ D := Finset.notMem_erase z _
    have hD' : (c.cells \ a.cells).erase u = insert z (D.erase u) := hD_eq u huD
    have hcard' : ((c.cells \ a.cells).erase u).card = b.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mp huD).2, ← Finset.card_erase_of_mem hz]; exact hcard
    have hQ'z : Q' z = Q u := by simp [Q', hne_uz.symm]
    have hQ'oth : ∀ p ∈ D.erase u, Q' p = Q p := by
      intro p hp
      have h1 : p ≠ u := (Finset.mem_erase.mp hp).1
      have h2 : p ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [Q', h1, h2]
    refine ⟨hcard', ?_, ?_, ?_⟩
    · intro x hx y hy hxy2 hxy1
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with hxz | hx' <;> rcases hy with hyz | hy'
      · rw [hxz, hyz] at hxy1; omega
      · rw [hxz, hQ'z, hQ'oth y hy']
        rw [hxz] at hxy2 hxy1
        exact hcolR u huD y (Finset.mem_erase.mp hy').2 hxy2 (by dsimp [u]; omega)
      · rw [hyz, hQ'z, hQ'oth x hx']
        rw [hyz] at hxy2 hxy1
        have hne_xu : x ≠ u := (Finset.mem_erase.mp hx').1
        have hlt1 : x.1 < u.1 := by
          have : x.1 ≠ z.1 - 1 := fun e => hne_xu (Prod.ext e hxy2)
          dsimp [u]; omega
        exact hcolR x (Finset.mem_erase.mp hx').2 u huD hxy2 hlt1
      · rw [hQ'oth x hx', hQ'oth y hy']
        exact hcolR x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy2 hxy1
    · intro x hx y hy hEq
      rw [hD', Finset.mem_insert] at hx hy
      rcases hx with hxz | hx' <;> rcases hy with hyz | hy'
      · rw [hxz, hyz]; simp
      · rw [hxz, hQ'z, hQ'oth y hy'] at hEq ⊢
        exact hstd u huD y (Finset.mem_erase.mp hy').2 hEq
      · rw [hyz, hQ'z, hQ'oth x hx'] at hEq ⊢
        exact hstd x (Finset.mem_erase.mp hx').2 u huD hEq
      · rw [hQ'oth x hx', hQ'oth y hy'] at hEq ⊢
        exact hstd x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hEq
    · intro last i
      have hm1 := filter_card_move (D := D) (src := u) (dst := z) (S := Q) huD hznotD
        (fun p v => inReadingPrefix p last ∧ rowOf b v = i + 1)
      have hm0 := filter_card_move (D := D) (src := u) (dst := z) (S := Q) huD hznotD
        (fun p v => inReadingPrefix p last ∧ rowOf b v = i)
      dsimp only at hm1 hm0
      have hl_base := hlat last i
      -- Only case that could tighten is `inReadingPrefix u last`, `¬ inReadingPrefix z last`, and `rowOf b (Q u) = i`!
      by_cases hcrit : inReadingPrefix u last ∧ ¬ inReadingPrefix z last ∧ rowOf b (Q u) = i
      · obtain ⟨hpu, hnpz, hrowu⟩ := hcrit
        have hlast_cases : (last.1 = z.1 - 1 ∧ last.2 ≤ z.2) ∨ (last.1 = z.1 ∧ z.2 < last.2) := by
          simp only [inReadingPrefix, u] at hpu hnpz
          omega
        -- Find maximum `j1` such that `(z.1 - 1, j1) ∈ D ∧ rowOf b (Q (z.1 - 1, j1)) = i`!
        let M := c.rowLen (z.1 - 1)
        have hu_lt_row : z.2 < M :=
          YoungDiagram.mem_iff_lt_rowLen.mp (c.up_left_mem (Nat.sub_le _ _) le_rfl hzc)
        have hex_t0 : ∃ t, t ≤ M ∧ (z.1 - 1, M - t) ∈ D ∧ rowOf b (Q (z.1 - 1, M - t)) = i :=
          ⟨M - z.2, Nat.sub_le M z.2, by rwa [Nat.sub_sub_self (le_of_lt hu_lt_row)],
            by rwa [Nat.sub_sub_self (le_of_lt hu_lt_row)]⟩
        let t0 := Nat.find hex_t0
        have ht0_spec := Nat.find_spec hex_t0
        let j1 := M - t0
        have hj1_D : (z.1 - 1, j1) ∈ D := ht0_spec.2.1
        have hj1_c : (z.1 - 1, j1) ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj1_D).2).1
        have hj1_row : rowOf b (Q (z.1 - 1, j1)) = i := ht0_spec.2.2
        have hj1_max : ∀ j, (z.1 - 1, j) ∈ D → rowOf b (Q (z.1 - 1, j)) = i → j ≤ j1 := fun j h1 h2 => by
          have hjc : j < M :=
            YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp h1).2).1)
          have hle_t : t0 ≤ M - j := Nat.find_min' hex_t0
            ⟨Nat.sub_le M j, by rwa [Nat.sub_sub_self (le_of_lt hjc)], by rwa [Nat.sub_sub_self (le_of_lt hjc)]⟩
          dsimp [j1]; omega
        have hs_le_j1 : z.2 ≤ j1 := hj1_max z.2 huD hrowu
        let last1 := (z.1 - 1, j1 + 1)
        have hsub_pre : ∀ p, inReadingPrefix p last1 → inReadingPrefix p last := by
          intro p hp
          simp only [inReadingPrefix, last1] at hp ⊢
          rcases hlast_cases with ⟨hl1, hl2⟩ | ⟨hl1, _⟩ <;> omega
        let A1 := D.filter fun p => inReadingPrefix p last1 ∧ rowOf b (Q p) = i + 1
        let B1 := D.filter fun p => inReadingPrefix p last ∧ rowOf b (Q p) = i + 1
        let A0 := D.filter fun p => inReadingPrefix p last1 ∧ rowOf b (Q p) = i
        let B0 := D.filter fun p => inReadingPrefix p last ∧ rowOf b (Q p) = i
        have hA1_sub : A1 ⊆ B1 := fun p hp => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨h1, hsub_pre p h2, h3⟩
        have hA0_sub : A0 ⊆ B0 := fun p hp => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨h1, hsub_pre p h2, h3⟩
        -- Lower bound on `(B0 \ A0).card`: all `(z.1 - 1, j)` for `j ∈ [z.2, j1]` lie in `B0 \ A0`!
        have hB0_lb : j1 + 1 - z.2 ≤ (B0 \ A0).card := by
          have hsub : ((Finset.range (j1 + 1 - z.2)).image fun t => (z.1 - 1, z.2 + t)) ⊆ B0 \ A0 := by
            intro q hq
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_range] at ht
            have hqD : (z.1 - 1, z.2 + t) ∈ D :=
              Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
                Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (by omega) hj1_c),
                  fun hm => hua (a.up_left_mem le_rfl (by omega) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
            have hq_row : rowOf b (Q (z.1 - 1, z.2 + t)) = i := by
              have hle1 : Q u ≤ Q (z.1 - 1, z.2 + t) := by
                rcases Nat.eq_zero_or_pos t with rfl | hpos
                · exact le_rfl
                · exact le_of_lt (hrow u huD _ hqD rfl (by dsimp [u]; omega))
              have hle2 : Q (z.1 - 1, z.2 + t) ≤ Q (z.1 - 1, j1) := by
                rcases eq_or_lt_of_le (show z.2 + t ≤ j1 by omega) with hEq | hlt'
                · rw [hEq]
                · exact le_of_lt (hrow _ hqD _ hj1_D rfl hlt')
              have hr1 := rowOf_mono hle1 (by rw [← hcard]; exact hlt _ hqD)
              have hr2 := rowOf_mono hle2 (by rw [← hcard]; exact hlt _ hj1_D)
              omega
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqD, ?_, hq_row⟩, ?_⟩
            · rcases hlast_cases with ⟨hl1, hl2⟩ | ⟨hl1, _⟩
              · exact Or.inr ⟨hl1.symm, by omega⟩
              · exact Or.inl (by omega)
            · intro hmem
              have hpre := (Finset.mem_filter.mp hmem).2.1
              simp only [inReadingPrefix, last1] at hpre; omega
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ (fun _ _ e => by have := (Prod.mk.inj e).2; omega),
            Finset.card_range] at hle
        -- Upper bound on `(B1 \ A1).card`: every `p ∈ B1 \ A1` is `(z.1, j)` with `z.2 < j ≤ j1`!
        have hB1_ub : (B1 \ A1).card ≤ j1 - z.2 := by
          have hsub : B1 \ A1 ⊆ (Finset.range (j1 - z.2)).image (fun t => (z.1, z.2 + 1 + t)) := by
            intro p hp
            obtain ⟨hpB, hpnotA⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨hpD, hp_pre, hp_row⟩ := Finset.mem_filter.mp hpB
            have hp_notpre1 : ¬ inReadingPrefix p last1 := fun h1 =>
              hpnotA (Finset.mem_filter.mpr ⟨hpD, h1, hp_row⟩)
            have hp_cases : (p.1 = z.1 - 1 ∧ p.2 ≤ j1) ∨ (p.1 = z.1 ∧ z.2 < p.2) := by
              simp only [inReadingPrefix, last1] at hp_pre hp_notpre1
              rcases hlast_cases with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;> omega
            rcases hp_cases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · -- `p = (z.1 - 1, p.2)` with `p.2 ≤ j1`: impossible to have `rowOf b (Q p) = i + 1`!
              exfalso
              have hleQ : Q p ≤ Q (z.1 - 1, j1) := by
                rcases eq_or_lt_of_le hp2 with hEq | hlt'
                · have : p = (z.1 - 1, j1) := Prod.ext hp1 hEq
                  rw [this]
                · exact le_of_lt (hrow p hpD _ hj1_D hp1 hlt')
              have := rowOf_mono hleQ (by rw [← hcard]; exact hlt _ hj1_D)
              omega
            · -- `p = (z.1, p.2)` with `z.2 < p.2` and `rowOf b (Q p) = i + 1`: must have `p.2 ≤ j1`!
              have hpc : p ∈ c := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpD).2).1
              have hup_D : (z.1 - 1, p.2) ∈ D :=
                Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; omega,
                  Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (by omega) le_rfl hpc),
                    fun hm => hua (a.up_left_mem le_rfl (le_of_lt hp2) ((YoungDiagram.mem_cells _).mp hm))⟩⟩
              have hr1 : rowOf b (Q u) ≤ rowOf b (Q (z.1 - 1, p.2)) :=
                rowOf_mono (le_of_lt (hrow u huD _ hup_D rfl hp2)) (by rw [← hcard]; exact hlt _ hup_D)
              have hr2 : rowOf b (Q (z.1 - 1, p.2)) < rowOf b (Q p) := hcolR _ hup_D p hpD rfl (by omega)
              have hle : p.2 ≤ j1 := hj1_max p.2 hup_D (by omega)
              exact Finset.mem_image.mpr ⟨p.2 - (z.2 + 1), Finset.mem_range.mpr (by omega),
                Prod.ext hp1.symm (by omega)⟩
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ (fun _ _ e => by have := (Prod.mk.inj e).2; omega),
            Finset.card_range] at hle
        have hlat1 : A1.card ≤ A0.card := hlat last1 i
        have hB1_eq : B1.card = A1.card + (B1 \ A1).card := by
          have := Finset.card_sdiff_add_card_eq_card hA1_sub; omega
        have hB0_eq : B0.card = A0.card + (B0 \ A0).card := by
          have := Finset.card_sdiff_add_card_eq_card hA0_sub; omega
        have hstrict : B1.card + 1 ≤ B0.card := by omega
        have hc1 := hm1.1 ⟨fun hm => by omega, fun hm => by omega⟩
        have hc0 := hm0.2.2.2.2 (fun hm => hnpz hm.1) ⟨hpu, hrowu⟩
        rw [hD']; dsimp only [Q']
        rw [hc1]
        change B1.card ≤ _
        change _ + 1 = B0.card at hc0
        omega
      · -- Not the critical case: `card1' ≤ card1 ≤ card0 ≤ card0'`!
        have himp : inReadingPrefix z last → inReadingPrefix u last := by
          simp only [inReadingPrefix, u]; omega
        have hc1 := hm1.2.1 (fun ⟨h1, h3⟩ => ⟨himp h1, h3⟩)
        have hc0 := hm0.2.2.1 (fun ⟨h2, h4⟩ => ⟨by by_contra h1; exact hcrit ⟨h2, h1, h4⟩, h4⟩)
        rw [hD']; dsimp only [Q']
        exact le_trans (le_trans hc1 hl_base) hc0
  -- Dispatch all 4 branches of `stepOut`!
  dsimp only [stepOut]
  by_cases hu : 0 < z.1 ∧ (z.1 - 1, z.2) ∉ a <;> by_cases hl : 0 < z.2 ∧ (z.1, z.2 - 1) ∉ a
  · rw [if_pos ⟨hu, hl⟩]
    by_cases hlt' : Q (z.1, z.2 - 1) < Q (z.1 - 1, z.2)
    · rw [if_pos hlt']; exact h_north hu.1 hu.2
    · rw [if_neg hlt']
      have hne : Q (z.1 - 1, z.2) ≠ Q (z.1, z.2 - 1) := by
        intro hEq
        have huD : (z.1 - 1, z.2) ∈ D := Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).1; have := hu.1; omega,
          Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem (Nat.sub_le _ _) le_rfl hzc),
            fun hm => hu.2 ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have hlD : (z.1, z.2 - 1) ∈ D := Finset.mem_erase.mpr ⟨fun e => by have := (Prod.mk.inj e).2; have := hl.1; omega,
          Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (c.up_left_mem le_rfl (Nat.sub_le _ _) hzc),
            fun hm => hl.2 ((YoungDiagram.mem_cells _).mp hm)⟩⟩
        have := hinj _ huD _ hlD hEq
        have := (Prod.mk.inj this).1; have := hu.1; omega
      exact h_west hl.1 hl.2 (fun _ _ => by omega)
  · rw [if_neg (by tauto), if_pos hu]; exact h_north hu.1 hu.2
  · rw [if_neg (by tauto), if_neg hu, if_pos hl]; exact h_west hl.1 hl.2 (fun h1 h2 => (hu ⟨h1, h2⟩).elim)
  · rw [if_neg (by tauto), if_neg hu, if_neg hl]; exact ⟨hcard, hcolR, hstd, hlat⟩

private lemma slideInAux_preserves_LRStd {a b c : YoungDiagram} {fuel : ℕ} {h : ℕ × ℕ} {S : ℕ × ℕ → ℕ}
    (hS : IsHoledSYT a c h S) (hLR : IsLRStd b ((c.cells \ a.cells).erase h) S) :
    IsLRStd b ((c.cells \ a.cells).erase (slideInAux c fuel h S).1) (slideInAux c fuel h S).2 := by
  induction fuel generalizing h S with
  | zero => exact hLR
  | succ fuel ih =>
    simp only [slideInAux]
    by_cases hnotC : (h.1 + 1, h.2) ∈ c ∨ (h.1, h.2 + 1) ∈ c
    · rw [if_pos hnotC]
      exact ih (stepIn_isHoledSYT hS) (stepIn_preserves_LRStd hS hLR)
    · rw [if_neg hnotC]; exact hLR

private lemma slideOutAux_preserves_LRStd {a b c : YoungDiagram} {fuel : ℕ} {z : ℕ × ℕ} {Q : ℕ × ℕ → ℕ}
    (hQ : IsHoledSYT a c z Q) (hLR : IsLRStd b ((c.cells \ a.cells).erase z) Q) :
    IsLRStd b ((c.cells \ a.cells).erase (slideOutAux a fuel z Q).1) (slideOutAux a fuel z Q).2 := by
  induction fuel generalizing z Q with
  | zero => exact hLR
  | succ fuel ih =>
    simp only [slideOutAux]
    by_cases hnotA : (0 < z.1 ∧ (z.1 - 1, z.2) ∉ a) ∨ (0 < z.2 ∧ (z.1, z.2 - 1) ∉ a)
    · rw [if_pos hnotA]
      exact ih (stepOut_isHoledSYT hQ) (stepOut_preserves_LRStd hQ hLR)
    · rw [if_neg hnotA]; exact hLR

/-- `IsLRStd` is preserved in BOTH directions by `jdtPhiAux`! -/
private lemma jdtPhiAux_LRStd_iff {k : ℕ} {a b c : YoungDiagram} {A S Q : ℕ × ℕ → ℕ}
    (hak : a.card = k) (hA : IsSkewSYT ⊥ a A) (hS : IsSkewSYT a c S) :
    let res := jdtPhiAux k a c A S Q
    IsLRStd b (c.cells \ a.cells) S ↔ IsLRStd b (res.1.cells \ (⊥ : YoungDiagram).cells) res.2.1 := by
  induction k generalizing a c A S Q with
  | zero =>
    have habot : a = ⊥ := by
      ext p; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hp; have hpos : 0 < a.card := Finset.card_pos.mpr ⟨p, hp⟩; omega
    subst habot; rfl
  | succ k ih =>
    have ha_sdiff : (a.cells \ (⊥ : YoungDiagram).cells).card = k + 1 := by
      rw [card_sdiff_eq_sub bot_le, bot_card_zero, Nat.sub_zero, hak]
    have hspec := findVal_spec hA (by omega : k < (a.cells \ (⊥ : YoungDiagram).cells).card)
    set p := findVal ⊥ a A k
    have hp : IsCorner a p := by
      have h := findVal_max_isCorner hA (by omega)
      rw [ha_sdiff, Nat.add_sub_cancel] at h; exact h
    set a' := eraseCorner a p hp
    set A' := Function.update A p 0
    have hH0 : IsHoledSYT a' c p S := openHole_isHoledSYT hS hp
    have hslide := slideInAux_isHoledSYT (fuel := 2 * c.card) hH0
    have hq : IsCorner c (slideInAux c (2 * c.card) p S).1 := hslide.2 (by omega)
    set res := slideInAux c (2 * c.card) p S
    set c' := eraseCorner c res.1 hq
    set Q' := Function.update Q res.1 k
    have ha'k : a'.card = k := by have := card_eraseCorner hp; dsimp [a']; omega
    have hA' : IsSkewSYT ⊥ a' A' := eraseMax_isSkewSYT hA hp hspec.1 (by rw [ha_sdiff]; exact hspec.2)
    have hS' : IsSkewSYT a' c' res.2 := closeHole_isSkewSYT hslide.1 hq
    have hdom_open : (c.cells \ a'.cells).erase p = c.cells \ a.cells := by
      ext x; simp only [a', Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
      by_cases hxp : x = p
      · subst hxp; simp [hp.1]
      · simp [hxp]
    have hdom_close : c'.cells \ a'.cells = (c.cells \ a'.cells).erase res.1 := by
      ext x; simp only [c', Finset.mem_erase, Finset.mem_sdiff, YoungDiagram.mem_cells, mem_eraseCorner]
      tauto
    dsimp only [jdtPhiAux]
    rw [dif_pos hp, dif_pos hq]
    have hstep_ih := ih ha'k hA' hS' (Q := Q')
    dsimp only at hstep_ih
    rw [← hstep_ih, hdom_close, ← hdom_open]
    constructor
    · intro hLR
      exact slideInAux_preserves_LRStd hH0 hLR
    · intro hLR'
      have hback := slideOutAux_slideInAux hH0 (isAddable_eraseCorner hp) (fOut := 2 * c.card) le_rfl
      have hLR_back := slideOutAux_preserves_LRStd (fuel := 2 * c.card) hslide.1 hLR'
      rw [hback] at hLR_back
      exact hLR_back

/-- Convert `IsSkewSYT a c S` + `IsLRStd b (c \ a) S` into a Littlewood–Richardson `Filling c a`! -/
private noncomputable def destd {a b c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) (hcard : (c.cells \ a.cells).card = b.card) : Filling c a :=
  fun x => ⟨rowOf b (S x.1), by
    have h1 : S x.1 < b.card := hcard ▸ hS.2.2.1 x.1 x.2
    have h2 : rowOf b (S x.1) < b.card := rowOf_lt_card h1
    have h3 : b.card ≤ c.card := by
      rw [← hcard]; exact Finset.card_le_card Finset.sdiff_subset
    omega⟩

private lemma destd_isLR {a b c : YoungDiagram} {S : ℕ × ℕ → ℕ}
    (hS : IsSkewSYT a c S) (hLR : IsLRStd b (c.cells \ a.cells) S) :
    IsLittlewoodRichardsonTableau b (destd hS hLR.1) := by
  obtain ⟨hcard, hcolR, _, hlat⟩ := hLR
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h1 h2
    exact Fin.le_def.mpr (rowOf_mono (le_of_lt (hS.2.2.2.2.1 x.1 x.2 y.1 y.2 h1 h2))
      (hcard ▸ hS.2.2.1 y.1 y.2))
  · intro x y h1 h2
    exact Fin.lt_def.mpr (hcolR x.1 x.2 y.1 y.2 h1 h2)
  · intro i
    -- Biject `{x : SkewBox c a | rowOf b (S x) = i.val}` with `{v < b.card | rowOf b v = i.val}` via `S`!
    have himg : ((Finset.univ : Finset (SkewBox c a)).filter fun x => destd hS hcard x = i).image
        (fun x => S x.1) = (Finset.range b.card).filter (fun v => rowOf b v = i.val) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        destd, Fin.ext_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hcard ▸ hS.2.2.1 x.1 x.2, hx⟩
      · rintro ⟨hv, hrow⟩
        obtain ⟨p, hp, hSp⟩ := isSkewSYT_surj hS (hcard.symm ▸ hv)
        exact ⟨⟨p, hp⟩, by rw [hSp]; exact hrow, hSp⟩
    have hinj : Set.InjOn (fun x : SkewBox c a => S x.1)
        ↑((Finset.univ : Finset (SkewBox c a)).filter fun x => destd hS hcard x = i) :=
      fun x _ y _ hEq => Subtype.ext (hS.2.2.2.1 x.1 x.2 y.1 y.2 hEq)
    rw [← Finset.card_image_of_injOn hinj, himg, card_filter_range_rowOf]
  · intro last i _
    have hbij : ∀ j, prefixCount (destd hS hcard) last j =
        ((c.cells \ a.cells).filter fun p => inReadingPrefix p last.1 ∧ rowOf b (S p) = j).card := by
      intro j
      unfold prefixCount
      have himg : ((Finset.univ : Finset (SkewBox c a)).filter fun x =>
          inReadingPrefix x.1 last.1 ∧ (destd hS hcard x).val = j).image Subtype.val =
          (c.cells \ a.cells).filter (fun p => inReadingPrefix p last.1 ∧ rowOf b (S p) = j) := by
        apply Finset.ext
        intro p
        rw [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨q, hq⟩, hmem, rfl⟩
          rw [Finset.mem_filter] at hmem
          exact ⟨hq, hmem.2.1, hmem.2.2⟩
        · rintro ⟨hp, h1, h2⟩
          exact ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hbij (i + 1), hbij i]
    exact hlat last.1 i

/-- Unique straight SYT satisfying `IsLRStd`: must have shape `b` and equal `uRowSYT b`! -/
private lemma isLRStd_straight_eq_uRowSYT {b b' : YoungDiagram} {P : ℕ × ℕ → ℕ}
    (hP : IsSkewSYT ⊥ b' P) (hLR : IsLRStd b (b'.cells \ (⊥ : YoungDiagram).cells) P) :
    b' = b ∧ P = uRowSYT b := by
  have hsdiff : b'.cells \ (⊥ : YoungDiagram).cells = b'.cells := by
    rw [bot_cells_empty, Finset.sdiff_empty]
  have hT := destd_isLR hP hLR
  have hrow_eq : ∀ (r j : ℕ), (r, j) ∈ b' → rowOf b (P (r, j)) = r := by
    intro r j hm
    have hmem : (r, j) ∈ b'.cells \ (⊥ : YoungDiagram).cells := by
      rw [hsdiff, YoungDiagram.mem_cells]; exact hm
    have hle : rowOf b (P (r, j)) ≤ r :=
      label_le_row hT (rowOf b (P (r, j))) ⟨(r, j), hmem⟩ rfl
    have hge : ∀ k ≤ r, k ≤ rowOf b (P (k, j)) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 : (k, j) ∈ b'.cells \ (⊥ : YoungDiagram).cells := by
          rw [hsdiff, YoungDiagram.mem_cells]; exact b'.up_left_mem (by omega) le_rfl hm
        have h2 : (k + 1, j) ∈ b'.cells \ (⊥ : YoungDiagram).cells := by
          rw [hsdiff, YoungDiagram.mem_cells]; exact b'.up_left_mem hk le_rfl hm
        have hlt := hLR.2.1 _ h1 _ h2 rfl (Nat.lt_succ_self k)
        have := ih (by omega); omega
    have := hge r le_rfl
    omega
  have hrows : ∀ r, b'.rowLen r = b.rowLen r := by
    intro r
    have hcard_b' : b'.card = b.card := by
      have := hLR.1; rw [hsdiff] at this; exact this
    by_cases hr : r < b'.card
    · have hc := hT.2.2.1 ⟨r, hr⟩
      have hEq : ((Finset.univ : Finset (SkewBox b' ⊥)).filter fun x => destd hP hLR.1 x = ⟨r, hr⟩).image
          (fun x => x.1.2) = Finset.range (b'.rowLen r) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
          destd, Fin.ext_iff]
        constructor
        · rintro ⟨⟨⟨i, k⟩, hmem⟩, hrow, rfl⟩
          have hm : (i, k) ∈ b' := by rw [hsdiff, YoungDiagram.mem_cells] at hmem; exact hmem
          have hi : i = r := (hrow_eq i k hm).symm.trans hrow
          subst hi; exact YoungDiagram.mem_iff_lt_rowLen.mp hm
        · intro hj
          have hm : (r, j) ∈ b' := YoungDiagram.mem_iff_lt_rowLen.mpr hj
          have hmem : (r, j) ∈ b'.cells \ (⊥ : YoungDiagram).cells := by
            rw [hsdiff, YoungDiagram.mem_cells]; exact hm
          exact ⟨⟨(r, j), hmem⟩, hrow_eq r j hm, rfl⟩
      have hinj : Set.InjOn (fun x : SkewBox b' ⊥ => x.1.2)
          ↑((Finset.univ : Finset (SkewBox b' ⊥)).filter fun x => destd hP hLR.1 x = ⟨r, hr⟩) := by
        intro x hx y hy h2
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hxm : x.1 ∈ b' := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.2).1
        have hym : y.1 ∈ b' := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp y.2).1
        have hx1 : x.1.1 = r := (hrow_eq x.1.1 x.1.2 hxm).symm.trans (congrArg Fin.val hx')
        have hy1 : y.1.1 = r := (hrow_eq y.1.1 y.1.2 hym).symm.trans (congrArg Fin.val hy')
        exact Subtype.ext (Prod.ext (hx1.trans hy1.symm) h2)
      rw [← Finset.card_range (b'.rowLen r), ← hEq, Finset.card_image_of_injOn hinj, hc]
    · have h1 : b'.rowLen r = 0 := by
        by_contra hpos
        have hm : (r, 0) ∈ b' := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
        have := row_lt_card hm; omega
      have h2 : b.rowLen r = 0 := by
        by_contra hpos
        have hm : (r, 0) ∈ b := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
        have := row_lt_card hm; omega
      omega
  have hb : b' = b := YoungDiagram.ext_iff.mpr (by
    ext ⟨r, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrows])
  subst b'
  refine ⟨rfl, ?_⟩
  -- For each row `r`, `j ↦ P (r, j)` strictly increases in `[rowOffset b r, rowOffset b r + b.rowLen r)`.
  have hval : ∀ r j, j < b.rowLen r → P (r, j) = rowOffset b r + j := by
    intro r
    have hbd : ∀ j < b.rowLen r, rowOffset b r ≤ P (r, j) ∧ P (r, j) < rowOffset b r + b.rowLen r := by
      intro j hj
      have hm : (r, j) ∈ b := YoungDiagram.mem_iff_lt_rowLen.mpr hj
      have hmem : (r, j) ∈ b.cells \ (⊥ : YoungDiagram).cells := by
        rw [hsdiff, YoungDiagram.mem_cells]; exact hm
      have hv : P (r, j) < b.card := hLR.1 ▸ hP.2.2.1 _ hmem
      exact (rowOf_eq_iff hv r).mp (hrow_eq r j hm)
    have hge : ∀ j < b.rowLen r, rowOffset b r + j ≤ P (r, j) := by
      intro j
      induction j with
      | zero => intro hj; exact (hbd 0 hj).1
      | succ j ih =>
        intro hj
        have h1 : (r, j) ∈ b.cells \ (⊥ : YoungDiagram).cells := by
          rw [hsdiff, YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have h2 : (r, j + 1) ∈ b.cells \ (⊥ : YoungDiagram).cells := by
          rw [hsdiff, YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
        have hlt := hP.2.2.2.2.1 (r, j) h1 (r, j + 1) h2 rfl (Nat.lt_succ_self j)
        have := ih (by omega); omega
    have hle : ∀ t, ∀ j, j + t < b.rowLen r → P (r, j) + t < rowOffset b r + b.rowLen r := by
      intro t
      induction t with
      | zero => intro j hj; exact (hbd j hj).2
      | succ t ih =>
        intro j hj
        have h1 : (r, j) ∈ b.cells \ (⊥ : YoungDiagram).cells := by
          rw [hsdiff, YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have h2 : (r, j + 1) ∈ b.cells \ (⊥ : YoungDiagram).cells := by
          rw [hsdiff, YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have hlt := hP.2.2.2.2.1 (r, j) h1 (r, j + 1) h2 rfl (Nat.lt_succ_self j)
        have := ih (j + 1) (by omega); omega
    intro j hj
    have h1 := hge j hj
    have h2 := hle (b.rowLen r - 1 - j) j (by omega)
    omega
  ext ⟨r, j⟩
  by_cases hj : j < b.rowLen r
  · have hm : (r, j) ∈ b := YoungDiagram.mem_iff_lt_rowLen.mpr hj
    simp only [uRowSYT, if_pos hm]
    exact hval r j hj
  · have hnot : (r, j) ∉ b := fun hm => hj (YoungDiagram.mem_iff_lt_rowLen.mp hm)
    simp only [uRowSYT, if_neg hnot]
    exact hP.2.1 (r, j) (by rw [hsdiff, YoungDiagram.mem_cells]; exact hnot)

/-- Standardization of a Littlewood–Richardson tableau `T : Filling c a` of content `b`. -/
private noncomputable def stdLR (a b c : YoungDiagram) (T : Filling c a) (p : ℕ × ℕ) : ℕ :=
  if hp : p ∈ c.cells \ a.cells then
    let i := (T ⟨p, hp⟩).val
    rowOffset b i + ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = i ∧ q.1.2 < p.2).card
  else 0

private lemma stdLR_spec {a b c : YoungDiagram} (hac : a ≤ c) (hcard : a.card + b.card = c.card)
    {T : Filling c a} (hT : IsLittlewoodRichardsonTableau b T) :
    IsSkewSYT a c (stdLR a b c T) ∧
    (∀ x : SkewBox c a, rowOf b (stdLR a b c T x.1) = (T x).val) ∧
    IsLRStd b (c.cells \ a.cells) (stdLR a b c T) := by
  have hsd : (c.cells \ a.cells).card = b.card := by
    rw [card_sdiff_eq_sub hac]; omega
  obtain ⟨hTrow, hTcol, hTcont, hTlat⟩ := hT
  have hlt_row : ∀ x : SkewBox c a,
      ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T x).val ∧ q.1.2 < x.1.2).card <
      b.rowLen (T x).val := by
    intro x
    have hsub : ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T x).val ∧ q.1.2 < x.1.2) ⊂
        ((Finset.univ : Finset (SkewBox c a)).filter fun q => T q = T x) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.mp h).2.2⟩
      · intro q hq
        obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h1⟩
    have hlt := Finset.card_lt_card hsub
    rw [hTcont (T x)] at hlt
    exact hlt
  have hcol_inj : ∀ x y : SkewBox c a, T x = T y → x.1.2 = y.1.2 → x = y := by
    intro x y hEq h2
    rcases lt_trichotomy x.1.1 y.1.1 with h1 | h1 | h1
    · exact absurd hEq (ne_of_lt (hTcol x y h2 h1))
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact absurd hEq (ne_of_gt (hTcol y x h2.symm h1))
  have hcnt_lt : ∀ x y : SkewBox c a, T x = T y → x.1.2 < y.1.2 →
      ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T x).val ∧ q.1.2 < x.1.2).card <
      ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T y).val ∧ q.1.2 < y.1.2).card := by
    intro x y hEq h2
    have hsub : ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T x).val ∧ q.1.2 < x.1.2) ⊂
        ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T y).val ∧ q.1.2 < y.1.2) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hEq, h2⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.mp h).2.2⟩
      · intro q hq
        obtain ⟨_, h1, hq2⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (congrArg Fin.val hEq), lt_trans hq2 h2⟩
    exact Finset.card_lt_card hsub
  have hbd : ∀ x : SkewBox c a,
      rowOffset b (T x).val ≤ stdLR a b c T x.1 ∧
      stdLR a b c T x.1 < rowOffset b (T x).val + b.rowLen (T x).val := by
    intro x
    simp only [stdLR, dif_pos x.2, Subtype.eta]
    have := hlt_row x
    omega
  have hlt_card : ∀ x : SkewBox c a, stdLR a b c T x.1 < b.card := by
    intro x
    have h1 := hbd x
    have hcnt_lt_row := hlt_row x
    have hmem : ((T x).val, ((Finset.univ : Finset (SkewBox c a)).filter fun q => (T q).val = (T x).val ∧ q.1.2 < x.1.2).card) ∈ b :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hcnt_lt_row
    simpa [stdLR, dif_pos x.2] using rowOffset_add_lt_card hmem
  have hrowOf : ∀ x : SkewBox c a, rowOf b (stdLR a b c T x.1) = (T x).val := fun x =>
    (rowOf_eq_iff (hlt_card x) (T x).val).mpr (hbd x)
  have hlt_T : ∀ x y : SkewBox c a, (T x).val < (T y).val → stdLR a b c T x.1 < stdLR a b c T y.1 := by
    intro x y hlt
    have hx := hbd x
    have hy := hbd y
    have hmo := rowOffset_mono b hlt
    rw [rowOffset_succ] at hmo
    omega
  have hstd_iff : ∀ x y : SkewBox c a, (T x).val = (T y).val →
      (stdLR a b c T x.1 < stdLR a b c T y.1 ↔ x.1.2 < y.1.2) := by
    intro x y hEq
    have hTeq : T x = T y := Fin.ext hEq
    constructor
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (show y.1.2 ≤ x.1.2 by omega) with h2 | h2
      · have hxy := hcol_inj x y hTeq h2.symm
        rw [hxy] at hlt; exact lt_irrefl _ hlt
      · have hrev := hcnt_lt y x hTeq.symm h2
        rw [hEq] at hrev
        simp only [stdLR, dif_pos x.2, dif_pos y.2, Subtype.eta, hEq] at hlt
        omega
    · intro h2
      have hcnt := hcnt_lt x y hTeq h2
      rw [hEq] at hcnt
      simp only [stdLR, dif_pos x.2, dif_pos y.2, Subtype.eta, hEq]
      omega
  have hSYT : IsSkewSYT a c (stdLR a b c T) := by
    refine ⟨hac, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp [stdLR, dif_neg hp]
    · intro p hp; rw [hsd]; exact hlt_card ⟨p, hp⟩
    · intro p hp q hq hEq
      have hrow_eq : (T ⟨p, hp⟩).val = (T ⟨q, hq⟩).val := by
        rw [← hrowOf ⟨p, hp⟩, ← hrowOf ⟨q, hq⟩, hEq]
      have h2_eq : p.2 = q.2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h2 | h2
        · exact absurd hEq (ne_of_lt ((hstd_iff ⟨p, hp⟩ ⟨q, hq⟩ hrow_eq).mpr h2))
        · exact absurd hEq (ne_of_gt ((hstd_iff ⟨q, hq⟩ ⟨p, hp⟩ hrow_eq.symm).mpr h2))
      exact congrArg Subtype.val (hcol_inj ⟨p, hp⟩ ⟨q, hq⟩ (Fin.ext hrow_eq) h2_eq)
    · intro p hp q hq h1 h2
      have hle : (T ⟨p, hp⟩).val ≤ (T ⟨q, hq⟩).val := Fin.le_def.mp (hTrow ⟨p, hp⟩ ⟨q, hq⟩ h1 h2)
      rcases eq_or_lt_of_le hle with hEq | hlt
      · exact (hstd_iff ⟨p, hp⟩ ⟨q, hq⟩ hEq).mpr h2
      · exact hlt_T ⟨p, hp⟩ ⟨q, hq⟩ hlt
    · intro p hp q hq h1 h2
      exact hlt_T ⟨p, hp⟩ ⟨q, hq⟩ (Fin.lt_def.mp (hTcol ⟨p, hp⟩ ⟨q, hq⟩ h1 h2))
  refine ⟨hSYT, hrowOf, hsd, ?_, ?_, ?_⟩
  · intro x hx y hy h1 h2
    rw [hrowOf ⟨x, hx⟩, hrowOf ⟨y, hy⟩]
    exact Fin.lt_def.mp (hTcol ⟨x, hx⟩ ⟨y, hy⟩ h1 h2)
  · intro x hx y hy hEq
    rw [hrowOf ⟨x, hx⟩, hrowOf ⟨y, hy⟩] at hEq
    exact hstd_iff ⟨x, hx⟩ ⟨y, hy⟩ hEq
  · intro last i
    -- Reduce `last : ℕ × ℕ` to the maximum cell of `(c \ a).filter (inReadingPrefix · last)`!
    set E := (c.cells \ a.cells).filter fun p => inReadingPrefix p last
    by_cases hE : E.Nonempty
    · -- Pick `last'` with max `.1`, and among those, min `.2` using `Nat.find`!
      obtain ⟨pInit, hpInitE⟩ := hE
      have hp_lt_card : ∀ p ∈ E, p.1 < c.card := fun p hp =>
        row_lt_card ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
      have hex_r : ∃ t, t ≤ c.card ∧ ∃ p ∈ E, p.1 = c.card - t :=
        ⟨c.card - pInit.1, Nat.sub_le _ _, pInit, hpInitE,
          (Nat.sub_sub_self (le_of_lt (hp_lt_card pInit hpInitE))).symm⟩
      let tR := Nat.find hex_r
      have htR_spec := Nat.find_spec hex_r
      let rMax := c.card - tR
      have hrMax_le : ∀ p ∈ E, p.1 ≤ rMax := fun p hp => by
        have hlt := hp_lt_card p hp
        have hle_t : tR ≤ c.card - p.1 := Nat.find_min' hex_r
          ⟨Nat.sub_le _ _, p, hp, (Nat.sub_sub_self (le_of_lt hlt)).symm⟩
        dsimp [rMax]; omega
      have hex_c : ∃ col, ∃ p ∈ E, p.1 = rMax ∧ p.2 = col := by
        obtain ⟨p0, hp0E, hp0_1⟩ := htR_spec.2
        exact ⟨p0.2, p0, hp0E, hp0_1, rfl⟩
      let cMin := Nat.find hex_c
      obtain ⟨pStar, hpStar_E, hpStar_1, hpStar_2⟩ := Nat.find_spec hex_c
      have hcMin_le : ∀ p ∈ E, p.1 = rMax → cMin ≤ p.2 := fun p hp h1 =>
        Nat.find_min' hex_c ⟨p, hp, h1, rfl⟩
      have hpStar_mem : pStar ∈ c.cells \ a.cells := (Finset.mem_filter.mp hpStar_E).1
      have hpre_iff : ∀ p ∈ c.cells \ a.cells, inReadingPrefix p last ↔ inReadingPrefix p pStar := by
        intro p hp
        constructor
        · intro hpre
          have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hp, hpre⟩
          have h1 : p.1 ≤ rMax := hrMax_le p hpE
          rcases lt_or_eq_of_le h1 with hlt1 | hEq1
          · exact Or.inl (by omega)
          · have h2 : cMin ≤ p.2 := hcMin_le p hpE hEq1
            exact Or.inr ⟨hEq1.trans hpStar_1.symm, by omega⟩
        · intro hpre
          have hpStar_pre : inReadingPrefix pStar last := (Finset.mem_filter.mp hpStar_E).2
          simp only [inReadingPrefix] at hpre hpStar_pre ⊢
          omega
      have hbij : ∀ j, ((c.cells \ a.cells).filter fun p => inReadingPrefix p last ∧ rowOf b (stdLR a b c T p) = j).card =
          prefixCount T ⟨pStar, hpStar_mem⟩ j := by
        intro j
        unfold prefixCount
        have himg : ((Finset.univ : Finset (SkewBox c a)).filter fun x =>
            inReadingPrefix x.1 pStar ∧ (T x).val = j).image Subtype.val =
            (c.cells \ a.cells).filter (fun p => inReadingPrefix p last ∧ rowOf b (stdLR a b c T p) = j) := by
          apply Finset.ext
          intro p
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨q, hq⟩, ⟨h1, h2⟩, rfl⟩
            exact ⟨hq, (hpre_iff q hq).mpr h1, (hrowOf ⟨q, hq⟩).trans h2⟩
          · rintro ⟨hp, h1, h2⟩
            exact ⟨⟨p, hp⟩, ⟨(hpre_iff p hp).mp h1, (hrowOf ⟨p, hp⟩).symm.trans h2⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      rw [hbij (i + 1), hbij i]
      by_cases hi : i + 1 < c.card
      · exact hTlat ⟨pStar, hpStar_mem⟩ i hi
      · -- If `i + 1 ≥ c.card`, no entry of `T` has value `i + 1`!
        have hzero : prefixCount T ⟨pStar, hpStar_mem⟩ (i + 1) = 0 := by
          unfold prefixCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ hm; have := (T x).isLt; omega
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hzero : ((c.cells \ a.cells).filter fun p => inReadingPrefix p last ∧ rowOf b (stdLR a b c T p) = i + 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hm
        have : p ∈ E := Finset.mem_filter.mpr ⟨hp, hm.1⟩
        rw [hE] at this; exact Finset.notMem_empty p this
      omega

/-- Exact bijection between LR tableaux of shape `c/a`, content `b`, and the SYT rectification fiber of `uRowSYT b`. -/
private noncomputable def equiv_LR_fiber (a b c : YoungDiagram)
    (hac : a ≤ c) (hcard : a.card + b.card = c.card) :
    { T : Filling c a // IsLittlewoodRichardsonTableau b T } ≃
    { S : ℕ × ℕ → ℕ // IsSkewSYT a c S ∧ rsWord (readRow a c S) = toTab b (uRowSYT b) } := by
  have hsd : (c.cells \ a.cells).card = b.card := by
    rw [card_sdiff_eq_sub hac]; omega
  have hA0 : IsSkewSYT ⊥ a (uRowSYT a) := uRowSYT_isSkewSYT a
  have hfwd : ∀ (T : Filling c a), IsLittlewoodRichardsonTableau b T →
      IsSkewSYT a c (stdLR a b c T) ∧ rsWord (readRow a c (stdLR a b c T)) = toTab b (uRowSYT b) := by
    intro T hT
    obtain ⟨hS, _, hLR⟩ := stdLR_spec hac hcard hT
    refine ⟨hS, ?_⟩
    have hv := jdtPhi_valid hA0 hS
    have hLR' := (jdtPhiAux_LRStd_iff (k := a.card) (b := b) (Q := fun _ => 0) rfl hA0 hS).mp hLR
    obtain ⟨hb_eq, hP_eq⟩ := isLRStd_straight_eq_uRowSYT hv.1 hLR'
    rw [← hv.2.2.2]
    change toTab (jdtPhi a c (uRowSYT a) (stdLR a b c T)).1 (jdtPhi a c (uRowSYT a) (stdLR a b c T)).2.1 =
      toTab b (uRowSYT b)
    rw [hb_eq, hP_eq]
  have hbwd_LR : ∀ (S : ℕ × ℕ → ℕ), IsSkewSYT a c S → rsWord (readRow a c S) = toTab b (uRowSYT b) →
      IsLRStd b (c.cells \ a.cells) S := by
    intro S hS hrs
    have hv := jdtPhi_valid hA0 hS
    obtain ⟨hb_eq, hP_eq⟩ := toTab_inj hv.1 (uRowSYT_isSkewSYT b) (hv.2.2.2.trans hrs)
    have hLR_res : IsLRStd b ((jdtPhi a c (uRowSYT a) S).1.cells \ (⊥ : YoungDiagram).cells)
        (jdtPhi a c (uRowSYT a) S).2.1 := by
      rw [hb_eq, hP_eq]; exact uRowSYT_isLRStd b
    exact (jdtPhiAux_LRStd_iff (k := a.card) (b := b) (Q := fun _ => 0) rfl hA0 hS).mpr hLR_res
  refine
    { toFun := fun x => ⟨stdLR a b c x.1, hfwd x.1 x.2⟩
      invFun := fun x => ⟨destd x.2.1 hsd, destd_isLR x.2.1 (hbwd_LR x.1 x.2.1 x.2.2)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext y
        apply Fin.ext
        exact (stdLR_spec hac hcard x.2).2.1 y
      right_inv := fun x => by
        apply Subtype.ext
        have hS := x.2.1
        have hLR := hbwd_LR x.1 x.2.1 x.2.2
        ext p
        by_cases hp : p ∈ c.cells \ a.cells
        · -- Both `stdLR` and `x.1` agree on `p` because both count `<` within the same `rowOf b` block!
          simp only [stdLR, dif_pos hp, destd]
          set i := rowOf b (x.1 p)
          have hxp_lt : x.1 p < b.card := hsd ▸ hS.2.2.1 p hp
          have hbd := (rowOf_eq_iff hxp_lt i).mp rfl
          have himg : ((Finset.univ : Finset (SkewBox c a)).filter fun q =>
              rowOf b (x.1 q.1) = i ∧ q.1.2 < p.2).image (fun q => x.1 q.1 - rowOffset b i) =
              Finset.range (x.1 p - rowOffset b i) := by
            ext t
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨q, ⟨hq_row, hq2⟩, rfl⟩
              have hq_lt : x.1 q.1 < b.card := hsd ▸ hS.2.2.1 q.1 q.2
              have hq_bd := (rowOf_eq_iff hq_lt i).mp hq_row
              have hlt_S : x.1 q.1 < x.1 p := (hLR.2.2.1 q.1 q.2 p hp hq_row).mpr hq2
              omega
            · intro ht
              have hv_lt : rowOffset b i + t < b.card := by omega
              obtain ⟨q, hq, hSq⟩ := isSkewSYT_surj hS (hsd.symm ▸ hv_lt)
              have hq_row : rowOf b (x.1 q) = i := by
                rw [hSq]; exact (rowOf_eq_iff hv_lt i).mpr ⟨by omega, by omega⟩
              have hq2 : q.2 < p.2 := (hLR.2.2.1 q hq p hp hq_row).mp (by omega)
              exact ⟨⟨q, hq⟩, ⟨hq_row, hq2⟩, by rw [hSq]; omega⟩
          have hinj : Set.InjOn (fun q : SkewBox c a => x.1 q.1 - rowOffset b i)
              ↑((Finset.univ : Finset (SkewBox c a)).filter fun q => rowOf b (x.1 q.1) = i ∧ q.1.2 < p.2) := by
            intro q1 hq1 q2 hq2 hEq
            dsimp only at hEq
            have h1_row := (Finset.mem_filter.mp hq1).2.1
            have h2_row := (Finset.mem_filter.mp hq2).2.1
            have h1_bd := (rowOf_eq_iff (hsd ▸ hS.2.2.1 q1.1 q1.2) i).mp h1_row
            have h2_bd := (rowOf_eq_iff (hsd ▸ hS.2.2.1 q2.1 q2.2) i).mp h2_row
            exact Subtype.ext (hS.2.2.2.1 q1.1 q1.2 q2.1 q2.2 (by omega))
          have hcnt : ((Finset.univ : Finset (SkewBox c a)).filter fun q =>
              rowOf b (x.1 q.1) = i ∧ q.1.2 < p.2).card = x.1 p - rowOffset b i := by
            rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
          change rowOffset b i + ((Finset.univ : Finset (SkewBox c a)).filter fun q =>
            rowOf b (x.1 q.1) = i ∧ q.1.2 < p.2).card = x.1 p
          rw [hcnt]; omega
        · simp only [stdLR, dif_neg hp]
          exact (hS.2.1 p hp).symm }

end OMA.Proof_LR_Transpose

theorem OMA.solution : OMA.R_arxiv_2608_03281_R1_H1_R2.H4 := by
  intro a b c
  classical
  unfold OMA.S_arxiv_2608_03281.lr
  have hcond : (a ≤ c ∧ a.card + b.card = c.card) ↔
      (a.transpose ≤ c.transpose ∧ a.transpose.card + b.transpose.card = c.transpose.card) := by
    rw [YoungDiagram.transpose_le_iff, OMA.Proof_LR_Transpose.card_transpose,
      OMA.Proof_LR_Transpose.card_transpose, OMA.Proof_LR_Transpose.card_transpose]
  by_cases h : a ≤ c ∧ a.card + b.card = c.card
  · rw [if_pos h, if_pos (hcond.mp h)]
    have e1 := OMA.Proof_LR_Transpose.equiv_LR_fiber a b c h.1 h.2
    have e2 := OMA.Proof_LR_Transpose.equiv_fiber_transpose a b c
      (OMA.Proof_LR_Transpose.uRowSYT b) (OMA.Proof_LR_Transpose.uRowSYT_isSkewSYT b)
    have e3 := OMA.Proof_LR_Transpose.equiv_fiber_indep a.transpose b.transpose c.transpose
      (OMA.Proof_LR_Transpose.transS (OMA.Proof_LR_Transpose.uRowSYT b))
      (OMA.Proof_LR_Transpose.uRowSYT b.transpose)
      (OMA.Proof_LR_Transpose.isSkewSYT_transpose (OMA.Proof_LR_Transpose.uRowSYT_isSkewSYT b))
      (OMA.Proof_LR_Transpose.uRowSYT_isSkewSYT b.transpose)
    have e4 := (OMA.Proof_LR_Transpose.equiv_LR_fiber a.transpose b.transpose c.transpose
      (hcond.mp h).1 (hcond.mp h).2).symm
    have eAll := ((e1.trans e2).trans e3).trans e4
    have hcard := Fintype.card_congr eAll
    simpa only [Fintype.card_subtype] using hcard
  · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
