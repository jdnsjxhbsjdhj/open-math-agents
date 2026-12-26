import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_403860

open private Dec Dec.N Dec.r Dec.sz Dec.nd Dec.sid Dec.emb Dec.spl
  SplitD SplitD.i1 SplitD.i2 SplitD.inX SplitD.w SplitD.e1 SplitD.w1 SplitD.e2 SplitD.w2
  Valid FinOK is2SC isSplit sgn tcCase encS encD natE pack delimit from
  OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

open private ok validSign ok_small_le2 ok_small_3 from
  OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- A block cell is zero, positive or negative. References run to later blocks.
private abbrev Sign := Option Bool
private abbrev Address := ℕ × ℕ × ℕ
private abbrev Table := ℕ → ℕ → ℕ → Sign

private inductive Cell where
  | literal (s : Sign)
  | copy (k : Address)
  | mul (k l : Address)
  deriving Inhabited

private structure Block where
  node : ℕ
  rows : List (List Cell)

private inductive Out where
  | literal (b : Bool)
  | test (k : Address) (positive : Bool)

private structure Plan where
  blocks : List Block
  output : List Out

private def value : Sign → ℤ
  | none => 0
  | some true => 1
  | some false => -1

private def signOf (z : ℤ) : Sign :=
  if z = 1 then some true else if z = -1 then some false else none

private theorem value_signOf {z : ℤ} (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    value (signOf z) = z := by
  rcases hz with rfl | rfl | rfl <;> decide

private theorem test_value (s : Sign) (b : Bool) :
    (s == some b) = decide (value s = if b then (1 : ℤ) else -1) := by
  cases s with
  | none => cases b <;> decide
  | some c => cases c <;> cases b <;> decide

private def multiply : Sign → Sign → Sign
  | some a, some b => some (a == b)
  | _, _ => none

private theorem value_multiply (s t : Sign) :
    value (multiply s t) = value s * value t := by
  cases s with
  | none => cases t <;> simp [multiply, value]
  | some s =>
    cases t with
    | none => simp [multiply, value]
    | some t => cases s <;> cases t <;> decide

private def lookup (tab : Table) (k : Address) : Sign :=
  tab k.1 k.2.1 k.2.2

private def evalCell (tab : Table) : Cell → Sign
  | .literal s => s
  | .copy k => lookup tab k
  | .mul k l => multiply (lookup tab k) (lookup tab l)

private def cellAt (b : Block) (i j : ℕ) : Cell :=
  (((b.rows[i]?).getD [])[j]?).getD (.literal none)

private def install (b : Block) (tab : Table) : Table :=
  fun t i j => if t = b.node then evalCell tab (cellAt b i j) else tab t i j

private def evaluate (bs : List Block) : Table :=
  bs.foldr install (fun _ _ _ => none)

private def run (p : Plan) : List Bool :=
  p.output.map fun
    | .literal b => b
    | .test k b => lookup (evaluate p.blocks) k == some b

private def addressBits (k : Address) : List Bool := natE k.1 ++ natE k.2.1 ++ natE k.2.2

private def cellBits : Cell → List Bool
  | .literal none => [false, false, false]
  | .literal (some b) => [false, true, b]
  | .copy k => [true, false] ++ addressBits k
  | .mul k l => [true, true] ++ addressBits k ++ addressBits l

private def listBits {α : Type} (elem : α → List Bool) (xs : List α) : List Bool :=
  natE xs.length ++ xs.flatMap elem

private def blockBits (b : Block) : List Bool :=
  natE b.node ++ listBits (listBits cellBits) b.rows

private def outBits : Out → List Bool
  | .literal b => [false, b]
  | .test k b => [true, b] ++ addressBits k

private def planBits (p : Plan) : List Bool := listBits blockBits p.blocks ++ listBits outBits p.output

private def later (t : ℕ) : Cell → Prop
  | .literal _ => True
  | .copy k => t < k.1
  | .mul k l => t < k.1 ∧ t < l.1

private theorem eval_congr_later {t : ℕ} {c : Cell} (h : later t c)
    {u v : Table} (eq : ∀ a, t < a → ∀ i j, u a i j = v a i j) :
    evalCell u c = evalCell v c := by
  cases c with
  | literal => rfl
  | copy k => exact eq k.1 h k.2.1 k.2.2
  | mul k l =>
    change multiply (u k.1 k.2.1 k.2.2) (u l.1 l.2.1 l.2.2) =
      multiply (v k.1 k.2.1 k.2.2) (v l.1 l.2.1 l.2.2)
    rw [eq k.1 h.1, eq l.1 h.2]

private theorem evaluate_cell {bs : List Block}
    (order : bs.Pairwise (fun a b => a.node < b.node))
    (future : ∀ b ∈ bs, ∀ i j, later b.node (cellAt b i j))
    {b : Block} (hb : b ∈ bs) (i j : ℕ) :
    evaluate bs b.node i j = evalCell (evaluate bs) (cellAt b i j) := by
  induction bs with
  | nil => simp at hb
  | cons a rest ih =>
    obtain ⟨orderHead, orderTail⟩ := List.pairwise_cons.mp order
    have futureTail : ∀ c ∈ rest, ∀ x y, later c.node (cellAt c x y) :=
      fun c hc => future c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.mp hb with rfl | hb
    · change install b (evaluate rest) b.node i j = _
      rw [install, if_pos rfl]
      apply eval_congr_later (future b (List.mem_cons_self ..) i j)
      intro x hx k l
      simp [evaluate, install, Nat.ne_of_gt hx]
    · have hab := orderHead b hb
      change install a (evaluate rest) b.node i j = _
      rw [install, if_neg (Nat.ne_of_gt hab), ih orderTail futureTail hb]
      apply eval_congr_later (futureTail b hb i j)
      intro x hx k l
      simp [evaluate, install, Nat.ne_of_gt (hab.trans hx)]

-- Each source carries the data for one of the three permitted node cases.
private inductive Source {m : ℕ} (D : Dec m) (t : Fin (Dec.N D)) where
  | small (s : Fin (Dec.sz D t) → Fin (Dec.sz D t) → ℤ)
  | brace (s : Fin (Dec.sz D t) → Fin (Dec.sz D t) → ℤ)
  | split (s : SplitD (Dec.sz D) t)

private def SourceOK {m : ℕ} {D : Dec m} (res : Fin (Dec.N D) → List Bool) (t : Fin (Dec.N D)) :
    Source D t → Prop
  | .small s => Dec.sz D t ≤ 3 ∧ sgn (Dec.nd D t) s ∧ Matrix.det s = matchings (Dec.nd D t) ∧
      ∀ i, s i i = 1
  | .brace s => is2SC (Dec.nd D t) ∧ sgn (Dec.nd D t) s ∧ res t = true :: encS s
  | .split s => t.1 < (SplitD.i1 s).1 ∧ t.1 < (SplitD.i2 s).1 ∧
      isSplit (Dec.nd D t) (Dec.nd D (SplitD.i1 s)) (Dec.nd D (SplitD.i2 s)) (SplitD.inX s) (SplitD.w s) (SplitD.e1 s) (SplitD.w1 s) (SplitD.e2 s) (SplitD.w2 s)

private def ResultOK {m : ℕ} (D : Dec m) (res : Fin (Dec.N D) → List Bool) : Prop :=
  ∀ t, is2SC (Dec.nd D t) → (∃ S, sgn (Dec.nd D t) S ∧ res t = true :: encS S) ∨ res t = [false]

private def BadNode {m : ℕ} (D : Dec m) (res : Fin (Dec.N D) → List Bool) (t : Fin (Dec.N D)) : Prop :=
  (Dec.sz D t = 3 ∧ ∀ a b, Dec.nd D t a b = true) ∨ (is2SC (Dec.nd D t) ∧ res t = [false])

private theorem smallSigns {n : ℕ} (A : Fin n → Fin n → Bool) (hs : n ≤ 3)
    (diag : ∀ i, A i i = true) (good : ¬ (n = 3 ∧ ∀ a b, A a b = true)) :
    ∃ S, sgn A S ∧ Matrix.det S = matchings A ∧ ∀ i, S i i = 1 := by
  by_cases hn : n = 3
  · subst n
    obtain ⟨a, b, hab⟩ : ∃ a b, A a b = false := by
      by_contra h
      apply good
      refine ⟨rfl, fun a b => ?_⟩
      cases he : A a b
      · exact False.elim (h ⟨a, b, he⟩)
      · rfl
    obtain ⟨h, hd⟩ := ok_small_3 A diag a b hab
    exact ⟨_, h.1, h.2, hd⟩
  · obtain ⟨h, hd⟩ := ok_small_le2 (by omega : n ≤ 2) A diag
    exact ⟨_, h.1, h.2, hd⟩

theorem sources_exist {m : ℕ} {A : Fin m → Fin m → Bool} {D : Dec m}
    (hD : Valid A D) {res : Fin (Dec.N D) → List Bool} (hr : ResultOK D res)
    (good : ∀ t, ¬ BadNode D res t) :
    ∃ src : ∀ t, Source D t, ∀ t, SourceOK res t (src t) := by
  classical
  have hs : ∀ t, ∃ s : Source D t, SourceOK res t s := by
    intro t
    rcases hD.2.2.2.2.2.2 t with hsmall | hbrace | ⟨s, _, h1, h2, hsplit⟩
    · obtain ⟨S, hS⟩ := smallSigns (Dec.nd D t) hsmall (hD.2.2.2.2.2.1 t)
        (fun h => good t (Or.inl h))
      exact ⟨.small S, hsmall, hS⟩
    · rcases hr t hbrace with ⟨S, hS, henc⟩ | hfail
      · exact ⟨.brace S, hbrace, hS, henc⟩
      · exact (good t (Or.inr ⟨hbrace, hfail⟩)).elim
    · exact ⟨.split s, h1, h2, hsplit⟩
  exact ⟨fun t => (hs t).choose, fun t => (hs t).choose_spec⟩

private def leftMem {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)} (s : SplitD (Dec.sz D) t)
    (i : Fin (Dec.sz D t)) : Prop := (SplitD.inX s) i = true ∨ i = (SplitD.w s)

private def rightMem {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)} (s : SplitD (Dec.sz D) t)
    (i : Fin (Dec.sz D t)) : Prop := i = (SplitD.w s) ∨ (SplitD.inX s) i = false

private theorem right_of_not_left {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)}
    {s : SplitD (Dec.sz D) t} {i : Fin (Dec.sz D t)} (hi : ¬ leftMem s i) :
    rightMem s i := by
  right
  cases h : (SplitD.inX s) i with
  | false => rfl
  | true => exact (hi (Or.inl h)).elim

private theorem left_of_not_right {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)}
    {s : SplitD (Dec.sz D) t} {i : Fin (Dec.sz D t)} (hi : ¬ rightMem s i) :
    leftMem s i := by
  left
  cases h : (SplitD.inX s) i with
  | true => rfl
  | false => exact (hi (Or.inr h)).elim

private def key {m : ℕ} {D : Dec m} (t : Fin (Dec.N D)) (i j : Fin (Dec.sz D t)) : Address :=
  (t.1, i.1, j.1)

private def splitCell {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)} (s : SplitD (Dec.sz D) t)
    (i j : Fin (Dec.sz D t)) : Cell :=
  if Dec.nd D t i j = false then .literal none
  else if i = j then .literal (some true)
  else if hi : (SplitD.inX s) i = true ∨ i = (SplitD.w s) then
    if hj : (SplitD.inX s) j = true ∨ j = (SplitD.w s) then .copy (key (D := D) (SplitD.i1 s) ((SplitD.e1 s).symm ⟨i, hi⟩) ((SplitD.e1 s).symm ⟨j, hj⟩))
    else .copy (key (D := D) (SplitD.i2 s) (SplitD.w2 s) ((SplitD.e2 s).symm ⟨j, right_of_not_left hj⟩))
  else if hj : j = (SplitD.w s) ∨ (SplitD.inX s) j = false then
    .copy (key (D := D) (SplitD.i2 s) ((SplitD.e2 s).symm ⟨i, right_of_not_left hi⟩) ((SplitD.e2 s).symm ⟨j, hj⟩))
  else .mul (key (D := D) (SplitD.i1 s) (SplitD.w1 s) ((SplitD.e1 s).symm ⟨j, left_of_not_right hj⟩))
    (key (D := D) (SplitD.i2 s) ((SplitD.e2 s).symm ⟨i, right_of_not_left hi⟩) (SplitD.w2 s))

private def rule {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)} :
    Source D t → Fin (Dec.sz D t) → Fin (Dec.sz D t) → Cell
  | .small S, i, j => .literal (signOf (S i j))
  | .brace S, i, j => .literal (multiply (signOf (S i i)) (signOf (S i j)))
  | .split s, i, j => splitCell s i j

private def blocks {m : ℕ} {D : Dec m} (src : ∀ t, Source D t) : List Block :=
  List.ofFn fun t => ⟨t.1, List.ofFn fun i => List.ofFn fun j => rule (src t) i j⟩

private theorem future_rule {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)}
    {res : Fin (Dec.N D) → List Bool} {s : Source D t} (hs : SourceOK res t s)
    (i j : Fin (Dec.sz D t)) : later t.1 (rule s i j) := by
  cases s with
  | small => trivial
  | brace => trivial
  | split s =>
    obtain ⟨h1, h2, _⟩ := hs
    change later t.1 (splitCell s i j)
    unfold splitCell
    split_ifs <;> simp_all [later, key]

private theorem table_rule {m : ℕ} {D : Dec m} {src : ∀ t, Source D t}
    {res : Fin (Dec.N D) → List Bool} (hs : ∀ t, SourceOK res t (src t))
    (t : Fin (Dec.N D)) (i j : Fin (Dec.sz D t)) :
    evaluate (blocks src) t.1 i.1 j.1 = evalCell (evaluate (blocks src)) (rule (src t) i j) := by
  let block : Fin (Dec.N D) → Block :=
    fun t => ⟨t.1, List.ofFn fun i => List.ofFn fun j => rule (src t) i j⟩
  change evaluate (List.ofFn block) t.1 i.1 j.1 = _
  have at_valid (t : Fin (Dec.N D)) (i j : Fin (Dec.sz D t)) :
      cellAt (block t) i.1 j.1 = rule (src t) i j := by
    simp [cellAt, block, i.2, j.2]
  rw [← at_valid t i j]
  apply evaluate_cell (b := block t)
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [block, List.getElem_ofFn] using hab
  · intro b hb x y
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hb
    by_cases hx : x < Dec.sz D u
    · by_cases hy : y < Dec.sz D u
      · rw [at_valid u ⟨x, hx⟩ ⟨y, hy⟩]
        exact future_rule (hs u) _ _
      · simp [cellAt, block, hx, hy, later]
    · simp [cellAt, block, hx, later]
  · exact List.mem_ofFn.mpr ⟨t, rfl⟩

private theorem sign_values {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (h : sgn A S) (i j : Fin n) : S i j = 0 ∨ S i j = 1 ∨ S i j = -1 := by
  cases ha : A i j
  · exact Or.inl ((h i j).1 ha)
  · exact Or.inr ((h i j).2 ha)

private def signing {m : ℕ} {D : Dec m} (src : ∀ t, Source D t)
    (t : Fin (Dec.N D)) (i j : Fin (Dec.sz D t)) : ℤ :=
  value (evaluate (blocks src) t.1 i.1 j.1)

private theorem signing_eq {m : ℕ} {D : Dec m} {src : ∀ t, Source D t}
    {res : Fin (Dec.N D) → List Bool} (hs : ∀ t, SourceOK res t (src t))
    (t : Fin (Dec.N D)) (i j : Fin (Dec.sz D t)) :
    signing src t i j = value (evalCell (evaluate (blocks src)) (rule (src t) i j)) :=
  congrArg value (table_rule hs t i j)

private theorem signing_zero_diag {m : ℕ} {D : Dec m} {src : ∀ t, Source D t}
    {res : Fin (Dec.N D) → List Bool} (hs : ∀ t, SourceOK res t (src t))
    (diag : ∀ t i, Dec.nd D t i i = true) (t : Fin (Dec.N D)) :
    (∀ i j, Dec.nd D t i j = false → signing src t i j = 0) ∧ (∀ i, signing src t i i = 1) := by
  have h := hs t
  have eq := signing_eq hs t
  cases hsrc : src t with
  | small S =>
    rw [hsrc] at h eq
    obtain ⟨_, hS, _, hdiag⟩ := h
    have hsame (i j : Fin (Dec.sz D t)) : signing src t i j = S i j := by
      exact (eq i j).trans (value_signOf (sign_values hS i j))
    exact ⟨fun i j hzero => (hsame i j).trans ((hS i j).1 hzero), fun i => (hsame i i).trans (hdiag i)⟩
  | brace S =>
    rw [hsrc] at h eq
    obtain ⟨_, hS, _⟩ := h
    have hsame (i j : Fin (Dec.sz D t)) : signing src t i j = S i i * S i j := by
      rw [eq i j]
      change value (multiply (signOf (S i i)) (signOf (S i j))) = _
      rw [value_multiply, value_signOf (sign_values hS i i), value_signOf (sign_values hS i j)]
    refine ⟨fun i j hzero => ?_, fun i => ?_⟩
    · rw [hsame, (hS i j).1 hzero, mul_zero]
    · rcases (hS i i).2 (diag t i) with hi | hi <;> rw [hsame, hi] <;> decide
  | split s =>
    rw [hsrc] at eq
    refine ⟨fun i j hzero => ?_, fun i => ?_⟩
    · rw [eq i j]
      simp [rule, splitCell, hzero, evalCell, value]
    · rw [eq i i]
      simp [rule, splitCell, diag t i, evalCell, value]

private theorem inverse_at_value {α β : Type} {P : β → Prop}
    (e : α ≃ {x : β // P x}) (a : α) (h : P (e a).1) :
    e.symm ⟨(e a).1, h⟩ = a := by
  have he : (⟨(e a).1, h⟩ : {x : β // P x}) = e a := Subtype.ext rfl
  rw [he, Equiv.symm_apply_apply]

private theorem split_correct {m : ℕ} {D : Dec m} {src : ∀ t, Source D t}
    {res : Fin (Dec.N D) → List Bool} (hs : ∀ t, SourceOK res t (src t))
    (diag : ∀ t i, Dec.nd D t i i = true) {t : Fin (Dec.N D)}
    {s : SplitD (Dec.sz D) t} (hsrc : src t = .split s) :
    tcCase (Dec.nd D) (signing src) t := by
  have h := hs t
  rw [hsrc] at h
  obtain ⟨h1, h2, hsplit⟩ := h
  have parts := hsplit
  obtain ⟨hw, hw1, hw2, hcut, _, _⟩ := parts
  have eq := signing_eq hs t
  rw [hsrc] at eq
  have zd := signing_zero_diag hs diag
  have toKey (u : Fin (Dec.N D)) (i j : Fin (Dec.sz D u)) :
      value (lookup (evaluate (blocks src)) (key (D := D) u i j)) = signing src u i j := rfl
  refine ⟨(SplitD.i1 s), (SplitD.i2 s), (SplitD.inX s), (SplitD.w s), (SplitD.e1 s), (SplitD.w1 s), (SplitD.e2 s), (SplitD.w2 s), h1, h2, hsplit,
    fun i j => ⟨(zd t).1 i j, ?_⟩, ?_, ?_, ?_⟩
  · rintro rfl
    exact (zd t).2 i
  · intro a b hA
    let i := ((SplitD.e1 s) a).1
    let j := ((SplitD.e1 s) b).1
    change Dec.nd D t i j = true at hA
    change signing src t i j = signing src (SplitD.i1 s) a b
    by_cases hij : i = j
    · have hab : a = b := (SplitD.e1 s).injective (Subtype.ext hij)
      subst b
      rw [(zd t).2 i, (zd (SplitD.i1 s)).2 a]
    · have hi := ((SplitD.e1 s) a).2
      have hj := ((SplitD.e1 s) b).2
      rw [eq i j]
      simp [rule, splitCell, hA, hij, hi, hj, evalCell, i, j, toKey]
  · intro a b hA
    let i := ((SplitD.e2 s) a).1
    let j := ((SplitD.e2 s) b).1
    change Dec.nd D t i j = true at hA
    change signing src t i j = signing src (SplitD.i2 s) a b
    by_cases hij : i = j
    · have hab : a = b := (SplitD.e2 s).injective (Subtype.ext hij)
      subst b
      rw [(zd t).2 i, (zd (SplitD.i2 s)).2 a]
    · have hj := ((SplitD.e2 s) b).2
      by_cases hiw : i = (SplitD.w s)
      · have haw : a = (SplitD.w2 s) := (SplitD.e2 s).injective (Subtype.ext (hiw.trans hw2.symm))
        have hjw : j ≠ (SplitD.w s) := fun h => hij (hiw.trans h.symm)
        have hjF : (SplitD.inX s) j = false := hj.resolve_left hjw
        have hjL : ¬ ((SplitD.inX s) j = true ∨ j = (SplitD.w s)) := by simp [hjF, hjw]
        rw [eq i j]
        have hiL : SplitD.inX s i = true ∨ i = SplitD.w s := Or.inr hiw
        have hfalse : ¬ Dec.nd D t i j = false := by simp [hA]
        rw [rule, splitCell, if_neg hfalse, if_neg hij, dif_pos hiL, dif_neg hjL]
        have eb := inverse_at_value (SplitD.e2 s) b ((SplitD.e2 s) b).2
        simpa only [evalCell, toKey, j, eb] using
          congrArg (fun x => signing src (SplitD.i2 s) x b) haw.symm
      · have hiF : SplitD.inX s i = false := ((SplitD.e2 s) a).2.resolve_left hiw
        have hiL : ¬ ((SplitD.inX s) i = true ∨ i = (SplitD.w s)) := by simp [hiF, hiw]
        rw [eq i j]
        have ea := inverse_at_value (SplitD.e2 s) a ((SplitD.e2 s) a).2
        simp [rule, splitCell, hA, hij, hiL, hj, evalCell, i, j, toKey, ea]
  · intro a b hiw hjw hA
    let i := ((SplitD.e2 s) a).1
    let j := ((SplitD.e1 s) b).1
    change i ≠ (SplitD.w s) at hiw
    change j ≠ (SplitD.w s) at hjw
    change Dec.nd D t i j = true at hA
    change signing src t i j = signing src (SplitD.i1 s) (SplitD.w1 s) b * signing src (SplitD.i2 s) a (SplitD.w2 s)
    have hiF : SplitD.inX s i = false := ((SplitD.e2 s) a).2.resolve_left hiw
    have hjT : SplitD.inX s j = true := ((SplitD.e1 s) b).2.resolve_right hjw
    have hij : i ≠ j := by
      intro he
      rw [he, hjT] at hiF
      contradiction
    have hiL : ¬ ((SplitD.inX s) i = true ∨ i = (SplitD.w s)) := by simp [hiF, hiw]
    have hjR : ¬ (j = (SplitD.w s) ∨ (SplitD.inX s) j = false) := by simp [hjT, hjw]
    rw [eq i j]
    have ea := inverse_at_value (SplitD.e2 s) a ((SplitD.e2 s) a).2
    have eb := inverse_at_value (SplitD.e1 s) b ((SplitD.e1 s) b).2
    simp [rule, splitCell, hA, hij, hiL, hjR, evalCell, value_multiply, i, j, toKey, ea, eb]

private theorem node_correct {m : ℕ} {D : Dec m} {src : ∀ t, Source D t}
    {res : Fin (Dec.N D) → List Bool} (hs : ∀ t, SourceOK res t (src t))
    (diag : ∀ t i, Dec.nd D t i i = true) (t : Fin (Dec.N D)) :
    (Dec.sz D t ≤ 3 ∧ sgn (Dec.nd D t) (signing src t) ∧ Matrix.det (signing src t) = matchings (Dec.nd D t) ∧
      ∀ i, signing src t i i = 1) ∨
    (is2SC (Dec.nd D t) ∧ ∃ S, sgn (Dec.nd D t) S ∧ res t = true :: encS S ∧
      signing src t = fun i j => S i i * S i j) ∨ tcCase (Dec.nd D) (signing src) t := by
  cases hsrc : src t with
  | small S =>
    have h := hs t
    rw [hsrc] at h
    obtain ⟨hsmall, hS, hdet, hdiag⟩ := h
    have eq : signing src t = S := by
      funext i j
      rw [signing_eq hs t i j, hsrc]
      exact value_signOf (sign_values hS i j)
    exact Or.inl (eq.symm ▸ ⟨hsmall, hS, hdet, hdiag⟩)
  | brace S =>
    have h := hs t
    rw [hsrc] at h
    obtain ⟨hbrace, hS, henc⟩ := h
    refine Or.inr (Or.inl ⟨hbrace, S, hS, henc, ?_⟩)
    funext i j
    rw [signing_eq hs t i j, hsrc]
    change value (multiply (signOf (S i i)) (signOf (S i j))) = _
    rw [value_multiply, value_signOf (sign_values hS i i), value_signOf (sign_values hS i j)]
  | split s => exact Or.inr (Or.inr (split_correct hs diag hsrc))

private abbrev BlockPair {m : ℕ} (D : Dec m) (i j : Fin m) :=
  Σ c : Fin (Dec.r D), {p : Fin (Dec.sz D (Dec.sid D c)) × Fin (Dec.sz D (Dec.sid D c)) //
    Dec.emb D c p.1 = i ∧ Dec.emb D c p.2 = j}

private def pairKey {m : ℕ} {D : Dec m} {i j : Fin m} (p : BlockPair D i j) : Address :=
  key (D := D) (Dec.sid D p.1) p.2.1.1 p.2.1.2

private noncomputable def matrixKey {m : ℕ} (D : Dec m) (i j : Fin m) : Option Address := by
  classical
  exact if h : Nonempty (BlockPair D i j) then some (pairKey (Classical.choice h)) else none

private theorem matrixKey_block {m : ℕ} {A : Fin m → Fin m → Bool} {D : Dec m}
    (hD : Valid A D) (c : Fin (Dec.r D)) (a b : Fin (Dec.sz D (Dec.sid D c))) :
    matrixKey D (Dec.emb D c a) (Dec.emb D c b) = some (key (D := D) (Dec.sid D c) a b) := by
  classical
  have h : Nonempty (BlockPair D (Dec.emb D c a) (Dec.emb D c b)) := ⟨⟨c, ⟨(a, b), rfl, rfl⟩⟩⟩
  have unique (p : BlockPair D (Dec.emb D c a) (Dec.emb D c b)) :
      pairKey p = key (D := D) (Dec.sid D c) a b := by
    obtain ⟨c', ⟨⟨a', b'⟩, ha, hb⟩⟩ := p
    have hc : c' = c := hD.2.2.2.2.1 c' c a' a ha
    subst c'
    have ea : a' = a := (Dec.emb D c).injective ha
    have eb : b' = b := (Dec.emb D c).injective hb
    subst a'
    subst b'
    rfl
  simp [matrixKey, h, unique]

private def outputCell (k : Option Address) (positive : Bool) : Out :=
  match k with
  | none => .literal false
  | some k => .test k positive

private noncomputable def build {m : ℕ} {D : Dec m} (src : ∀ t, Source D t) : Plan :=
  ⟨blocks src, .literal true ::
     ((natE m ++ natE (2 * m)).map Out.literal ++
       (List.ofFn fun (i : Fin m) =>
         List.ofFn fun (j : Fin (2 * m)) =>
           if h : j.1 < m then outputCell (matrixKey D i ⟨j.1, h⟩) true
           else outputCell (matrixKey D i ⟨j.1 - m, by omega⟩) false).flatten)⟩

private noncomputable def globalSign {m : ℕ} {D : Dec m} (src : ∀ t, Source D t)
    (i j : Fin m) : ℤ :=
  value ((matrixKey D i j).bind (lookup (evaluate (blocks src))))

private theorem out_matches (tab : Table) (k : Option Address) (pos : Bool) :
    (match outputCell k pos with
      | .literal b => b
      | .test idx b => lookup tab idx == some b) =
      decide (value (k.bind (lookup tab)) = if pos then (1 : ℤ) else -1) := by
  cases k with
  | none => cases pos <;> rfl
  | some k => exact test_value (lookup tab k) pos

private theorem build_output {m : ℕ} {D : Dec m} (src : ∀ t, Source D t) :
    run (build src) = true :: encS (globalSign src) := by
  let out : Out → Bool := fun
    | .literal b => b
    | .test k b => lookup (evaluate (blocks src)) k == some b
  let cells (i : Fin m) (j : Fin (2 * m)) : Out :=
    if h : j.1 < m then outputCell (matrixKey D i ⟨j.1, h⟩) true
    else outputCell (matrixKey D i ⟨j.1 - m, by omega⟩) false
  let bits (i : Fin m) (j : Fin (2 * m)) : Bool :=
    if h : j.1 < m then decide (globalSign src i ⟨j.1, h⟩ = 1)
    else decide (globalSign src i ⟨j.1 - m, by omega⟩ = -1)
  have hcell (i : Fin m) (j : Fin (2 * m)) : out (cells i j) = bits i j := by
    dsimp only [cells, bits]
    split_ifs with h
    · exact out_matches (evaluate (blocks src)) (matrixKey D i ⟨j.1, h⟩) true
    · exact out_matches (evaluate (blocks src)) (matrixKey D i ⟨j.1 - m, by omega⟩) false
  have hrow (i : Fin m) : (List.ofFn (cells i)).map out = List.ofFn (bits i) := by
    simp only [List.map_ofFn, Function.comp_def, hcell]
  have hmat : ((List.ofFn fun i => List.ofFn (cells i)).flatten).map out =
      (List.ofFn fun i => List.ofFn (bits i)).flatten := by
    simp only [List.map_flatten, List.map_ofFn, Function.comp_def, hrow]
  have hhead : ((natE m ++ natE (2 * m)).map Out.literal).map out =
      natE m ++ natE (2 * m) := by
    rw [List.map_map]
    exact List.map_id _
  change true :: (((natE m ++ natE (2 * m)).map Out.literal ++
    (List.ofFn fun i => List.ofFn (cells i)).flatten).map out) = true :: encode bits
  rw [List.map_append, hhead, hmat]
  simp only [encode, natE, List.append_assoc]

private theorem global_zero {m : ℕ} {A : Fin m → Fin m → Bool} {D : Dec m}
    {src : ∀ t, Source D t} {res : Fin (Dec.N D) → List Bool}
    (hD : Valid A D) (hs : ∀ t, SourceOK res t (src t)) {i j : Fin m}
    (hA : A i j = false) : globalSign src i j = 0 := by
  classical
  unfold globalSign matrixKey
  split
  next hb =>
    have zero (p : BlockPair D i j) :
        value (lookup (evaluate (blocks src)) (pairKey p)) = 0 := by
      obtain ⟨c, ⟨⟨a, b⟩, ha, hb'⟩⟩ := p
      change signing src (Dec.sid D c) a b = 0
      apply (signing_zero_diag hs hD.2.2.2.2.2.1 (Dec.sid D c)).1
      rw [hD.2.2.1 c]
      simpa only [ha, hb'] using hA
    exact zero (Classical.choice hb)
  next =>
    rfl

private def dispatch (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s => match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

-- The first machine isolates the packet records in a standard list encoding.
private def packet (xs : List (List Bool)) : List Bool :=
  (xs.map fun x => delimit (x.flatMap fun b => [true, b, false])).flatten

def H1 : Prop :=
  ∃ unpack : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id unpack) ∧
    ∀ (ctx : List Bool) (qs : List (List Bool)),
      unpack (pack ctx qs) = true :: packet (ctx :: qs)

-- The second machine selects source cases and writes the block instructions.
-- It can search for small signs over at most six off-diagonal entries.
def H2 : Prop :=
  ∃ prep : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id prep) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool) (D : Dec m), Valid A D →
      ∀ res : Fin (Dec.N D) → List Bool, ResultOK D res →
      ((∃ t, BadNode D res t) →
        prep (packet (encD A D :: List.ofFn res)) = false :: false :: true :: encode A) ∧
      ((∀ t, ¬ BadNode D res t) →
        ∃ src : ∀ t, Source D t, (∀ t, SourceOK res t (src t)) ∧
          prep (packet (encD A D :: List.ofFn res)) = true :: planBits (build src))

-- The last machine evaluates blocks in reverse list order.
-- All cells in a block read the table before that block was installed.
def H3 : Prop :=
  ∃ eval : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id eval) ∧
    ∀ p : Plan, eval (planBits p) = run p

theorem main : H1 → H2 → H3 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨unpack, ⟨hu⟩, hunpack⟩ ⟨prep, ⟨hp⟩, hprep⟩ ⟨ev, ⟨he⟩, hev⟩
  obtain ⟨hstage⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hp he
  refine ⟨dispatch unpack (dispatch prep ev),
    OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hu hstage, ?_⟩
  intro m A D _ _ _ _ hD res hr
  have hun := hunpack (encD A D) (List.ofFn res)
  obtain ⟨hfail, hgood⟩ := hprep m A D hD res hr
  refine ⟨?_, ?_⟩
  · intro h
    simp [dispatch, hun, hfail h]
  · intro h
    obtain ⟨src, hs, hcode⟩ := hgood
      (fun t bad => bad.elim (h t).1 (h t).2)
    refine ⟨signing src, globalSign src, node_correct hs hD.2.2.2.2.2.1,
      fun _ _ => global_zero hD hs, ?_, ?_⟩
    · intro c a b
      rw [globalSign, matrixKey_block hD c a b]
      rfl
    · simp only [dispatch, hun, hcode]
      rw [hev, build_output]

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
