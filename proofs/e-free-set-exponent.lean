import OMAStatements.S_e_free_set_exponent

-- Problem: Largest free (collinear) sets in planar graphs: exponent between 1/2 and 0.9859
-- Source: https://arxiv.org/abs/2403.17090
-- Credit: @Qwert-ly

namespace FreeSetProof

open OMA.S_e_free_set_exponent

/-! ### Section 1: Concrete 10-vertex triangulation T₁ (dual of 15-vertex Tutte fragment + outer vertex) -/

def triVerts (i : Fin 16) : Fin 10 × Fin 10 × Fin 10 :=
  match i.val with
  | 0  => (1, 2, 3)
  | 1  => (2, 0, 6)
  | 2  => (1, 7, 0)
  | 3  => (2, 4, 3)
  | 4  => (6, 4, 2)
  | 5  => (7, 1, 8)
  | 6  => (8, 1, 5)
  | 7  => (1, 3, 5)
  | 8  => (0, 7, 6)
  | 9  => (6, 7, 9)
  | 10 => (4, 6, 9)
  | 11 => (4, 9, 5)
  | 12 => (9, 8, 5)
  | 13 => (8, 9, 7)
  | 14 => (5, 3, 4)
  | _  => (0, 1, 2)

def inTri (i : Fin 16) (v : Fin 10) : Bool :=
  let t := triVerts i
  v == t.1 || v == t.2.1 || v == t.2.2

def markedIdx (m : Fin 9) : Fin 16 :=
  match m.val with
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 13
  | _ => 14

def isMarked (i : Fin 16) : Bool :=
  (List.finRange 9).any (fun m => markedIdx m == i)

/-- For each marked triangle `i`, `topNbr i` is the dual neighbor across its designated top edge
`(t.2.1, t.2.2)`. -/
def topNbr (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => 3
  | 4  => 3
  | 5  => 6
  | 6  => 7
  | 8  => 9
  | 10 => 9
  | 12 => 6
  | 13 => 9
  | 14 => 3
  | _  => 15

def t1AdjB (u v : Fin 10) : Bool :=
  u != v && (List.finRange 16).any (fun i => inTri i u && inTri i v)

def dualAdjB (i j : Fin 16) : Bool :=
  i != j && ((List.finRange 10).filter (fun v => inTri i v && inTri j v)).length == 2

def t1Graph : SimpleGraph (Fin 10) where
  Adj u v := t1AdjB u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

/-! #### 1.1 Basic structural facts about T₁ verified by `decide` -/

lemma triVerts_distinct : ∀ i : Fin 16,
    (triVerts i).1 ≠ (triVerts i).2.1 ∧
    (triVerts i).2.1 ≠ (triVerts i).2.2 ∧
    (triVerts i).2.2 ≠ (triVerts i).1 := by
  decide

lemma edge_shared_by_two : ∀ u v : Fin 10, t1AdjB u v = true →
    ((List.finRange 16).filter (fun i => inTri i u && inTri i v)).length = 2 := by
  decide

lemma marked_topEdge_dual : ∀ m : Fin 9,
    let i := markedIdx m
    let t := triVerts i
    dualAdjB i (topNbr i) = true ∧
    inTri (topNbr i) t.2.1 = true ∧
    inTri (topNbr i) t.2.2 = true ∧
    inTri (topNbr i) t.1 = false := by
  decide

lemma marked_lt_15 : ∀ m : Fin 9, (markedIdx m).val < 15 := by decide

lemma markedIdx_inj : Function.Injective markedIdx := by decide

lemma isMarked_iff_exists (i : Fin 16) : isMarked i = true ↔ ∃ m : Fin 9, markedIdx m = i := by
  revert i; decide

/-- 4-connectivity of T₁ via 8-step reachability avoiding any triangle `triVerts i`. -/
def reachAvoidStep (i : Fin 16) (s : Fin 10 → Bool) (u : Fin 10) : Bool :=
  s u || (!inTri i u && (List.finRange 10).any (fun w => s w && t1AdjB w u))

def reachAvoid (i : Fin 16) (u : Fin 10) : ℕ → Fin 10 → Bool
  | 0, w => w == u
  | n + 1, w => reachAvoidStep i (reachAvoid i u n) w

lemma t1_four_connected_bool : ∀ i : Fin 16, ∀ u v : Fin 10,
    inTri i u = false → inTri i v = false → reachAvoid i u 8 v = true := by
  decide

/-- Every triangle `i ≠ 15` contains at least one inner vertex (`v.val ≥ 3`). -/
lemma inner_tri_has_inner_vert : ∀ i : Fin 16, i ≠ 15 →
    (List.finRange 10).any (fun v => inTri i v && decide (3 ≤ v.val)) = true := by
  decide

/-- Every outer vertex `0, 1, 2` of T₁ has at least one neighbor in `3..9`. -/
lemma outer_vert_has_inner_nbr : ∀ b : Fin 3,
    (List.finRange 10).any (fun v => decide (3 ≤ v.val) && t1AdjB ⟨b.val, by omega⟩ v) = true := by
  decide

/-! #### 1.2 Tutte fragment path-weight theorem (`10 * g + 9 * b ≤ 87` / `78`) -/

def nodeWeight (v : Fin 16) (prev next : Fin 16) : ℕ :=
  if isMarked v then
    if prev == topNbr v || next == topNbr v then 10 else 9
  else 0

def pathWeightAux (prev : Fin 16) : List (Fin 16) → ℕ
  | [] => 0
  | [v] => nodeWeight v prev 15
  | v :: w :: rest => nodeWeight v prev w + pathWeightAux v (w :: rest)

def pathWeight (p : List (Fin 16)) : ℕ :=
  pathWeightAux 15 p

/-- Bitmask DFS checker verifying that every simple path in `F` (vertices `0..14`) from `cur` to
`target` (entered from `prev`, having visited `vis` and accumulated weight `acc`) satisfies
total weight `≤ bound`. -/
def checkPaths (cur target prev : Fin 16) (vis acc bound : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if cur == target then
      decide (acc + nodeWeight cur prev 15 ≤ bound)
    else
      (List.finRange 15).all fun nxt15 =>
        let nxt : Fin 16 := nxt15.castSucc
        if dualAdjB cur nxt && ((vis >>> nxt.val) &&& 1 == 0) then
          checkPaths nxt target cur (vis ||| (1 <<< nxt.val))
            (acc + nodeWeight cur prev nxt) bound fuel
        else true

lemma checkPaths_sound : ∀ (fuel : ℕ) (cur target prev : Fin 16) (vis acc bound : ℕ)
    (p : List (Fin 16)),
    checkPaths cur target prev vis acc bound fuel = true →
    p.Nodup →
    (∀ x ∈ p, x.val < 15) →
    p.head? = some cur →
    p.getLast? = some target →
    (∀ x ∈ p, x ≠ cur → ((vis >>> x.val) &&& 1) = 0) →
    p.IsChain (fun a b => dualAdjB a b = true) →
    acc + pathWeightAux prev p ≤ bound := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur target prev vis acc bound p hchk
    simp [checkPaths] at hchk
  | succ fuel ih =>
    intro cur target prev vis acc bound p hchk hnd hlt hhead hlast Hvis hchain
    simp only [checkPaths] at hchk
    by_cases hct : cur = target
    · subst hct
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
      cases p with
      | nil => simp at hhead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil =>
          simpa [pathWeightAux] using hchk
        | cons b rest' =>
          have hmem : a ∈ b :: rest' := by
            rw [List.getLast?_cons_cons] at hlast
            exact List.mem_of_getLast? hlast
          exact absurd hmem (List.nodup_cons.mp hnd).1
    · have hbeq : (cur == target) = false := beq_false_of_ne hct
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
      cases p with
      | nil => simp at hhead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil =>
          simp at hlast
          exact absurd hlast hct
        | cons b rest' =>
          have hnd_cons := List.nodup_cons.mp hnd
          have hchain_cons := List.isChain_cons_cons.mp hchain
          have hlt_b : b.val < 15 := hlt b (by simp)
          have hba : b ≠ a := fun h => hnd_cons.1 (h ▸ List.mem_cons_self)
          have hvis_b : ((vis >>> b.val) &&& 1) = 0 := Hvis b (by simp) hba
          have hsub := hchk ⟨b.val, hlt_b⟩ (List.mem_finRange _)
          have hcast : (⟨b.val, hlt_b⟩ : Fin 15).castSucc = b := by ext; rfl
          simp only [hcast, hchain_cons.1, hvis_b, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hsub
          have hrec := ih b target a (vis ||| (1 <<< b.val)) (acc + nodeWeight a prev b) bound
            (b :: rest') hsub hnd_cons.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
            rfl (by simpa [List.getLast?_cons_cons] using hlast)
            (fun x hx hxb => by
              have hxa : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
              have hx0 : ((vis >>> x.val) &&& 1) = 0 := Hvis x (List.mem_cons_of_mem _ hx) hxa
              have hbit : (((1 <<< b.val) >>> x.val) &&& 1) = 0 := by
                have hne : b.val ≠ x.val := fun h => hxb (Fin.ext h.symm)
                rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
                by_cases hbx : x.val < b.val
                · have h1 : 2 ^ x.val ∣ 2 ^ b.val := Nat.pow_dvd_pow 2 (by omega)
                  have h2 : 2 ^ b.val / 2 ^ x.val = 2 ^ (b.val - x.val) :=
                    Nat.pow_div (by omega) (by norm_num)
                  rw [one_mul, h2]
                  have hge : 1 ≤ b.val - x.val := by omega
                  have heven : 2 ∣ 2 ^ (b.val - x.val) := dvd_pow_self 2 (by omega)
                  rw [Nat.and_one_is_mod]
                  exact Nat.mod_eq_zero_of_dvd heven
                · have hlt' : 2 ^ b.val < 2 ^ x.val := Nat.pow_lt_pow_right (by norm_num) (by omega)
                  rw [one_mul, Nat.div_eq_of_lt hlt']
                  simp
              rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hx0, hbit]
              rfl)
            hchain_cons.2
          simpa [pathWeightAux, Nat.add_assoc] using hrec

lemma checkPaths_0_1 : checkPaths 0 1 15 (1 <<< 0) 0 87 16 = true := by decide
lemma checkPaths_1_0 : checkPaths 1 0 15 (1 <<< 1) 0 87 16 = true := by decide
lemma checkPaths_0_2 : checkPaths 0 2 15 (1 <<< 0) 0 87 16 = true := by decide
lemma checkPaths_2_0 : checkPaths 2 0 15 (1 <<< 2) 0 87 16 = true := by decide
lemma checkPaths_1_2 : checkPaths 1 2 15 (1 <<< 1) 0 78 16 = true := by decide
lemma checkPaths_2_1 : checkPaths 2 1 15 (1 <<< 2) 0 78 16 = true := by decide

lemma tutte_path_bound_good {s e : Fin 16} (hse : (s = 0 ∧ e = 1) ∨ (s = 1 ∧ e = 0) ∨
    (s = 0 ∧ e = 2) ∨ (s = 2 ∧ e = 0))
    (p : List (Fin 16)) (hnd : p.Nodup) (hlt : ∀ x ∈ p, x.val < 15)
    (hhead : p.head? = some s) (hlast : p.getLast? = some e)
    (hchain : p.IsChain (fun a b => dualAdjB a b = true)) :
    pathWeight p ≤ 87 := by
  have hvis : ∀ (s : Fin 16) (x : Fin 16), x ≠ s → (((1 <<< s.val) >>> x.val) &&& 1) = 0 := by
    intro s x hxs
    have hne : s.val ≠ x.val := fun h => hxs (Fin.ext h.symm)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    by_cases hlt' : x.val < s.val
    · rw [Nat.pow_div (by omega) (by norm_num), Nat.and_one_is_mod]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
      simp
  rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [pathWeight] using checkPaths_sound 16 0 1 15 (1 <<< 0) 0 87 p
      checkPaths_0_1 hnd hlt hhead hlast (fun x _ hx => hvis 0 x hx) hchain
  · simpa [pathWeight] using checkPaths_sound 16 1 0 15 (1 <<< 1) 0 87 p
      checkPaths_1_0 hnd hlt hhead hlast (fun x _ hx => hvis 1 x hx) hchain
  · simpa [pathWeight] using checkPaths_sound 16 0 2 15 (1 <<< 0) 0 87 p
      checkPaths_0_2 hnd hlt hhead hlast (fun x _ hx => hvis 0 x hx) hchain
  · simpa [pathWeight] using checkPaths_sound 16 2 0 15 (1 <<< 2) 0 87 p
      checkPaths_2_0 hnd hlt hhead hlast (fun x _ hx => hvis 2 x hx) hchain

lemma tutte_path_bound_bad {s e : Fin 16} (hse : (s = 1 ∧ e = 2) ∨ (s = 2 ∧ e = 1))
    (p : List (Fin 16)) (hnd : p.Nodup) (hlt : ∀ x ∈ p, x.val < 15)
    (hhead : p.head? = some s) (hlast : p.getLast? = some e)
    (hchain : p.IsChain (fun a b => dualAdjB a b = true)) :
    pathWeight p ≤ 78 := by
  have hvis : ∀ (s : Fin 16) (x : Fin 16), x ≠ s → (((1 <<< s.val) >>> x.val) &&& 1) = 0 := by
    intro s x hxs
    have hne : s.val ≠ x.val := fun h => hxs (Fin.ext h.symm)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    by_cases hlt' : x.val < s.val
    · rw [Nat.pow_div (by omega) (by norm_num), Nat.and_one_is_mod]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
      simp
  rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [pathWeight] using checkPaths_sound 16 1 2 15 (1 <<< 1) 0 78 p
      checkPaths_1_2 hnd hlt hhead hlast (fun x _ hx => hvis 1 x hx) hchain
  · simpa [pathWeight] using checkPaths_sound 16 2 1 15 (1 <<< 2) 0 78 p
      checkPaths_2_1 hnd hlt hhead hlast (fun x _ hx => hvis 2 x hx) hchain

/-! #### 1.3 Pure integer exponent separation: `log (871/100) / log 9 < 68/69 < log 22 / log 23` -/

lemma exp_lt_bound : Real.log (871 / 100 : ℝ) / Real.log 9 < Real.log 22 / Real.log 23 := by
  have h1 : (871 : ℝ) ^ 69 < 9 ^ 68 * 100 ^ 69 := by norm_num
  have h2 : (23 : ℝ) ^ 68 < 22 ^ 69 := by norm_num
  have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hl23 : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have h_left : Real.log (871 / 100 : ℝ) / Real.log 9 < 68 / 69 := by
    rw [div_lt_div_iff₀ hl9 (by norm_num : (0 : ℝ) < 69)]
    have hpow : ((871 / 100 : ℝ) ^ (69 : ℕ)) < (9 : ℝ) ^ (68 : ℕ) := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      exact h1
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have h_right : (68 / 69 : ℝ) < Real.log 22 / Real.log 23 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 69) hl23]
    have hlog := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  exact h_left.trans h_right

/-! ### Section 2: Elementary 2D Triangle Geometry (`det`, barycentric coords, `triInt`, `triClosed`) -/

abbrev Pt := ℝ × ℝ

def det (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def triInt (a b c : Pt) : Set Pt :=
  {p | (0 < det a b p ∧ 0 < det b c p ∧ 0 < det c a p) ∨
       (det a b p < 0 ∧ det b c p < 0 ∧ det c a p < 0)}

def triClosed (a b c : Pt) : Set Pt :=
  {p | (0 ≤ det a b p ∧ 0 ≤ det b c p ∧ 0 ≤ det c a p) ∨
       (det a b p ≤ 0 ∧ det b c p ≤ 0 ∧ det c a p ≤ 0)}

def triBd (a b c : Pt) : Set Pt :=
  segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a

def triExt (a b c : Pt) : Set Pt :=
  (triClosed a b c)ᶜ

lemma det_sum (a b c p : Pt) : det a b p + det b c p + det c a p = det a b c := by
  simp [det]; ring

lemma det_swap (a b c : Pt) : det b a c = -det a b c := by
  simp [det]; ring

lemma det_swap_bc (a b c : Pt) : det a c b = -det a b c := by
  simp [det]; ring

lemma det_cyc (a b c : Pt) : det b c a = det a b c := by
  simp [det]; ring

lemma det_self_left (a b : Pt) : det a a b = 0 := by simp [det]
lemma det_self_right (a b : Pt) : det a b b = 0 := by simp [det]; ring
lemma det_self_outer (a b : Pt) : det a b a = 0 := by simp [det]

lemma left_not_mem_openSegment {a b : Pt} (h : a ≠ b) : a ∉ openSegment ℝ a b := by
  rintro ⟨r, s, _, hs, hrs, hEq⟩
  apply h
  ext
  · have h1 := congrArg Prod.fst hEq; simp [Prod.smul_def] at h1
    have hmul : s * (b.1 - a.1) = 0 := by linear_combination h1 - a.1 * hrs
    rcases mul_eq_zero.mp hmul with hs0 | hba
    · linarith
    · linarith
  · have h2 := congrArg Prod.snd hEq; simp [Prod.smul_def] at h2
    have hmul : s * (b.2 - a.2) = 0 := by linear_combination h2 - a.2 * hrs
    rcases mul_eq_zero.mp hmul with hs0 | hba
    · linarith
    · linarith

lemma right_not_mem_openSegment {a b : Pt} (h : a ≠ b) : b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_not_mem_openSegment h.symm

lemma det_affine (a b p q : Pt) (r s : ℝ) (hrs : r + s = 1) :
    det a b (r • p + s • q) = r * det a b p + s * det a b q := by
  have hs : s = 1 - r := by linarith
  subst hs
  simp [det, Prod.smul_def]
  ring

lemma det_openSegment_eq_zero {a b p : Pt} (hp : p ∈ openSegment ℝ a b) : det a b p = 0 := by
  rcases hp with ⟨r, s, _, _, hrs, rfl⟩
  rw [det_affine a b a b r s hrs, det_self_outer, det_self_right]
  ring

lemma det_segment_eq_zero {a b p : Pt} (hp : p ∈ segment ℝ a b) : det a b p = 0 := by
  rcases hp with ⟨r, s, _, _, hrs, rfl⟩
  rw [det_affine a b a b r s hrs, det_self_outer, det_self_right]
  ring

lemma triInt_iff_pos {a b c p : Pt} (h : 0 < det a b c) :
    p ∈ triInt a b c ↔ 0 < det a b p ∧ 0 < det b c p ∧ 0 < det c a p := by
  constructor
  · rintro (hpos | hneg)
    · exact hpos
    · have hsum := det_sum a b c p
      linarith
  · exact Or.inl

lemma triClosed_iff_pos {a b c p : Pt} (h : 0 < det a b c) :
    p ∈ triClosed a b c ↔ 0 ≤ det a b p ∧ 0 ≤ det b c p ∧ 0 ≤ det c a p := by
  constructor
  · rintro (hpos | hneg)
    · exact hpos
    · have hsum := det_sum a b c p
      linarith
  · exact Or.inl

lemma triInt_subset_triClosed (a b c : Pt) : triInt a b c ⊆ triClosed a b c := by
  rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨h1.le, h2.le, h3.le⟩
  · exact Or.inr ⟨h1.le, h2.le, h3.le⟩

lemma bary_coords {a b c p : Pt} (hd : det a b c ≠ 0) :
    let l0 := det b c p / det a b c
    let l1 := det c a p / det a b c
    let l2 := det a b p / det a b c
    l0 + l1 + l2 = 1 ∧
    p.1 = l0 * a.1 + l1 * b.1 + l2 * c.1 ∧
    p.2 = l0 * a.2 + l1 * b.2 + l2 * c.2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd]
    linarith [det_sum a b c p]
  · field_simp [hd]
    simp only [det]
    ring
  · field_simp [hd]
    simp only [det]
    ring

lemma det_bary {a b c p u v : Pt} (hd : det a b c ≠ 0) :
    det u v p =
      (det b c p / det a b c) * det u v a +
      (det c a p / det a b c) * det u v b +
      (det a b p / det a b c) * det u v c := by
  have ⟨hsum, hx, hy⟩ := bary_coords (p := p) hd
  generalize hl0 : det b c p / det a b c = l0 at hsum hx hy ⊢
  generalize hl1 : det c a p / det a b c = l1 at hsum hx hy ⊢
  generalize hl2 : det a b p / det a b c = l2 at hsum hx hy ⊢
  have h1 : p.1 - u.1 = l0 * (a.1 - u.1) + l1 * (b.1 - u.1) + l2 * (c.1 - u.1) := by
    calc p.1 - u.1 = p.1 - (l0 + l1 + l2) * u.1 := by rw [hsum, one_mul]
      _ = _ := by rw [hx]; ring
  have h2 : p.2 - u.2 = l0 * (a.2 - u.2) + l1 * (b.2 - u.2) + l2 * (c.2 - u.2) := by
    calc p.2 - u.2 = p.2 - (l0 + l1 + l2) * u.2 := by rw [hsum, one_mul]
      _ = _ := by rw [hy]; ring
  simp only [det]
  rw [h1, h2]
  ring

lemma det_nonpos_on_triClosed {a b c p u v : Pt} (hd : 0 < det a b c)
    (hp : p ∈ triClosed a b c) (ha : det u v a ≤ 0) (hb : det u v b ≤ 0) (hc : det u v c ≤ 0) :
    det u v p ≤ 0 := by
  have ⟨h1, h2, h3⟩ := (triClosed_iff_pos hd).mp hp
  rw [det_bary (a := a) (b := b) (c := c) hd.ne']
  have hl0 : 0 ≤ det b c p / det a b c := div_nonneg h2 hd.le
  have hl1 : 0 ≤ det c a p / det a b c := div_nonneg h3 hd.le
  have hl2 : 0 ≤ det a b p / det a b c := div_nonneg h1 hd.le
  nlinarith

lemma det_pos_on_triInt_of_nonneg {a b c p u v : Pt} (hd : 0 < det a b c)
    (hp : p ∈ triInt a b c)
    (ha : 0 ≤ det u v a) (hb : 0 ≤ det u v b) (hc : 0 ≤ det u v c)
    (hne : 0 < det u v a ∨ 0 < det u v b ∨ 0 < det u v c) :
    0 < det u v p := by
  have ⟨h1, h2, h3⟩ := (triInt_iff_pos hd).mp hp
  rw [det_bary (a := a) (b := b) (c := c) hd.ne']
  have hl0 : 0 < det b c p / det a b c := div_pos h2 hd
  have hl1 : 0 < det c a p / det a b c := div_pos h3 hd
  have hl2 : 0 < det a b p / det a b c := div_pos h1 hd
  rcases hne with h | h | h <;> nlinarith

lemma det_neg_on_triInt_of_nonpos {a b c p u v : Pt} (hd : 0 < det a b c)
    (hp : p ∈ triInt a b c)
    (ha : det u v a ≤ 0) (hb : det u v b ≤ 0) (hc : det u v c ≤ 0)
    (hne : det u v a < 0 ∨ det u v b < 0 ∨ det u v c < 0) :
    det u v p < 0 := by
  have ⟨h1, h2, h3⟩ := (triInt_iff_pos hd).mp hp
  rw [det_bary (a := a) (b := b) (c := c) hd.ne']
  have hl0 : 0 < det b c p / det a b c := div_pos h2 hd
  have hl1 : 0 < det c a p / det a b c := div_pos h3 hd
  have hl2 : 0 < det a b p / det a b c := div_pos h1 hd
  rcases hne with h | h | h <;> nlinarith

lemma openSegment_subset_triInt_of_triClosed_triInt {a b c p q : Pt} (hd : 0 < det a b c)
    (hp : p ∈ triClosed a b c) (hq : q ∈ triInt a b c) :
    openSegment ℝ p q ⊆ triInt a b c := by
  rintro x ⟨r, s, hr, hs, hrs, rfl⟩
  rw [triInt_iff_pos hd] at hq ⊢
  rw [triClosed_iff_pos hd] at hp
  refine ⟨?_, ?_, ?_⟩
  · rw [det_affine a b p q r s hrs]; nlinarith [hp.1, hq.1]
  · rw [det_affine b c p q r s hrs]; nlinarith [hp.2.1, hq.2.1]
  · rw [det_affine c a p q r s hrs]; nlinarith [hp.2.2, hq.2.2]

lemma openSegment_subset_triInt_of_triInt_triClosed {a b c p q : Pt} (hd : 0 < det a b c)
    (hp : p ∈ triInt a b c) (hq : q ∈ triClosed a b c) :
    openSegment ℝ p q ⊆ triInt a b c := by
  rw [openSegment_symm]
  exact openSegment_subset_triInt_of_triClosed_triInt hd hq hp

lemma mem_triClosed_left (a b c : Pt) (hd : 0 < det a b c) : a ∈ triClosed a b c := by
  rw [triClosed_iff_pos hd]
  refine ⟨by rw [det_self_outer], ?_, by rw [det_self_right]⟩
  rw [det_cyc]; exact hd.le

lemma mem_triClosed_mid (a b c : Pt) (hd : 0 < det a b c) : b ∈ triClosed a b c := by
  rw [triClosed_iff_pos hd]
  refine ⟨by rw [det_self_right], by rw [det_self_outer], ?_⟩
  rw [det_cyc, det_cyc]; exact hd.le

lemma mem_triClosed_right (a b c : Pt) (hd : 0 < det a b c) : c ∈ triClosed a b c := by
  rw [triClosed_iff_pos hd]
  exact ⟨hd.le, by rw [det_self_right], by rw [det_self_outer]⟩

/-! ### Section 3: Recursive Planar Triangulation Family `TGraph k` and Planarity -/

def IsPlaneDrawingG {V : Type*} (G : SimpleGraph V) (pos : V → Pt) : Prop :=
  Function.Injective pos ∧
  (∀ u v : V, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
  (∀ u v x y : V, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos x) (pos y)))

inductive InnerVert : ℕ → Type
  | top (k : ℕ) (v : Fin 7) : InnerVert (k + 1)
  | sub (k : ℕ) (m : Fin 9) (w : InnerVert k) : InnerVert (k + 1)
  deriving DecidableEq

abbrev Vert (k : ℕ) := Fin 3 ⊕ InnerVert k

def innerVertZeroEquiv : InnerVert 0 ≃ Empty where
  toFun x := nomatch x
  invFun e := nomatch e
  left_inv x := nomatch x
  right_inv e := nomatch e

def innerVertSuccEquiv (k : ℕ) : InnerVert (k + 1) ≃ Fin 7 ⊕ (Fin 9 × InnerVert k) where
  toFun
    | .top _ v => Sum.inl v
    | .sub _ m w => Sum.inr (m, w)
  invFun
    | Sum.inl v => .top k v
    | Sum.inr (m, w) => .sub k m w
  left_inv
    | .top _ _ => rfl
    | .sub _ _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, _) => rfl

instance instFintypeInnerVert : ∀ k, Fintype (InnerVert k)
  | 0 => Fintype.ofEquiv Empty innerVertZeroEquiv.symm
  | k + 1 =>
    letI := instFintypeInnerVert k
    Fintype.ofEquiv (Fin 7 ⊕ (Fin 9 × InnerVert k)) (innerVertSuccEquiv k).symm

lemma card_innerVert_zero : Fintype.card (InnerVert 0) = 0 := by
  rw [Fintype.card_congr innerVertZeroEquiv]; simp

lemma card_innerVert_succ (k : ℕ) :
    Fintype.card (InnerVert (k + 1)) = 7 + 9 * Fintype.card (InnerVert k) := by
  rw [Fintype.card_congr (innerVertSuccEquiv k)]
  simp [Fintype.card_sum, Fintype.card_prod]

lemma card_innerVert_formula (k : ℕ) : 8 * Fintype.card (InnerVert k) + 7 = 7 * 9 ^ k := by
  induction k with
  | zero => simp [card_innerVert_zero]
  | succ k ih =>
    rw [card_innerVert_succ, pow_succ]
    omega

lemma card_vert_formula (k : ℕ) : 8 * Fintype.card (Vert k) = 7 * 9 ^ k + 17 := by
  have h : Fintype.card (Vert k) = 3 + Fintype.card (InnerVert k) := by
    simp [Vert, Fintype.card_sum]
  have hi := card_innerVert_formula k
  omega

def embTop (k : ℕ) (v : Fin 10) : Vert (k + 1) :=
  if h : v.val < 3 then Sum.inl ⟨v.val, h⟩
  else Sum.inr (InnerVert.top k ⟨v.val - 3, by omega⟩)

lemma embTop_injective (k : ℕ) : Function.Injective (embTop k) := by
  intro u v huv
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
  · simp [embTop, hu, hv] at huv; exact Fin.ext huv
  · simp [embTop, hu, hv] at huv
  · simp [embTop, hu, hv] at huv
  · simp [embTop, hu, hv] at huv; exact Fin.ext (by omega)

def embSub (k : ℕ) (m : Fin 9) : Vert k → Vert (k + 1)
  | Sum.inl ⟨0, _⟩ => embTop k (triVerts (markedIdx m)).1
  | Sum.inl ⟨1, _⟩ => embTop k (triVerts (markedIdx m)).2.1
  | Sum.inl ⟨2, _⟩ => embTop k (triVerts (markedIdx m)).2.2
  | Sum.inr w => Sum.inr (InnerVert.sub k m w)

lemma embSub_injective (k : ℕ) (m : Fin 9) : Function.Injective (embSub k m) := by
  have hd := triVerts_distinct (markedIdx m)
  intro u v huv
  rcases u with ⟨u, hu⟩ | w
  · rcases v with ⟨v, hv⟩ | w'
    · interval_cases u <;> interval_cases v <;> simp only [embSub] at huv
      · rfl
      · exact absurd (embTop_injective k huv) hd.1
      · exact absurd (embTop_injective k huv).symm hd.2.2
      · exact absurd (embTop_injective k huv).symm hd.1
      · rfl
      · exact absurd (embTop_injective k huv) hd.2.1
      · exact absurd (embTop_injective k huv) hd.2.2
      · exact absurd (embTop_injective k huv).symm hd.2.1
      · rfl
    · exfalso
      interval_cases u <;> simp only [embSub, embTop] at huv <;> split_ifs at huv <;> simp at huv
  · rcases v with ⟨v, hv⟩ | w'
    · exfalso
      interval_cases v <;> simp only [embSub, embTop] at huv <;> split_ifs at huv <;> simp at huv
    · simp only [embSub, Sum.inr.injEq, InnerVert.sub.injEq] at huv
      exact congrArg Sum.inr huv.2

def TGraph : (k : ℕ) → SimpleGraph (Vert k)
  | 0 => ⊤
  | k + 1 =>
    let G := TGraph k
    { Adj := fun u v =>
        (∃ a b : Fin 10, t1Graph.Adj a b ∧ embTop k a = u ∧ embTop k b = v) ∨
        (∃ (m : Fin 9) (a b : Vert k), G.Adj a b ∧ embSub k m a = u ∧ embSub k m b = v)
      symm := ⟨fun u v h => by
        rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨m, a, b, hab, rfl, rfl⟩
        · exact Or.inl ⟨b, a, hab.symm, rfl, rfl⟩
        · exact Or.inr ⟨m, b, a, hab.symm, rfl, rfl⟩⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨a, b, hab, ha, hb⟩ | ⟨m, a, b, hab, ha, hb⟩
        · exact t1Graph.ne_of_adj hab (embTop_injective k (ha.trans hb.symm))
        · exact G.ne_of_adj hab (embSub_injective k m (ha.trans hb.symm))⟩ }

/-! #### 3.1 Concrete collinear-free 32×32 grid embedding of T₁ -/

def pos1Z (v : Fin 10) : ℤ × ℤ :=
  match v.val with
  | 0 => (0, 0)
  | 1 => (32, 0)
  | 2 => (0, 32)
  | 3 => (16, 14)
  | 4 => (12, 16)
  | 5 => (17, 10)
  | 6 => (8, 12)
  | 7 => (16, 6)
  | 8 => (19, 5)
  | _ => (14, 10)

def detZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def pos1 (v : Fin 10) : Pt := ((pos1Z v).1, (pos1Z v).2)

lemma det_pos1 (a b c : Fin 10) : det (pos1 a) (pos1 b) (pos1 c) = (detZ (pos1Z a) (pos1Z b) (pos1Z c) : ℝ) := by
  simp [det, detZ, pos1]

lemma pos1Z_injective : Function.Injective pos1Z := by decide

lemma pos1_injective : Function.Injective pos1 := by
  intro u v h
  apply pos1Z_injective
  have h1 : ((pos1Z u).1 : ℝ) = (pos1Z v).1 := congrArg Prod.fst h
  have h2 : ((pos1Z u).2 : ℝ) = (pos1Z v).2 := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

lemma pos1Z_inner_det_pos : ∀ i : Fin 15,
    let t := triVerts i.castSucc
    0 < detZ (pos1Z t.1) (pos1Z t.2.1) (pos1Z t.2.2) := by
  decide

lemma pos1Z_inner_vert_inside : ∀ v : Fin 10, 3 ≤ v.val →
    0 < detZ (pos1Z 0) (pos1Z 1) (pos1Z v) ∧
    0 < detZ (pos1Z 1) (pos1Z 2) (pos1Z v) ∧
    0 < detZ (pos1Z 2) (pos1Z 0) (pos1Z v) := by
  decide

lemma pos1Z_no_collinear_on_edge : ∀ u v w : Fin 10,
    t1AdjB u v = true → w ≠ u → w ≠ v → detZ (pos1Z u) (pos1Z v) (pos1Z w) ≠ 0 := by
  decide

def sepSegZ (u v x y : Fin 10) : Bool :=
  let d1 := detZ (pos1Z u) (pos1Z v) (pos1Z x)
  let d2 := detZ (pos1Z u) (pos1Z v) (pos1Z y)
  let e1 := detZ (pos1Z x) (pos1Z y) (pos1Z u)
  let e2 := detZ (pos1Z x) (pos1Z y) (pos1Z v)
  (0 ≤ d1 && 0 ≤ d2 && (0 < d1 || 0 < d2)) ||
  (d1 ≤ 0 && d2 ≤ 0 && (d1 < 0 || d2 < 0)) ||
  (0 ≤ e1 && 0 ≤ e2 && (0 < e1 || 0 < e2)) ||
  (e1 ≤ 0 && e2 ≤ 0 && (e1 < 0 || e2 < 0))

lemma pos1Z_sep_edges : ∀ u v x y : Fin 10,
    t1AdjB u v = true → t1AdjB x y = true →
    !(u == x && v == y) → !(u == y && v == x) →
    sepSegZ u v x y = true := by
  decide

def sepTriTriZ (i j : Fin 15) : Bool :=
  let t1 := triVerts i.castSucc
  let t2 := triVerts j.castSucc
  let sep := fun (p q : Fin 10) (t : Fin 10 × Fin 10 × Fin 10) =>
    detZ (pos1Z p) (pos1Z q) (pos1Z t.1) ≤ 0 &&
    detZ (pos1Z p) (pos1Z q) (pos1Z t.2.1) ≤ 0 &&
    detZ (pos1Z p) (pos1Z q) (pos1Z t.2.2) ≤ 0
  sep t1.1 t1.2.1 t2 || sep t1.2.1 t1.2.2 t2 || sep t1.2.2 t1.1 t2 ||
  sep t2.1 t2.2.1 t1 || sep t2.2.1 t2.2.2 t1 || sep t2.2.2 t2.1 t1

lemma pos1Z_sep_tris : ∀ i j : Fin 15, i ≠ j → sepTriTriZ i j = true := by
  decide

def sepTriSegZ (i : Fin 15) (u v : Fin 10) : Bool :=
  let t := triVerts i.castSucc
  let sepEdge := fun p q => detZ (pos1Z p) (pos1Z q) (pos1Z u) ≤ 0 && detZ (pos1Z p) (pos1Z q) (pos1Z v) ≤ 0
  let d1 := detZ (pos1Z u) (pos1Z v) (pos1Z t.1)
  let d2 := detZ (pos1Z u) (pos1Z v) (pos1Z t.2.1)
  let d3 := detZ (pos1Z u) (pos1Z v) (pos1Z t.2.2)
  sepEdge t.1 t.2.1 || sepEdge t.2.1 t.2.2 || sepEdge t.2.2 t.1 ||
  (0 ≤ d1 && 0 ≤ d2 && 0 ≤ d3 && (0 < d1 || 0 < d2 || 0 < d3)) ||
  (d1 ≤ 0 && d2 ≤ 0 && d3 ≤ 0 && (d1 < 0 || d2 < 0 || d3 < 0))

lemma pos1Z_sep_tri_seg : ∀ i : Fin 15, ∀ u v : Fin 10,
    t1AdjB u v = true → sepTriSegZ i u v = true := by
  decide

lemma pos1Z_vert_outside_tri : ∀ i : Fin 15, ∀ w : Fin 10,
    let t := triVerts i.castSucc
    detZ (pos1Z t.1) (pos1Z t.2.1) (pos1Z w) ≤ 0 ∨
    detZ (pos1Z t.2.1) (pos1Z t.2.2) (pos1Z w) ≤ 0 ∨
    detZ (pos1Z t.2.2) (pos1Z t.1) (pos1Z w) ≤ 0 := by
  decide

lemma pos1_tri_det_pos (i : Fin 15) :
    let t := triVerts i.castSucc
    0 < det (pos1 t.1) (pos1 t.2.1) (pos1 t.2.2) := by
  dsimp only
  rw [det_pos1]
  exact_mod_cast pos1Z_inner_det_pos i

lemma pos1_isPlaneDrawing : IsPlaneDrawingG t1Graph pos1 := by
  refine ⟨pos1_injective, ?_, ?_⟩
  · intro u v huv w hw
    by_cases hwu : w = u
    · subst hwu
      have hne : pos1 w ≠ pos1 v := fun h => t1Graph.ne_of_adj huv (pos1_injective h)
      exact left_not_mem_openSegment hne hw
    · by_cases hwv : w = v
      · subst hwv
        have hne : pos1 u ≠ pos1 w := fun h => t1Graph.ne_of_adj huv (pos1_injective h)
        exact right_not_mem_openSegment hne hw
      · have h0 := det_openSegment_eq_zero hw
        rw [det_pos1] at h0
        have hneZ := pos1Z_no_collinear_on_edge u v w huv hwu hwv
        exact hneZ (Int.cast_eq_zero.mp h0)
  · intro u v x y huv hxy hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hneq1 : (!(u == x && v == y) : Bool) = true := by
      by_contra hc; simp at hc; exact hne (by rw [hc.1, hc.2])
    have hneq2 : (!(u == y && v == x) : Bool) = true := by
      by_contra hc; simp at hc; exact hne (by rw [hc.1, hc.2, Sym2.eq_swap])
    have hsep := pos1Z_sep_edges u v x y huv hxy hneq1 hneq2
    simp only [sepSegZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
    have hdet_pos : ∀ (a b c d : Fin 10) (q : Pt), q ∈ openSegment ℝ (pos1 c) (pos1 d) →
        0 ≤ detZ (pos1Z a) (pos1Z b) (pos1Z c) → 0 ≤ detZ (pos1Z a) (pos1Z b) (pos1Z d) →
        (0 < detZ (pos1Z a) (pos1Z b) (pos1Z c) ∨ 0 < detZ (pos1Z a) (pos1Z b) (pos1Z d)) →
        0 < det (pos1 a) (pos1 b) q := by
      intro a b c d q ⟨r, s, hr, hs, hrs, hq⟩ h1 h2 hor
      rw [← hq, det_affine (pos1 a) (pos1 b) (pos1 c) (pos1 d) r s hrs, det_pos1, det_pos1]
      have h1' : (0 : ℝ) ≤ detZ (pos1Z a) (pos1Z b) (pos1Z c) := by exact_mod_cast h1
      have h2' : (0 : ℝ) ≤ detZ (pos1Z a) (pos1Z b) (pos1Z d) := by exact_mod_cast h2
      rcases hor with h | h
      · have h' : (0 : ℝ) < detZ (pos1Z a) (pos1Z b) (pos1Z c) := by exact_mod_cast h
        nlinarith
      · have h' : (0 : ℝ) < detZ (pos1Z a) (pos1Z b) (pos1Z d) := by exact_mod_cast h
        nlinarith
    have hdet_neg : ∀ (a b c d : Fin 10) (q : Pt), q ∈ openSegment ℝ (pos1 c) (pos1 d) →
        detZ (pos1Z a) (pos1Z b) (pos1Z c) ≤ 0 → detZ (pos1Z a) (pos1Z b) (pos1Z d) ≤ 0 →
        (detZ (pos1Z a) (pos1Z b) (pos1Z c) < 0 ∨ detZ (pos1Z a) (pos1Z b) (pos1Z d) < 0) →
        det (pos1 a) (pos1 b) q < 0 := by
      intro a b c d q ⟨r, s, hr, hs, hrs, hq⟩ h1 h2 hor
      rw [← hq, det_affine (pos1 a) (pos1 b) (pos1 c) (pos1 d) r s hrs, det_pos1, det_pos1]
      have h1' : (detZ (pos1Z a) (pos1Z b) (pos1Z c) : ℝ) ≤ 0 := by exact_mod_cast h1
      have h2' : (detZ (pos1Z a) (pos1Z b) (pos1Z d) : ℝ) ≤ 0 := by exact_mod_cast h2
      rcases hor with h | h
      · have h' : (detZ (pos1Z a) (pos1Z b) (pos1Z c) : ℝ) < 0 := by exact_mod_cast h
        nlinarith
      · have h' : (detZ (pos1Z a) (pos1Z b) (pos1Z d) : ℝ) < 0 := by exact_mod_cast h
        nlinarith
    rcases hsep with (((⟨⟨h1, h2⟩, hor⟩ | ⟨⟨h1, h2⟩, hor⟩) | ⟨⟨h1, h2⟩, hor⟩) | ⟨⟨h1, h2⟩, hor⟩)
    · linarith [det_openSegment_eq_zero hp1, hdet_pos u v x y p hp2 h1 h2 hor]
    · linarith [det_openSegment_eq_zero hp1, hdet_neg u v x y p hp2 h1 h2 hor]
    · linarith [det_openSegment_eq_zero hp2, hdet_pos x y u v p hp1 h1 h2 hor]
    · linarith [det_openSegment_eq_zero hp2, hdet_neg x y u v p hp1 h1 h2 hor]

lemma pos1_triInt_disjoint {i j : Fin 15} (hij : i ≠ j) :
    let t1 := triVerts i.castSucc
    let t2 := triVerts j.castSucc
    Disjoint (triInt (pos1 t1.1) (pos1 t1.2.1) (pos1 t1.2.2))
             (triInt (pos1 t2.1) (pos1 t2.2.1) (pos1 t2.2.2)) := by
  dsimp only
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hd1 := pos1_tri_det_pos i
  have hd2 := pos1_tri_det_pos j
  have h1 := (triInt_iff_pos hd1).mp hp1
  have h2 := (triInt_iff_pos hd2).mp hp2
  have hc1 := triInt_subset_triClosed _ _ _ hp1
  have hc2 := triInt_subset_triClosed _ _ _ hp2
  have hsep := pos1Z_sep_tris i j hij
  simp only [sepTriTriZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
  have elim : ∀ {a b d e f : Fin 10}, 0 < det (pos1 d) (pos1 e) (pos1 f) →
      p ∈ triClosed (pos1 d) (pos1 e) (pos1 f) → 0 < det (pos1 a) (pos1 b) p →
      (detZ (pos1Z a) (pos1Z b) (pos1Z d) ≤ 0 ∧ detZ (pos1Z a) (pos1Z b) (pos1Z e) ≤ 0) ∧
      detZ (pos1Z a) (pos1Z b) (pos1Z f) ≤ 0 → False := by
    intro a b d e f hd hpc hpos ⟨⟨h1', h2'⟩, h3'⟩
    have hle := det_nonpos_on_triClosed hd hpc
      (by rw [det_pos1]; exact_mod_cast h1')
      (by rw [det_pos1]; exact_mod_cast h2')
      (by rw [det_pos1]; exact_mod_cast h3')
    linarith
  rcases hsep with (((((h | h) | h) | h) | h) | h)
  · exact elim hd2 hc2 h1.1 h
  · exact elim hd2 hc2 h1.2.1 h
  · exact elim hd2 hc2 h1.2.2 h
  · exact elim hd1 hc1 h2.1 h
  · exact elim hd1 hc1 h2.2.1 h
  · exact elim hd1 hc1 h2.2.2 h

lemma pos1_triInt_disjoint_edge (i : Fin 15) {u v : Fin 10} (huv : t1Graph.Adj u v) :
    let t := triVerts i.castSucc
    Disjoint (triInt (pos1 t.1) (pos1 t.2.1) (pos1 t.2.2))
             (openSegment ℝ (pos1 u) (pos1 v)) := by
  dsimp only
  rw [Set.disjoint_left]
  intro p hpt hpe
  have hd := pos1_tri_det_pos i
  have ht := (triInt_iff_pos hd).mp hpt
  have hsep := pos1Z_sep_tri_seg i u v huv
  simp only [sepTriSegZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
  have elimEdge : ∀ (a b : Fin 10), 0 < det (pos1 a) (pos1 b) p →
      detZ (pos1Z a) (pos1Z b) (pos1Z u) ≤ 0 ∧ detZ (pos1Z a) (pos1Z b) (pos1Z v) ≤ 0 → False := by
    intro a b hpos ⟨hu, hv⟩
    rcases hpe with ⟨r, s, hr, hs, hrs, rfl⟩
    rw [det_affine (pos1 a) (pos1 b) (pos1 u) (pos1 v) r s hrs, det_pos1, det_pos1] at hpos
    have hu' : (detZ (pos1Z a) (pos1Z b) (pos1Z u) : ℝ) ≤ 0 := by exact_mod_cast hu
    have hv' : (detZ (pos1Z a) (pos1Z b) (pos1Z v) : ℝ) ≤ 0 := by exact_mod_cast hv
    nlinarith
  rcases hsep with ((((h | h) | h) | ⟨⟨⟨h1, h2⟩, h3⟩, hor⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, hor⟩)
  · exact elimEdge _ _ ht.1 h
  · exact elimEdge _ _ ht.2.1 h
  · exact elimEdge _ _ ht.2.2 h
  · have hpos := det_pos_on_triInt_of_nonneg hd hpt
      (by rw [det_pos1]; exact_mod_cast h1)
      (by rw [det_pos1]; exact_mod_cast h2)
      (by rw [det_pos1]; exact_mod_cast h3)
      (by rcases hor with (h | h) | h
          · exact Or.inl (by rw [det_pos1]; exact_mod_cast h)
          · exact Or.inr (Or.inl (by rw [det_pos1]; exact_mod_cast h))
          · exact Or.inr (Or.inr (by rw [det_pos1]; exact_mod_cast h)))
    linarith [det_openSegment_eq_zero hpe]
  · have hneg := det_neg_on_triInt_of_nonpos hd hpt
      (by rw [det_pos1]; exact_mod_cast h1)
      (by rw [det_pos1]; exact_mod_cast h2)
      (by rw [det_pos1]; exact_mod_cast h3)
      (by rcases hor with (h | h) | h
          · exact Or.inl (by rw [det_pos1]; exact_mod_cast h)
          · exact Or.inr (Or.inl (by rw [det_pos1]; exact_mod_cast h))
          · exact Or.inr (Or.inr (by rw [det_pos1]; exact_mod_cast h)))
    linarith [det_openSegment_eq_zero hpe]

lemma pos1_not_mem_triInt (i : Fin 15) (w : Fin 10) :
    let t := triVerts i.castSucc
    pos1 w ∉ triInt (pos1 t.1) (pos1 t.2.1) (pos1 t.2.2) := by
  dsimp only
  intro hw
  have h := (triInt_iff_pos (pos1_tri_det_pos i)).mp hw
  simp only [det_pos1] at h
  rcases pos1Z_vert_outside_tri i w with h1 | h2 | h3
  · linarith [show (detZ _ _ _ : ℝ) ≤ 0 by exact_mod_cast h1]
  · linarith [show (detZ _ _ _ : ℝ) ≤ 0 by exact_mod_cast h2]
  · linarith [show (detZ _ _ _ : ℝ) ≤ 0 by exact_mod_cast h3]

lemma pos1Z_marked_inside_outer : ∀ (m : Fin 9) (e : Fin 3),
    let p0 : Fin 10 := match e.val with | 0 => 0 | 1 => 1 | _ => 2
    let p1 : Fin 10 := match e.val with | 0 => 1 | 1 => 2 | _ => 0
    let t := triVerts (markedIdx m)
    0 ≤ detZ (pos1Z p0) (pos1Z p1) (pos1Z t.1) ∧
    0 ≤ detZ (pos1Z p0) (pos1Z p1) (pos1Z t.2.1) ∧
    0 ≤ detZ (pos1Z p0) (pos1Z p1) (pos1Z t.2.2) ∧
    (0 < detZ (pos1Z p0) (pos1Z p1) (pos1Z t.1) ∨
     0 < detZ (pos1Z p0) (pos1Z p1) (pos1Z t.2.1) ∨
     0 < detZ (pos1Z p0) (pos1Z p1) (pos1Z t.2.2)) := by
  decide

/-! #### 3.2 Affine map `aff` and recursive plane drawing `draw` of `TGraph k` -/

noncomputable def aff (a b c : Pt) (q : Pt) : Pt :=
  (a.1 + q.1 / 32 * (b.1 - a.1) + q.2 / 32 * (c.1 - a.1),
   a.2 + q.1 / 32 * (b.2 - a.2) + q.2 / 32 * (c.2 - a.2))

lemma aff_pos1_0 (a b c : Pt) : aff a b c (pos1 0) = a := by
  ext <;> simp [aff, pos1, pos1Z]

lemma aff_pos1_1 (a b c : Pt) : aff a b c (pos1 1) = b := by
  ext <;> simp [aff, pos1, pos1Z]

lemma aff_pos1_2 (a b c : Pt) : aff a b c (pos1 2) = c := by
  ext <;> simp [aff, pos1, pos1Z]

lemma det_aff (a b c p q r : Pt) :
    det (aff a b c p) (aff a b c q) (aff a b c r) = det a b c / 1024 * det p q r := by
  simp [det, aff]; ring

lemma aff_comb (a b c p q : Pt) (r s : ℝ) (hrs : r + s = 1) :
    aff a b c (r • p + s • q) = r • aff a b c p + s • aff a b c q := by
  have hs : s = 1 - r := by linarith
  subst hs
  ext <;> simp [aff, Prod.smul_def] <;> ring

lemma aff_injective {a b c : Pt} (hd : det a b c ≠ 0) : Function.Injective (aff a b c) := by
  intro p q hpq
  have h1 : (p.1 - q.1) * (b.1 - a.1) + (p.2 - q.2) * (c.1 - a.1) = 0 := by
    have := congrArg Prod.fst hpq; simp [aff] at this; linarith
  have h2 : (p.1 - q.1) * (b.2 - a.2) + (p.2 - q.2) * (c.2 - a.2) = 0 := by
    have := congrArg Prod.snd hpq; simp [aff] at this; linarith
  have hx : det a b c * (p.1 - q.1) = 0 := by
    simp only [det]; linear_combination (c.2 - a.2) * h1 - (c.1 - a.1) * h2
  have hy : det a b c * (p.2 - q.2) = 0 := by
    simp only [det]; linear_combination -(b.2 - a.2) * h1 + (b.1 - a.1) * h2
  have hpx : p.1 = q.1 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h hd
    · linarith
  have hpy : p.2 = q.2 := by
    rcases mul_eq_zero.mp hy with h | h
    · exact absurd h hd
    · linarith
  exact Prod.ext hpx hpy

lemma aff_image_openSegment (a b c p q : Pt) :
    aff a b c '' openSegment ℝ p q = openSegment ℝ (aff a b c p) (aff a b c q) := by
  ext x
  constructor
  · rintro ⟨y, ⟨r, s, hr, hs, hrs, rfl⟩, rfl⟩
    exact ⟨r, s, hr, hs, hrs, (aff_comb a b c p q r s hrs).symm⟩
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    exact ⟨r • p + s • q, ⟨r, s, hr, hs, hrs, rfl⟩, aff_comb a b c p q r s hrs⟩

lemma aff_maps_triInt {a b c p q r x : Pt} (hd : 0 < det a b c)
    (hx : x ∈ triInt p q r) : aff a b c x ∈ triInt (aff a b c p) (aff a b c q) (aff a b c r) := by
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨?_, ?_, ?_⟩ <;> rw [det_aff] <;> positivity
  · right; refine ⟨?_, ?_, ?_⟩ <;> rw [det_aff] <;> nlinarith

lemma aff_preimage_triInt {a b c p q r x : Pt} (hd : 0 < det a b c)
    (hx : aff a b c x ∈ triInt (aff a b c p) (aff a b c q) (aff a b c r)) : x ∈ triInt p q r := by
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [det_aff] at h1 h2 h3; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · right; rw [det_aff] at h1 h2 h3; refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma aff_preserves_triInt_disjoint {a b c p1 q1 r1 p2 q2 r2 : Pt} (hd : 0 < det a b c)
    (hdisj : Disjoint (triInt p1 q1 r1) (triInt p2 q2 r2)) :
    Disjoint (triInt (aff a b c p1) (aff a b c q1) (aff a b c r1))
             (triInt (aff a b c p2) (aff a b c q2) (aff a b c r2)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have hsurj : ∃ x, aff a b c x = y := by
    let l1 := det (aff a b c (0, 0)) y (aff a b c (0, 32)) / det a b c * 32
    -- Use Cramer's rule directly:
    let x1 := 32 * ((y.1 - a.1) * (c.2 - a.2) - (y.2 - a.2) * (c.1 - a.1)) / det a b c
    let x2 := 32 * ((b.1 - a.1) * (y.2 - a.2) - (b.2 - a.2) * (y.1 - a.1)) / det a b c
    refine ⟨(x1, x2), ?_⟩
    have hdne : det a b c ≠ 0 := hd.ne'
    ext <;> simp only [aff, x1, x2] <;> field_simp [hdne] <;> simp only [det] <;> ring
  rcases hsurj with ⟨x, rfl⟩
  exact Set.disjoint_left.mp hdisj (aff_preimage_triInt hd hy1) (aff_preimage_triInt hd hy2)

noncomputable def draw : (k : ℕ) → Pt → Pt → Pt → Vert k → Pt
  | 0, a, b, c, Sum.inl ⟨0, _⟩ => a
  | 0, a, b, c, Sum.inl ⟨1, _⟩ => b
  | 0, a, b, c, Sum.inl ⟨2, _⟩ => c
  | 0, _, _, _, Sum.inr w => nomatch w
  | k + 1, a, b, c, Sum.inl ⟨0, _⟩ => a
  | k + 1, a, b, c, Sum.inl ⟨1, _⟩ => b
  | k + 1, a, b, c, Sum.inl ⟨2, _⟩ => c
  | k + 1, a, b, c, Sum.inr (.top _ v) => aff a b c (pos1 ⟨v.val + 3, by omega⟩)
  | k + 1, a, b, c, Sum.inr (.sub _ m w) =>
      let t := triVerts (markedIdx m)
      draw k (aff a b c (pos1 t.1)) (aff a b c (pos1 t.2.1)) (aff a b c (pos1 t.2.2)) (Sum.inr w)

lemma draw_inl_0 (k : ℕ) (a b c : Pt) : draw k a b c (Sum.inl 0) = a := by cases k <;> rfl
lemma draw_inl_1 (k : ℕ) (a b c : Pt) : draw k a b c (Sum.inl 1) = b := by cases k <;> rfl
lemma draw_inl_2 (k : ℕ) (a b c : Pt) : draw k a b c (Sum.inl 2) = c := by cases k <;> rfl

lemma draw_embTop (k : ℕ) (a b c : Pt) (v : Fin 10) :
    draw (k + 1) a b c (embTop k v) = aff a b c (pos1 v) := by
  rcases v with ⟨v, hv⟩
  unfold embTop
  split_ifs with h3
  · simp only at h3
    interval_cases v
    · exact (aff_pos1_0 a b c).symm
    · exact (aff_pos1_1 a b c).symm
    · exact (aff_pos1_2 a b c).symm
  · simp only at h3
    have heq : (⟨v - 3 + 3, by omega⟩ : Fin 10) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
    simp [draw, heq]

lemma draw_embSub (k : ℕ) (a b c : Pt) (m : Fin 9) (u : Vert k) :
    draw (k + 1) a b c (embSub k m u) =
      let t := triVerts (markedIdx m)
      draw k (aff a b c (pos1 t.1)) (aff a b c (pos1 t.2.1)) (aff a b c (pos1 t.2.2)) u := by
  rcases u with ⟨u, hu⟩ | w
  · interval_cases u
    · change draw (k + 1) a b c (embTop k _) = draw k _ _ _ (Sum.inl 0)
      rw [draw_embTop, draw_inl_0]
    · change draw (k + 1) a b c (embTop k _) = draw k _ _ _ (Sum.inl 1)
      rw [draw_embTop, draw_inl_1]
    · change draw (k + 1) a b c (embTop k _) = draw k _ _ _ (Sum.inl 2)
      rw [draw_embTop, draw_inl_2]
  · rfl

lemma draw_correct : ∀ (k : ℕ) (a b c : Pt), 0 < det a b c →
    (∀ w : InnerVert k, draw k a b c (Sum.inr w) ∈ triInt a b c) ∧
    IsPlaneDrawingG (TGraph k) (draw k a b c) := by
  intro k
  induction k with
  | zero =>
    intro a b c hd
    have hab : a ≠ b := fun h => by subst h; simp [det] at hd
    have hbc : b ≠ c := fun h => by subst h; simp [det] at hd; linarith
    have hca : c ≠ a := fun h => by subst h; simp [det] at hd
    have hperm_ne : ∀ p q r : Pt,
        (p = a ∧ q = b ∧ r = c) ∨ (p = a ∧ q = c ∧ r = b) ∨
        (p = b ∧ q = a ∧ r = c) ∨ (p = b ∧ q = c ∧ r = a) ∨
        (p = c ∧ q = a ∧ r = b) ∨ (p = c ∧ q = b ∧ r = a) →
        det p q r ≠ 0 := by
      rintro p q r (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact hd.ne'
      · rw [det_swap_bc]; exact neg_ne_zero.mpr hd.ne'
      · rw [det_swap]; exact neg_ne_zero.mpr hd.ne'
      · rw [det_cyc]; exact hd.ne'
      · rw [det_cyc, det_cyc]; exact hd.ne'
      · rw [det_swap, det_cyc]; exact neg_ne_zero.mpr hd.ne'
    refine ⟨(fun w => nomatch w), ⟨?_, ?_, ?_⟩⟩
    · intro u v huv
      rcases u with ⟨u, hu⟩ | w; swap; exact nomatch w
      rcases v with ⟨v, hv⟩ | w; swap; exact nomatch w
      interval_cases u <;> interval_cases v <;> simp [draw] at huv
      all_goals try rfl
      all_goals exfalso; first | exact hab huv | exact hab huv.symm | exact hbc huv | exact hbc huv.symm | exact hca huv | exact hca huv.symm
    · intro u v huv w hw
      rcases u with ⟨u, hu⟩ | x; swap; exact nomatch x
      rcases v with ⟨v, hv⟩ | x; swap; exact nomatch x
      rcases w with ⟨w, hw'⟩ | x; swap; exact nomatch x
      have h0 := det_openSegment_eq_zero hw
      have hne : u ≠ v := fun h => huv (by subst h; rfl)
      interval_cases u <;> interval_cases v <;> interval_cases w <;> simp only [draw] at hw h0
      all_goals try contradiction
      all_goals try exact left_not_mem_openSegment hab hw
      all_goals try exact right_not_mem_openSegment hab hw
      all_goals try exact left_not_mem_openSegment hab.symm hw
      all_goals try exact right_not_mem_openSegment hab.symm hw
      all_goals try exact left_not_mem_openSegment hbc hw
      all_goals try exact right_not_mem_openSegment hbc hw
      all_goals try exact left_not_mem_openSegment hbc.symm hw
      all_goals try exact right_not_mem_openSegment hbc.symm hw
      all_goals try exact left_not_mem_openSegment hca hw
      all_goals try exact right_not_mem_openSegment hca hw
      all_goals try exact left_not_mem_openSegment hca.symm hw
      all_goals try exact right_not_mem_openSegment hca.symm hw
      · exact hperm_ne a b c (Or.inl ⟨rfl, rfl, rfl⟩) h0
      · exact hperm_ne a c b (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h0
      · exact hperm_ne b a c (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h0
      · exact hperm_ne b c a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) h0
      · exact hperm_ne c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) h0
      · exact hperm_ne c b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) h0
    · intro u v x y huv hxy hne
      rcases u with ⟨u, hu⟩ | z; swap; exact nomatch z
      rcases v with ⟨v, hv⟩ | z; swap; exact nomatch z
      rcases x with ⟨x, hx⟩ | z; swap; exact nomatch z
      rcases y with ⟨y, hy⟩ | z; swap; exact nomatch z
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have elim : ∀ {p0 p1 p2 : Pt}, det p0 p1 p2 ≠ 0 →
          p ∈ openSegment ℝ p0 p1 → p ∈ openSegment ℝ p0 p2 → False := by
        intro p0 p1 p2 hnd ⟨r1, s1, hr1, hs1, hrs1, hq1⟩ ⟨r2, s2, hr2, hs2, hrs2, hq2⟩
        have hz : det p0 p1 p = 0 := by rw [← hq1, det_affine p0 p1 p0 p1 r1 s1 hrs1, det_self_outer, det_self_right]; ring
        rw [← hq2, det_affine p0 p1 p0 p2 r2 s2 hrs2, det_self_outer] at hz
        have : s2 * det p0 p1 p2 = 0 := by linarith
        rcases mul_eq_zero.mp this with hs | hd'
        · linarith
        · exact hnd hd'
      have hdisj_ab_bc : ¬ (p ∈ openSegment ℝ a b ∧ p ∈ openSegment ℝ b c) := fun ⟨h1, h2⟩ =>
        elim (hperm_ne b a c (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (openSegment_symm ℝ a b ▸ h1) h2
      have hdisj_ab_ca : ¬ (p ∈ openSegment ℝ a b ∧ p ∈ openSegment ℝ c a) := fun ⟨h1, h2⟩ =>
        elim (hperm_ne a b c (Or.inl ⟨rfl, rfl, rfl⟩)) h1 (openSegment_symm ℝ c a ▸ h2)
      have hdisj_bc_ca : ¬ (p ∈ openSegment ℝ b c ∧ p ∈ openSegment ℝ c a) := fun ⟨h1, h2⟩ =>
        elim (hperm_ne c b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))) (openSegment_symm ℝ b c ▸ h1) h2
      have hne_uv : u ≠ v := fun h => huv (by subst h; rfl)
      have hne_xy : x ≠ y := fun h => hxy (by subst h; rfl)
      have hne_s : s((⟨u, hu⟩ : Fin 3), ⟨v, hv⟩) ≠ s(⟨x, hx⟩, ⟨y, hy⟩) := by
        intro hs; apply hne
        have := congrArg (Sym2.map (Sum.inl : Fin 3 → Vert 0)) hs
        simpa using this
      -- Two distinct edges of K_3 share one vertex and have distinct other endpoints
      let f3 : Fin 3 → Pt := fun i => draw 0 a b c (Sum.inl i)
      have hf3_det : ∀ (i j k : Fin 3), i ≠ j → j ≠ k → k ≠ i → det (f3 i) (f3 j) (f3 k) ≠ 0 := by
        intro i j k hij hjk hki
        fin_cases i <;> fin_cases j <;> fin_cases k
        all_goals try contradiction
        all_goals dsimp only [f3, draw]
        · exact hperm_ne a b c (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact hperm_ne a c b (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact hperm_ne b a c (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · exact hperm_ne b c a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
        · exact hperm_ne c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
        · exact hperm_ne c b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
      let iu : Fin 3 := ⟨u, hu⟩; let iv : Fin 3 := ⟨v, hv⟩
      let ix : Fin 3 := ⟨x, hx⟩; let iy : Fin 3 := ⟨y, hy⟩
      have hne_iuv : iu ≠ iv := fun h => hne_uv (congrArg Fin.val h)
      have hne_ixy : ix ≠ iy := fun h => hne_xy (congrArg Fin.val h)
      have hshare : (iu = ix ∧ iv ≠ iy) ∨ (iu = iy ∧ iv ≠ ix) ∨ (iv = ix ∧ iu ≠ iy) ∨ (iv = iy ∧ iu ≠ ix) := by
        have hdec : ∀ (i1 i2 j1 j2 : Fin 3), i1 ≠ i2 → j1 ≠ j2 →
            !(i1 == j1 && i2 == j2) → !(i1 == j2 && i2 == j1) →
            (i1 = j1 ∧ i2 ≠ j2) ∨ (i1 = j2 ∧ i2 ≠ j1) ∨ (i2 = j1 ∧ i1 ≠ j2) ∨ (i2 = j2 ∧ i1 ≠ j1) := by decide
        have hn1 : (!(iu == ix && iv == iy) : Bool) = true := by
          by_contra hc; simp at hc; exact hne_s (by change s(iu, iv) = s(ix, iy); rw [hc.1, hc.2])
        have hn2 : (!(iu == iy && iv == ix) : Bool) = true := by
          by_contra hc; simp at hc; exact hne_s (by change s(iu, iv) = s(ix, iy); rw [hc.1, hc.2, Sym2.eq_swap])
        exact hdec iu iv ix iy hne_iuv hne_ixy hn1 hn2
      change p ∈ openSegment ℝ (f3 iu) (f3 iv) at hp1
      change p ∈ openSegment ℝ (f3 ix) (f3 iy) at hp2
      rcases hshare with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1] at hp2; exact elim (hf3_det iu iv iy hne_iuv h2 (h1 ▸ hne_ixy).symm) hp1 hp2
      · rw [← h1, openSegment_symm] at hp2; exact elim (hf3_det iu iv ix hne_iuv h2 (h1 ▸ hne_ixy)) hp1 hp2
      · rw [openSegment_symm] at hp1; rw [← h1] at hp2
        exact elim (hf3_det iv iu iy hne_iuv.symm h2 (h1 ▸ hne_ixy).symm) hp1 hp2
      · rw [openSegment_symm] at hp1; rw [← h1, openSegment_symm] at hp2
        exact elim (hf3_det iv iu ix hne_iuv.symm h2 (h1 ▸ hne_ixy)) hp1 hp2
  | succ k ih =>
    intro a b c hd
    let F := aff a b c
    let Ttri (m : Fin 9) : Set Pt :=
      let t := triVerts (markedIdx m)
      triInt (F (pos1 t.1)) (F (pos1 t.2.1)) (F (pos1 t.2.2))
    have hdet_m : ∀ m : Fin 9,
        let t := triVerts (markedIdx m)
        0 < det (F (pos1 t.1)) (F (pos1 t.2.1)) (F (pos1 t.2.2)) := by
      intro m
      dsimp only [F]
      rw [det_aff]
      have hm15 : (markedIdx m).val < 15 := marked_lt_15 m
      have hpos := pos1_tri_det_pos ⟨(markedIdx m).val, hm15⟩
      have hcast : (⟨(markedIdx m).val, hm15⟩ : Fin 15).castSucc = markedIdx m := Fin.ext rfl
      rw [hcast] at hpos
      positivity
    have hsub_ih : ∀ m : Fin 9,
        (∀ w : InnerVert k, draw (k + 1) a b c (Sum.inr (.sub k m w)) ∈ Ttri m) ∧
        IsPlaneDrawingG (TGraph k) (fun u => draw (k + 1) a b c (embSub k m u)) := by
      intro m
      have h := ih _ _ _ (hdet_m m)
      refine ⟨h.1, ?_⟩
      convert h.2 using 1
      funext u
      exact draw_embSub k a b c m u
    have hTtri_subset : ∀ m : Fin 9, Ttri m ⊆ triInt a b c := by
      intro m p hp
      have hm15 : (markedIdx m).val < 15 := marked_lt_15 m
      have hcast : (⟨(markedIdx m).val, hm15⟩ : Fin 15).castSucc = markedIdx m := Fin.ext rfl
      have hsub_pos1 : ∀ x ∈ triInt (pos1 (triVerts (markedIdx m)).1)
                                    (pos1 (triVerts (markedIdx m)).2.1)
                                    (pos1 (triVerts (markedIdx m)).2.2),
          x ∈ triInt (pos1 0) (pos1 1) (pos1 2) := by
        intro x hx
        have hd_m : 0 < det (pos1 (triVerts (markedIdx m)).1)
                            (pos1 (triVerts (markedIdx m)).2.1)
                            (pos1 (triVerts (markedIdx m)).2.2) := by
          simpa [hcast] using pos1_tri_det_pos ⟨(markedIdx m).val, hm15⟩
        have hd0 : 0 < det (pos1 0) (pos1 1) (pos1 2) := by
          norm_num [det, pos1, pos1Z]
        rw [triInt_iff_pos hd0]
        refine ⟨?_, ?_, ?_⟩
        · have ⟨h1, h2, h3, hor⟩ := pos1Z_marked_inside_outer m 0
          exact det_pos_on_triInt_of_nonneg hd_m hx
            (by rw [det_pos1]; exact_mod_cast h1) (by rw [det_pos1]; exact_mod_cast h2)
            (by rw [det_pos1]; exact_mod_cast h3)
            (by rcases hor with h | h | h
                · exact Or.inl (by rw [det_pos1]; exact_mod_cast h)
                · exact Or.inr (Or.inl (by rw [det_pos1]; exact_mod_cast h))
                · exact Or.inr (Or.inr (by rw [det_pos1]; exact_mod_cast h)))
        · have ⟨h1, h2, h3, hor⟩ := pos1Z_marked_inside_outer m 1
          exact det_pos_on_triInt_of_nonneg hd_m hx
            (by rw [det_pos1]; exact_mod_cast h1) (by rw [det_pos1]; exact_mod_cast h2)
            (by rw [det_pos1]; exact_mod_cast h3)
            (by rcases hor with h | h | h
                · exact Or.inl (by rw [det_pos1]; exact_mod_cast h)
                · exact Or.inr (Or.inl (by rw [det_pos1]; exact_mod_cast h))
                · exact Or.inr (Or.inr (by rw [det_pos1]; exact_mod_cast h)))
        · have ⟨h1, h2, h3, hor⟩ := pos1Z_marked_inside_outer m 2
          exact det_pos_on_triInt_of_nonneg hd_m hx
            (by rw [det_pos1]; exact_mod_cast h1) (by rw [det_pos1]; exact_mod_cast h2)
            (by rw [det_pos1]; exact_mod_cast h3)
            (by rcases hor with h | h | h
                · exact Or.inl (by rw [det_pos1]; exact_mod_cast h)
                · exact Or.inr (Or.inl (by rw [det_pos1]; exact_mod_cast h))
                · exact Or.inr (Or.inr (by rw [det_pos1]; exact_mod_cast h)))
      have hsurj : ∃ x, F x = p := by
        let x1 := 32 * ((p.1 - a.1) * (c.2 - a.2) - (p.2 - a.2) * (c.1 - a.1)) / det a b c
        let x2 := 32 * ((b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)) / det a b c
        refine ⟨(x1, x2), ?_⟩
        have hdne : det a b c ≠ 0 := hd.ne'
        ext <;> simp only [F, aff, x1, x2] <;> field_simp [hdne] <;> simp only [det] <;> ring
      rcases hsurj with ⟨x, rfl⟩
      have hx := aff_preimage_triInt hd hp
      have hx0 := hsub_pos1 x hx
      have hmap := aff_maps_triInt hd hx0
      rwa [aff_pos1_0, aff_pos1_1, aff_pos1_2] at hmap
    have hTtri_disj : ∀ m1 m2 : Fin 9, m1 ≠ m2 → Disjoint (Ttri m1) (Ttri m2) := by
      intro m1 m2 hm
      have h1 : (⟨(markedIdx m1).val, marked_lt_15 m1⟩ : Fin 15) ≠ ⟨(markedIdx m2).val, marked_lt_15 m2⟩ := by
        intro h
        have hval : (markedIdx m1).val = (markedIdx m2).val := congrArg (Fin.val : Fin 15 → ℕ) h
        exact hm (markedIdx_inj (Fin.ext hval))
      have hdisj := pos1_triInt_disjoint h1
      have hc1 : (⟨(markedIdx m1).val, marked_lt_15 m1⟩ : Fin 15).castSucc = markedIdx m1 := Fin.ext rfl
      have hc2 : (⟨(markedIdx m2).val, marked_lt_15 m2⟩ : Fin 15).castSucc = markedIdx m2 := Fin.ext rfl
      rw [hc1, hc2] at hdisj
      exact aff_preserves_triInt_disjoint hd hdisj
    have htop_not_Ttri : ∀ m : Fin 9, ∀ v : Fin 10, draw (k + 1) a b c (embTop k v) ∉ Ttri m := by
      intro m v hv
      rw [draw_embTop] at hv
      have hx := aff_preimage_triInt hd hv
      have hm15 := marked_lt_15 m
      have hnot := pos1_not_mem_triInt ⟨(markedIdx m).val, hm15⟩ v
      have hc : (⟨(markedIdx m).val, hm15⟩ : Fin 15).castSucc = markedIdx m := Fin.ext rfl
      rw [hc] at hnot
      exact hnot hx
    have htop_edge_disj_Ttri : ∀ m : Fin 9, ∀ u v : Fin 10, t1Graph.Adj u v →
        Disjoint (Ttri m) (openSegment ℝ (draw (k + 1) a b c (embTop k u)) (draw (k + 1) a b c (embTop k v))) := by
      intro m u v huv
      rw [draw_embTop, draw_embTop, ← aff_image_openSegment, Set.disjoint_left]
      rintro p hp ⟨x, hx, rfl⟩
      have hxT := aff_preimage_triInt hd hp
      have hm15 := marked_lt_15 m
      have hdisj := pos1_triInt_disjoint_edge ⟨(markedIdx m).val, hm15⟩ huv
      have hc : (⟨(markedIdx m).val, hm15⟩ : Fin 15).castSucc = markedIdx m := Fin.ext rfl
      rw [hc] at hdisj
      exact Set.disjoint_left.mp hdisj hxT hx
    -- Any edge of `embSub k m` either has BOTH endpoints in `Fin 3` (hence IS an `embTop` edge!),
    -- OR has at least one `InnerVert` endpoint (hence its openSegment lies inside `Ttri m`!).
    have hsub_edge_dich : ∀ (m : Fin 9) (u v : Vert k), (TGraph k).Adj u v →
        (∃ a0 b0 : Fin 10, t1Graph.Adj a0 b0 ∧ embTop k a0 = embSub k m u ∧ embTop k b0 = embSub k m v) ∨
        openSegment ℝ (draw (k + 1) a b c (embSub k m u)) (draw (k + 1) a b c (embSub k m v)) ⊆ Ttri m := by
      intro m u v huv
      have hmem_closed : ∀ x : Vert k, draw (k + 1) a b c (embSub k m x) ∈
          triClosed (F (pos1 (triVerts (markedIdx m)).1))
                    (F (pos1 (triVerts (markedIdx m)).2.1))
                    (F (pos1 (triVerts (markedIdx m)).2.2)) := by
        intro x
        rcases x with ⟨x, hx⟩ | w
        · interval_cases x
          · simp only [embSub, draw_embTop]; exact mem_triClosed_left _ _ _ (hdet_m m)
          · simp only [embSub, draw_embTop]; exact mem_triClosed_mid _ _ _ (hdet_m m)
          · simp only [embSub, draw_embTop]; exact mem_triClosed_right _ _ _ (hdet_m m)
        · exact triInt_subset_triClosed _ _ _ ((hsub_ih m).1 w)
      rcases u with ⟨u, hu⟩ | wu
      · rcases v with ⟨v, hv⟩ | wv
        · left
          have hne : u ≠ v := fun h => (TGraph k).ne_of_adj huv (by subst h; rfl)
          have hadj_tri : ∀ i : Fin 16,
              t1Graph.Adj (triVerts i).1 (triVerts i).2.1 ∧
              t1Graph.Adj (triVerts i).2.1 (triVerts i).2.2 ∧
              t1Graph.Adj (triVerts i).2.2 (triVerts i).1 := by
            intro i
            have : ∀ j : Fin 16, t1AdjB (triVerts j).1 (triVerts j).2.1 = true ∧
              t1AdjB (triVerts j).2.1 (triVerts j).2.2 = true ∧
              t1AdjB (triVerts j).2.2 (triVerts j).1 = true := by decide
            exact this i
          have ht := hadj_tri (markedIdx m)
          interval_cases u <;> interval_cases v
          all_goals try contradiction
          · exact ⟨_, _, ht.1, rfl, rfl⟩
          · exact ⟨_, _, ht.2.2.symm, rfl, rfl⟩
          · exact ⟨_, _, ht.1.symm, rfl, rfl⟩
          · exact ⟨_, _, ht.2.1, rfl, rfl⟩
          · exact ⟨_, _, ht.2.2, rfl, rfl⟩
          · exact ⟨_, _, ht.2.1.symm, rfl, rfl⟩
        · right
          exact openSegment_subset_triInt_of_triClosed_triInt (hdet_m m) (hmem_closed _) ((hsub_ih m).1 wv)
      · right
        exact openSegment_subset_triInt_of_triInt_triClosed (hdet_m m) ((hsub_ih m).1 wu) (hmem_closed _)
    have hvert_dich : ∀ u : Vert (k + 1),
        (∃ v : Fin 10, embTop k v = u) ∨ (∃ (m : Fin 9) (w : InnerVert k), Sum.inr (.sub k m w) = u) := by
      intro u
      rcases u with ⟨j, hj⟩ | w
      · left; exact ⟨⟨j, by omega⟩, by simp [embTop, hj]⟩
      · cases w with
        | top _ v =>
          left
          refine ⟨⟨v.val + 3, by omega⟩, ?_⟩
          have hnot : ¬ (v.val + 3 < 3) := by omega
          simp [embTop, hnot]
        | sub _ m w =>
          right; exact ⟨m, w, rfl⟩
    -- 1. All inner vertices of `k + 1` lie in `triInt a b c`
    refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
    · intro w
      cases w with
      | top _ v =>
        have hpos := pos1Z_inner_vert_inside ⟨v.val + 3, by omega⟩ (by simp)
        have hd0 : 0 < det (pos1 0) (pos1 1) (pos1 2) := by norm_num [det, pos1, pos1Z]
        have hin : pos1 ⟨v.val + 3, by omega⟩ ∈ triInt (pos1 0) (pos1 1) (pos1 2) := by
          rw [triInt_iff_pos hd0]
          exact ⟨by rw [det_pos1]; exact_mod_cast hpos.1,
                 by rw [det_pos1]; exact_mod_cast hpos.2.1,
                 by rw [det_pos1]; exact_mod_cast hpos.2.2⟩
        have hmap := aff_maps_triInt hd hin
        rwa [aff_pos1_0, aff_pos1_1, aff_pos1_2] at hmap
      | sub _ m w => exact hTtri_subset m ((hsub_ih m).1 w)
    -- 2. Injectivity of `draw (k + 1) a b c`
    · intro u1 u2 heq
      rcases hvert_dich u1 with ⟨v1, rfl⟩ | ⟨m1, w1, rfl⟩
      · rcases hvert_dich u2 with ⟨v2, rfl⟩ | ⟨m2, w2, rfl⟩
        · rw [draw_embTop, draw_embTop] at heq
          exact congrArg (embTop k) (pos1_injective (aff_injective hd.ne' heq))
        · exfalso
          exact htop_not_Ttri m2 v1 (heq ▸ (hsub_ih m2).1 w2)
      · rcases hvert_dich u2 with ⟨v2, rfl⟩ | ⟨m2, w2, rfl⟩
        · exfalso
          exact htop_not_Ttri m1 v2 (heq.symm ▸ (hsub_ih m1).1 w1)
        · by_cases hm : m1 = m2
          · subst hm
            have hinj := (hsub_ih m1).2.1
            have h := hinj (a₁ := Sum.inr w1) (a₂ := Sum.inr w2) heq
            exact congrArg (embSub k m1) h
          · exfalso
            exact Set.disjoint_left.mp (hTtri_disj m1 m2 hm) ((hsub_ih m1).1 w1) (heq ▸ (hsub_ih m2).1 w2)
    -- 3. No vertex lies on an open edge segment
    · intro u v huv w hw
      have htop_case : ∀ (a0 b0 : Fin 10), t1Graph.Adj a0 b0 →
          draw (k + 1) a b c w ∉ openSegment ℝ (draw (k + 1) a b c (embTop k a0)) (draw (k + 1) a b c (embTop k b0)) := by
        intro a0 b0 hab hmem
        rcases hvert_dich w with ⟨v0, rfl⟩ | ⟨m, wm, rfl⟩
        · rw [draw_embTop, draw_embTop, draw_embTop, ← aff_image_openSegment] at hmem
          rcases hmem with ⟨x, hx, hfx⟩
          have : x = pos1 v0 := aff_injective hd.ne' hfx
          exact pos1_isPlaneDrawing.2.1 a0 b0 hab v0 (this ▸ hx)
        · exact Set.disjoint_left.mp (htop_edge_disj_Ttri m a0 b0 hab) ((hsub_ih m).1 wm) hmem
      rcases huv with ⟨a0, b0, hab, rfl, rfl⟩ | ⟨m, a0, b0, hab, rfl, rfl⟩
      · exact htop_case a0 b0 hab hw
      · rcases hsub_edge_dich m a0 b0 hab with ⟨x0, y0, hxy, hx, hy⟩ | hsub_in
        · rw [← hx, ← hy] at hw
          exact htop_case x0 y0 hxy hw
        · rcases hvert_dich w with ⟨v0, rfl⟩ | ⟨m', wm', rfl⟩
          · exact htop_not_Ttri m v0 (hsub_in hw)
          · by_cases hm : m = m'
            · subst hm
              exact (hsub_ih m).2.2.1 a0 b0 hab (Sum.inr wm') hw
            · exact Set.disjoint_left.mp (hTtri_disj m m' hm) (hsub_in hw) ((hsub_ih m').1 wm')
    -- 4. Distinct open edge segments are disjoint
    · intro u v x y huv hxy hne
      have htop_top : ∀ (a0 b0 c0 d0 : Fin 10), t1Graph.Adj a0 b0 → t1Graph.Adj c0 d0 →
          s(embTop k a0, embTop k b0) ≠ s(embTop k c0, embTop k d0) →
          Disjoint (openSegment ℝ (draw (k + 1) a b c (embTop k a0)) (draw (k + 1) a b c (embTop k b0)))
                   (openSegment ℝ (draw (k + 1) a b c (embTop k c0)) (draw (k + 1) a b c (embTop k d0))) := by
        intro a0 b0 c0 d0 hab hcd hne'
        have hne10 : s(a0, b0) ≠ s(c0, d0) := fun h => hne' (by simpa using congrArg (Sym2.map (embTop k)) h)
        rw [draw_embTop, draw_embTop, draw_embTop, draw_embTop, ← aff_image_openSegment, ← aff_image_openSegment]
        exact Set.disjoint_image_of_injective (aff_injective hd.ne') (pos1_isPlaneDrawing.2.2 a0 b0 c0 d0 hab hcd hne10)
      -- Classify edge (u, v) and edge (x, y) into either `embTop` edge or interior `embSub` edge
      have classify : ∀ (p q : Vert (k + 1)), (TGraph (k + 1)).Adj p q →
          (∃ a0 b0 : Fin 10, t1Graph.Adj a0 b0 ∧ embTop k a0 = p ∧ embTop k b0 = q) ∨
          (∃ (m : Fin 9) (a0 b0 : Vert k), (TGraph k).Adj a0 b0 ∧ embSub k m a0 = p ∧ embSub k m b0 = q ∧
            openSegment ℝ (draw (k + 1) a b c p) (draw (k + 1) a b c q) ⊆ Ttri m) := by
        intro p q hpq
        rcases hpq with ⟨a0, b0, hab, rfl, rfl⟩ | ⟨m, a0, b0, hab, rfl, rfl⟩
        · exact Or.inl ⟨a0, b0, hab, rfl, rfl⟩
        · rcases hsub_edge_dich m a0 b0 hab with ⟨x0, y0, hxy, hx, hy⟩ | hsub_in
          · exact Or.inl ⟨x0, y0, hxy, hx, hy⟩
          · exact Or.inr ⟨m, a0, b0, hab, rfl, rfl, hsub_in⟩
      rcases classify u v huv with ⟨a0, b0, hab, rfl, rfl⟩ | ⟨m1, a0, b0, hab, rfl, rfl, hin1⟩
      · rcases classify x y hxy with ⟨c0, d0, hcd, rfl, rfl⟩ | ⟨m2, c0, d0, hcd, rfl, rfl, hin2⟩
        · exact htop_top a0 b0 c0 d0 hab hcd hne
        · exact (htop_edge_disj_Ttri m2 a0 b0 hab).symm.mono_right hin2
      · rcases classify x y hxy with ⟨c0, d0, hcd, rfl, rfl⟩ | ⟨m2, c0, d0, hcd, rfl, rfl, hin2⟩
        · exact (htop_edge_disj_Ttri m1 c0 d0 hcd).mono_left hin1
        · by_cases hm : m1 = m2
          · subst hm
            have hne_k : s(a0, b0) ≠ s(c0, d0) := fun h => hne (by simpa using congrArg (Sym2.map (embSub k m1)) h)
            exact (hsub_ih m1).2.2.2 a0 b0 c0 d0 hab hcd hne_k
          · exact (hTtri_disj m1 m2 hm).mono hin1 hin2

/-- Transport `TGraph k` onto `Fin (Fintype.card (Vert k))` and certify planarity. -/
noncomputable def vertEquiv (k : ℕ) : Vert k ≃ Fin (Fintype.card (Vert k)) :=
  Fintype.equivFin (Vert k)

noncomputable def TGraphFin (k : ℕ) : SimpleGraph (Fin (Fintype.card (Vert k))) where
  Adj u v := (TGraph k).Adj ((vertEquiv k).symm u) ((vertEquiv k).symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (TGraph k).ne_of_adj h rfl⟩

lemma TGraphFin_isPlanar (k : ℕ) : IsPlanar (TGraphFin k) := by
  have hd : 0 < det ((0, 0) : Pt) (1, 0) (0, 1) := by simp [det]
  have hdraw := (draw_correct k (0, 0) (1, 0) (0, 1) hd).2
  refine ⟨fun i => draw k (0, 0) (1, 0) (0, 1) ((vertEquiv k).symm i), ?_, ?_, ?_⟩
  · exact hdraw.1.comp (vertEquiv k).symm.injective
  · intro u v huv w
    exact hdraw.2.1 _ _ huv ((vertEquiv k).symm w)
  · intro u v x y huv hxy hne
    have hne' : s((vertEquiv k).symm u, (vertEquiv k).symm v) ≠
                s((vertEquiv k).symm x, (vertEquiv k).symm y) := by
      intro h
      apply hne
      have := congrArg (Sym2.map (vertEquiv k)) h
      simpa using this
    exact hdraw.2.2 _ _ _ _ huv hxy hne'

/-! ### Section 4: Pure-Algebraic 2D Triangle Separation & Unique Outer Face of T₁ -/

lemma triInt_swap_bc (a b c : Pt) : triInt a c b = triInt a b c := by
  ext p
  simp only [triInt, Set.mem_setOf_eq]
  have h1 : det a c p = -det c a p := (det_swap c a p).symm ▸ by ring
  have h2 : det c b p = -det b c p := det_swap b c p
  have h3 : det b a p = -det a b p := det_swap a b p
  rw [h1, h2, h3]
  constructor
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩

lemma triClosed_swap_bc (a b c : Pt) : triClosed a c b = triClosed a b c := by
  ext p
  simp only [triClosed, Set.mem_setOf_eq]
  have h1 : det a c p = -det c a p := (det_swap c a p).symm ▸ by ring
  have h2 : det c b p = -det b c p := det_swap b c p
  have h3 : det b a p = -det a b p := det_swap a b p
  rw [h1, h2, h3]
  constructor
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩

lemma triExt_swap_bc (a b c : Pt) : triExt a c b = triExt a b c := by
  simp [triExt, triClosed_swap_bc]

lemma triBd_swap_bc (a b c : Pt) : triBd a c b = triBd a b c := by
  ext p
  simp only [triBd, Set.mem_union]
  rw [segment_symm ℝ a c, segment_symm ℝ c b, segment_symm ℝ b a]
  tauto

lemma triInt_cyc (a b c : Pt) : triInt b c a = triInt a b c := by
  ext p; simp only [triInt, Set.mem_setOf_eq]; tauto

lemma triClosed_cyc (a b c : Pt) : triClosed b c a = triClosed a b c := by
  ext p; simp only [triClosed, Set.mem_setOf_eq]; tauto

lemma triExt_cyc (a b c : Pt) : triExt b c a = triExt a b c := by
  simp [triExt, triClosed_cyc]

lemma triBd_cyc (a b c : Pt) : triBd b c a = triBd a b c := by
  ext p; simp only [triBd, Set.mem_union]; tauto

lemma triClosed_eq_triInt_union_triBd {a b c : Pt} (hd : det a b c ≠ 0) :
    triClosed a b c = triInt a b c ∪ triBd a b c := by
  wlog hpos : 0 < det a b c generalizing b c
  · have hneg : 0 < det a c b := by rw [det_swap_bc]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hd]
    rw [← triClosed_swap_bc, ← triInt_swap_bc, ← triBd_swap_bc]
    exact this hneg.ne' hneg
  ext p
  constructor
  · intro hp
    have ⟨h1, h2, h3⟩ := (triClosed_iff_pos hpos).mp hp
    by_cases hall : 0 < det a b p ∧ 0 < det b c p ∧ 0 < det c a p
    · exact Or.inl (Or.inl hall)
    · right
      have ⟨hsum, hx, hy⟩ := bary_coords (p := p) hpos.ne'
      have hl0 : 0 ≤ det b c p / det a b c := div_nonneg h2 hpos.le
      have hl1 : 0 ≤ det c a p / det a b c := div_nonneg h3 hpos.le
      have hl2 : 0 ≤ det a b p / det a b c := div_nonneg h1 hpos.le
      have hzero : det a b p = 0 ∨ det b c p = 0 ∨ det c a p = 0 := by
        by_contra hne
        push_neg at hne
        exact hall ⟨lt_of_le_of_ne h1 hne.1.symm, lt_of_le_of_ne h2 hne.2.1.symm, lt_of_le_of_ne h3 hne.2.2.symm⟩
      rcases hzero with hz | hz | hz
      · left; left
        refine ⟨det b c p / det a b c, det c a p / det a b c, hl0, hl1, ?_, ?_⟩
        · rw [hz, zero_div, add_zero] at hsum; exact hsum
        · ext <;> simp [Prod.smul_def, hx, hy, hz]
      · left; right
        refine ⟨det c a p / det a b c, det a b p / det a b c, hl1, hl2, ?_, ?_⟩
        · rw [hz, zero_div, zero_add] at hsum; exact hsum
        · ext <;> simp [Prod.smul_def, hx, hy, hz]
      · right
        refine ⟨det a b p / det a b c, det b c p / det a b c, hl2, hl0, ?_, ?_⟩
        · rw [hz, zero_div, add_zero] at hsum; linarith
        · ext <;> simp [Prod.smul_def, hx, hy, hz] <;> ring
  · rintro (hint | hbd)
    · exact triInt_subset_triClosed a b c hint
    · rw [triClosed_iff_pos hpos]
      rcases hbd with (⟨r, s, hr, hs, hrs, rfl⟩ | ⟨r, s, hr, hs, hrs, rfl⟩) | ⟨r, s, hr, hs, hrs, rfl⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [det_affine a b a b r s hrs, det_self_outer, det_self_right]; ring_nf; linarith
        · rw [det_affine b c a b r s hrs, det_cyc, det_self_outer]; nlinarith
        · rw [det_affine c a a b r s hrs, det_self_right, det_cyc, det_cyc]; nlinarith
      · refine ⟨?_, ?_, ?_⟩
        · rw [det_affine a b b c r s hrs, det_self_right]; nlinarith
        · rw [det_affine b c b c r s hrs, det_self_outer, det_self_right]; ring_nf; linarith
        · rw [det_affine c a b c r s hrs, det_cyc, det_cyc, det_self_outer]; nlinarith
      · refine ⟨?_, ?_, ?_⟩
        · rw [det_affine a b c a r s hrs, det_self_outer]; nlinarith
        · rw [det_affine b c c a r s hrs, det_self_right, det_cyc]; nlinarith
        · rw [det_affine c a c a r s hrs, det_self_outer, det_self_right]; ring_nf; linarith

lemma triInt_disjoint_triBd {a b c : Pt} (_hd : det a b c ≠ 0) :
    Disjoint (triInt a b c) (triBd a b c) := by
  rw [Set.disjoint_left]
  intro p hp hbd
  rcases hbd with (h | h) | h
  · have h0 := det_segment_eq_zero h
    rcases hp with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith
  · have h0 := det_segment_eq_zero h
    rcases hp with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> linarith
  · have h0 := det_segment_eq_zero h
    rcases hp with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> linarith

lemma tri_separation {a b c p q : Pt} (hd : det a b c ≠ 0)
    (hp : p ∈ triInt a b c) (hq : q ∈ triExt a b c) :
    ∃ x ∈ openSegment ℝ p q, x ∈ triBd a b c := by
  wlog hpos : 0 < det a b c generalizing b c
  · have hneg : 0 < det a c b := by rw [det_swap_bc]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hd]
    rw [← triInt_swap_bc] at hp
    rw [← triExt_swap_bc] at hq
    rw [← triBd_swap_bc]
    exact this hneg.ne' hp hq hneg
  have ⟨hp1, hp2, hp3⟩ := (triInt_iff_pos hpos).mp hp
  have hqnot : ¬ (0 ≤ det a b q ∧ 0 ≤ det b c q ∧ 0 ≤ det c a q) := by
    intro h; exact hq ((triClosed_iff_pos hpos).mpr h)
  let t1 : ℝ := if det a b q < 0 then det a b p / (det a b p - det a b q) else 2
  let t2 : ℝ := if det b c q < 0 then det b c p / (det b c p - det b c q) else 2
  let t3 : ℝ := if det c a q < 0 then det c a p / (det c a p - det c a q) else 2
  let t : ℝ := min t1 (min t2 t3)
  have ht_pos : 0 < t := by
    refine lt_min ?_ (lt_min ?_ ?_)
    · dsimp only [t1]; split_ifs with h
      · exact div_pos hp1 (by linarith)
      · norm_num
    · dsimp only [t2]; split_ifs with h
      · exact div_pos hp2 (by linarith)
      · norm_num
    · dsimp only [t3]; split_ifs with h
      · exact div_pos hp3 (by linarith)
      · norm_num
  have ht_lt1 : t < 1 := by
    have hor : det a b q < 0 ∨ det b c q < 0 ∨ det c a q < 0 := by
      by_contra h; push_neg at h; exact hqnot h
    rcases hor with h | h | h
    · calc t ≤ t1 := min_le_left _ _
        _ = det a b p / (det a b p - det a b q) := by simp [t1, h]
        _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    · calc t ≤ min t2 t3 := min_le_right _ _
        _ ≤ t2 := min_le_left _ _
        _ = det b c p / (det b c p - det b c q) := by simp [t2, h]
        _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    · calc t ≤ min t2 t3 := min_le_right _ _
        _ ≤ t3 := min_le_right _ _
        _ = det c a p / (det c a p - det c a q) := by simp [t3, h]
        _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let x : Pt := (1 - t) • p + t • q
  have hx_seg : x ∈ openSegment ℝ p q := ⟨1 - t, t, by linarith, ht_pos, by ring, rfl⟩
  have hd_ge : ∀ (u v : Pt) (hpuv : 0 < det u v p) (ti : ℝ),
      ti = (if det u v q < 0 then det u v p / (det u v p - det u v q) else 2) →
      t ≤ ti → 0 ≤ det u v x := by
    intro u v hpuv ti hti htle
    have haff : det u v x = (1 - t) * det u v p + t * det u v q := det_affine u v p q (1 - t) t (by ring)
    rw [haff]
    by_cases hneg : det u v q < 0
    · rw [hti, if_pos hneg] at htle
      have hden : 0 < det u v p - det u v q := by linarith
      have hmul : t * (det u v p - det u v q) ≤ det u v p := (le_div_iff₀ hden).mp htle
      linarith
    · push_neg at hneg
      nlinarith
  have hx1 : 0 ≤ det a b x := hd_ge a b hp1 t1 rfl (min_le_left _ _)
  have hx2 : 0 ≤ det b c x := hd_ge b c hp2 t2 rfl ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : 0 ≤ det c a x := hd_ge c a hp3 t3 rfl ((min_le_right _ _).trans (min_le_right _ _))
  have hx_closed : x ∈ triClosed a b c := (triClosed_iff_pos hpos).mpr ⟨hx1, hx2, hx3⟩
  have hx_not_int : x ∉ triInt a b c := by
    intro hint
    have ⟨h1, h2, h3⟩ := (triInt_iff_pos hpos).mp hint
    have hmin_eq : t = t1 ∨ t = t2 ∨ t = t3 := by
      rcases min_choice t1 (min t2 t3) with h | h
      · exact Or.inl h
      · rcases min_choice t2 t3 with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hmin_eq with ht1 | ht2 | ht3
    · have hlt2 : t1 < 2 := by linarith
      have hneg : det a b q < 0 := by by_contra h; simp [t1, h] at hlt2
      have ht1' : t = det a b p / (det a b p - det a b q) := by rw [ht1]; simp [t1, hneg]
      have haff : det a b x = (1 - t) * det a b p + t * det a b q := det_affine a b p q (1 - t) t (by ring)
      have hden : det a b p - det a b q ≠ 0 := by linarith
      have hz : det a b x = 0 := by rw [haff, ht1']; field_simp [hden]; ring
      linarith
    · have hlt2 : t2 < 2 := by linarith
      have hneg : det b c q < 0 := by by_contra h; simp [t2, h] at hlt2
      have ht2' : t = det b c p / (det b c p - det b c q) := by rw [ht2]; simp [t2, hneg]
      have haff : det b c x = (1 - t) * det b c p + t * det b c q := det_affine b c p q (1 - t) t (by ring)
      have hden : det b c p - det b c q ≠ 0 := by linarith
      have hz : det b c x = 0 := by rw [haff, ht2']; field_simp [hden]; ring
      linarith
    · have hlt2 : t3 < 2 := by linarith
      have hneg : det c a q < 0 := by by_contra h; simp [t3, h] at hlt2
      have ht3' : t = det c a p / (det c a p - det c a q) := by rw [ht3]; simp [t3, hneg]
      have haff : det c a x = (1 - t) * det c a p + t * det c a q := det_affine c a p q (1 - t) t (by ring)
      have hden : det c a p - det c a q ≠ 0 := by linarith
      have hz : det c a x = 0 := by rw [haff, ht3']; field_simp [hden]; ring
      linarith
  rw [triClosed_eq_triInt_union_triBd hpos.ne'] at hx_closed
  exact ⟨x, hx_seg, hx_closed.resolve_left hx_not_int⟩

lemma tri_det_ne_zero {V : Type*} {G : SimpleGraph V} {pos : V → Pt}
    (hdraw : IsPlaneDrawingG G pos) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    det (pos a) (pos b) (pos c) ≠ 0 := by
  intro h0
  let pa := pos a; let pb := pos b; let pc := pos c
  have hne_ab : pa ≠ pb := fun h => G.ne_of_adj hab (hdraw.1 h)
  have hne_bc : pb ≠ pc := fun h => G.ne_of_adj hbc (hdraw.1 h)
  have hne_ca : pc ≠ pa := fun h => G.ne_of_adj hca (hdraw.1 h)
  let D : ℝ := (pb.1 - pa.1) ^ 2 + (pb.2 - pa.2) ^ 2
  have hD : 0 < D := by
    by_contra hle
    push_neg at hle
    dsimp only [D] at hle
    have h1 : pb.1 - pa.1 = 0 := by nlinarith
    have h2 : pb.2 - pa.2 = 0 := by nlinarith
    exact hne_ab (Prod.ext (by linarith) (by linarith))
  let t : ℝ := ((pb.1 - pa.1) * (pc.1 - pa.1) + (pb.2 - pa.2) * (pc.2 - pa.2)) / D
  have hpc : pc = (1 - t) • pa + t • pb := by
    have h0' : (pb.1 - pa.1) * (pc.2 - pa.2) - (pb.2 - pa.2) * (pc.1 - pa.1) = 0 := h0
    have hDne : (pb.1 - pa.1) ^ 2 + (pb.2 - pa.2) ^ 2 ≠ 0 := hD.ne'
    ext
    · simp only [Prod.smul_def, Prod.fst_add, smul_eq_mul, t, D]
      field_simp [hDne]
      linear_combination -(pb.2 - pa.2) * h0'
    · simp only [Prod.smul_def, Prod.snd_add, smul_eq_mul, t, D]
      field_simp [hDne]
      linear_combination (pb.1 - pa.1) * h0'
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at hpc; simp at hpc; exact hne_ca hpc
  have ht1 : t ≠ 1 := by
    intro h; rw [h] at hpc; simp at hpc; exact hne_bc hpc.symm
  rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
  · -- t < 0: pa ∈ openSegment ℝ pc pb
    have hpa : pa = (1 / (1 - t)) • pc + (-t / (1 - t)) • pb := by
      have hne1 : 1 - t ≠ 0 := by linarith
      rw [hpc]
      ext <;> simp [Prod.smul_def] <;> field_simp [hne1] <;> ring
    exact hdraw.2.1 c b hbc.symm a ⟨1 / (1 - t), -t / (1 - t),
      div_pos zero_lt_one (by linarith), div_pos (by linarith) (by linarith),
      by field_simp [show 1 - t ≠ 0 by linarith]; ring, hpa.symm⟩
  · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
    · -- 0 < t < 1: pc ∈ openSegment ℝ pa pb
      exact hdraw.2.1 a b hab c ⟨1 - t, t, by linarith, hgt0, by ring, hpc.symm⟩
    · -- 1 < t: pb ∈ openSegment ℝ pc pa
      have hpb : pb = (1 / t) • pc + ((t - 1) / t) • pa := by
        have htne : t ≠ 0 := by linarith
        rw [hpc]
        ext <;> simp [Prod.smul_def] <;> field_simp [htne] <;> ring
      exact hdraw.2.1 c a hca b ⟨1 / t, (t - 1) / t,
        div_pos zero_lt_one (by linarith), div_pos (by linarith) (by linarith),
        by field_simp [show t ≠ 0 by linarith]; ring, hpb.symm⟩

lemma segment_eq_open_union_ends (a b : Pt) :
    segment ℝ a b = openSegment ℝ a b ∪ {a, b} := by
  ext p
  constructor
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    by_cases hr0 : r = 0
    · right; right; have hs1 : s = 1 := by linarith
      simp [hr0, hs1]
    · by_cases hs0 : s = 0
      · right; left; have hr1 : r = 1 := by linarith
        simp [hs0, hr1]
      · left; exact ⟨r, s, lt_of_le_of_ne hr (Ne.symm hr0), lt_of_le_of_ne hs (Ne.symm hs0), hrs, rfl⟩
  · rintro (⟨r, s, hr, hs, hrs, rfl⟩ | (hp | hp))
    · exact ⟨r, s, hr.le, hs.le, hrs, rfl⟩
    · rw [hp]; exact left_mem_segment ℝ a b
    · rw [hp]; exact right_mem_segment ℝ a b

lemma openSegment_disjoint_triBd_of_adj {V : Type*} {G : SimpleGraph V} {pos : V → Pt}
    (hdraw : IsPlaneDrawingG G pos) {a b c u v : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (huv : G.Adj u v) (hu : u ≠ a ∧ u ≠ b ∧ u ≠ c) (hv : v ≠ a ∧ v ≠ b ∧ v ≠ c) :
    Disjoint (openSegment ℝ (pos u) (pos v)) (triBd (pos a) (pos b) (pos c)) := by
  rw [Set.disjoint_left]
  intro x hx hbd
  have hseg : ∀ {p q : V}, G.Adj p q → (u ≠ p ∧ u ≠ q) → (v ≠ p ∧ v ≠ q) →
      x ∉ segment ℝ (pos p) (pos q) := by
    intro p q hpq hup hvp hxseg
    rw [segment_eq_open_union_ends] at hxseg
    rcases hxseg with hxopen | (rfl | rfl)
    · have hne : s(u, v) ≠ s(p, q) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hup.1 rfl
        · exact hup.2 rfl
      exact Set.disjoint_left.mp (hdraw.2.2 u v p q huv hpq hne) hx hxopen
    · exact hdraw.2.1 u v huv p hx
    · exact hdraw.2.1 u v huv q hx
  rcases hbd with (h | h) | h
  · exact hseg hab ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ h
  · exact hseg hbc ⟨hu.2.1, hu.2.2⟩ ⟨hv.2.1, hv.2.2⟩ h
  · exact hseg hca ⟨hu.2.2, hu.1⟩ ⟨hv.2.2, hv.1⟩ h

lemma vertex_not_mem_triBd {V : Type*} {G : SimpleGraph V} {pos : V → Pt}
    (hdraw : IsPlaneDrawingG G pos) {a b c w : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hw : w ≠ a ∧ w ≠ b ∧ w ≠ c) :
    pos w ∉ triBd (pos a) (pos b) (pos c) := by
  intro hbd
  have hseg : ∀ {p q : V}, G.Adj p q → w ≠ p → w ≠ q → pos w ∉ segment ℝ (pos p) (pos q) := by
    intro p q hpq hwp hwq hmem
    rw [segment_eq_open_union_ends] at hmem
    rcases hmem with hopen | (h1 | h2)
    · exact hdraw.2.1 p q hpq w hopen
    · exact hwp (hdraw.1 h1)
    · exact hwq (hdraw.1 h2)
  rcases hbd with (h | h) | h
  · exact hseg hab hw.1 hw.2.1 h
  · exact hseg hbc hw.2.1 hw.2.2 h
  · exact hseg hca hw.2.2 hw.1 h

lemma edge_same_side_of_tri {V : Type*} {G : SimpleGraph V} {pos : V → Pt}
    (hdraw : IsPlaneDrawingG G pos) {a b c u v : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (huv : G.Adj u v) (hu : u ≠ a ∧ u ≠ b ∧ u ≠ c) (hv : v ≠ a ∧ v ≠ b ∧ v ≠ c) :
    pos u ∈ triInt (pos a) (pos b) (pos c) ↔ pos v ∈ triInt (pos a) (pos b) (pos c) := by
  have hd := tri_det_ne_zero hdraw hab hbc hca
  have hdisj := openSegment_disjoint_triBd_of_adj hdraw hab hbc hca huv hu hv
  have hu_nbd := vertex_not_mem_triBd hdraw hab hbc hca hu
  have hv_nbd := vertex_not_mem_triBd hdraw hab hbc hca hv
  constructor
  · intro hui
    by_contra hvi
    have hve : pos v ∈ triExt (pos a) (pos b) (pos c) := by
      intro hvc
      rw [triClosed_eq_triInt_union_triBd hd] at hvc
      exact hvc.elim hvi hv_nbd
    rcases tri_separation hd hui hve with ⟨x, hxseg, hxbd⟩
    exact Set.disjoint_left.mp hdisj hxseg hxbd
  · intro hvi
    by_contra hui
    have hue : pos u ∈ triExt (pos a) (pos b) (pos c) := by
      intro huc
      rw [triClosed_eq_triInt_union_triBd hd] at huc
      exact huc.elim hui hu_nbd
    rcases tri_separation hd hvi hue with ⟨x, hxseg, hxbd⟩
    rw [openSegment_symm] at hxseg
    exact Set.disjoint_left.mp hdisj hxseg hxbd

/-! #### 4.1 Applying triangle separation to T₁: unique outer triangle and pairwise disjoint interiors -/

def triPos (pos : Fin 10 → Pt) (i : Fin 16) : Pt × Pt × Pt :=
  let t := triVerts i
  (pos t.1, pos t.2.1, pos t.2.2)

def isOuterTri (pos : Fin 10 → Pt) (i : Fin 16) : Prop :=
  let T := triPos pos i
  ∀ v : Fin 10, inTri i v = false → pos v ∈ triInt T.1 T.2.1 T.2.2

def isNormalTri (pos : Fin 10 → Pt) (i : Fin 16) : Prop :=
  let T := triPos pos i
  ∀ v : Fin 10, inTri i v = false → pos v ∈ triExt T.1 T.2.1 T.2.2

lemma t1_distinct_tri_diff : ∀ i j : Fin 16, i ≠ j →
    (List.finRange 10).any (fun v => inTri i v && !inTri j v) = true := by
  decide

lemma inTri_eq_triple {i : Fin 16} {x1 x2 x3 : Fin 10}
    (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h31 : x3 ≠ x1)
    (hi1 : inTri i x1 = true) (hi2 : inTri i x2 = true) (hi3 : inTri i x3 = true) :
    ∀ x : Fin 10, inTri i x = true ↔ x = x1 ∨ x = x2 ∨ x = x3 := by
  let t := triVerts i
  have hdt := triVerts_distinct i
  let S : Finset (Fin 10) := {t.1, t.2.1, t.2.2}
  let T : Finset (Fin 10) := {x1, x2, x3}
  have hmemS : ∀ y : Fin 10, y ∈ S ↔ inTri i y = true := by
    intro y; simp only [S, inTri, t, Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]; tauto
  have hsub : T ⊆ S := by
    intro y hy
    rw [hmemS]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hdt.2.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hdt.1, hdt.2.2.symm⟩
  have hcardT : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h31.symm⟩
  have heq : T = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x
  rw [← hmemS, ← heq]
  simp only [T, Finset.mem_insert, Finset.mem_singleton]

lemma triInt_eq_of_inTri (pos : Fin 10 → Pt) {i : Fin 16} {x1 x2 x3 : Fin 10}
    (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h31 : x3 ≠ x1)
    (hi1 : inTri i x1 = true) (hi2 : inTri i x2 = true) (hi3 : inTri i x3 = true) :
    triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 =
      triInt (pos x1) (pos x2) (pos x3) := by
  have hset := inTri_eq_triple h12 h23 h31 hi1 hi2 hi3
  have hd := triVerts_distinct i
  let t := triVerts i
  have ht1 : t.1 = x1 ∨ t.1 = x2 ∨ t.1 = x3 := (hset t.1).mp (by simp [inTri, t])
  have ht2 : t.2.1 = x1 ∨ t.2.1 = x2 ∨ t.2.1 = x3 := (hset t.2.1).mp (by simp [inTri, t])
  have ht3 : t.2.2 = x1 ∨ t.2.2 = x2 ∨ t.2.2 = x3 := (hset t.2.2).mp (by simp [inTri, t])
  change triInt (pos t.1) (pos t.2.1) (pos t.2.2) = triInt (pos x1) (pos x2) (pos x3)
  rcases ht1 with h1 | h1 | h1
  · rcases ht2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hd.1
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h3.trans h1.symm) hd.2.2
      · exact absurd (h2.trans h3.symm) hd.2.1
      · rw [h1, h2, h3]
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h3.trans h1.symm) hd.2.2
      · rw [h1, h2, h3]; exact triInt_swap_bc _ _ _
      · exact absurd (h2.trans h3.symm) hd.2.1
  · rcases ht2 with h2 | h2 | h2
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h2.trans h3.symm) hd.2.1
      · exact absurd (h3.trans h1.symm) hd.2.2
      · rw [h1, h2, h3]; rw [triInt_swap_bc, triInt_cyc, triInt_cyc]
    · exact absurd (h1.trans h2.symm) hd.1
    · rcases ht3 with h3 | h3 | h3
      · rw [h1, h2, h3]; exact triInt_cyc _ _ _
      · exact absurd (h3.trans h1.symm) hd.2.2
      · exact absurd (h2.trans h3.symm) hd.2.1
  · rcases ht2 with h2 | h2 | h2
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h2.trans h3.symm) hd.2.1
      · rw [h1, h2, h3]; rw [triInt_cyc, triInt_cyc]
      · exact absurd (h3.trans h1.symm) hd.2.2
    · rcases ht3 with h3 | h3 | h3
      · rw [h1, h2, h3]; rw [triInt_cyc, triInt_swap_bc]
      · exact absurd (h2.trans h3.symm) hd.2.1
      · exact absurd (h3.trans h1.symm) hd.2.2
    · exact absurd (h1.trans h2.symm) hd.1

lemma triClosed_eq_of_inTri (pos : Fin 10 → Pt) {i : Fin 16} {x1 x2 x3 : Fin 10}
    (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h31 : x3 ≠ x1)
    (hi1 : inTri i x1 = true) (hi2 : inTri i x2 = true) (hi3 : inTri i x3 = true) :
    triClosed (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 =
      triClosed (pos x1) (pos x2) (pos x3) := by
  have hset := inTri_eq_triple h12 h23 h31 hi1 hi2 hi3
  have hd := triVerts_distinct i
  let t := triVerts i
  have ht1 : t.1 = x1 ∨ t.1 = x2 ∨ t.1 = x3 := (hset t.1).mp (by simp [inTri, t])
  have ht2 : t.2.1 = x1 ∨ t.2.1 = x2 ∨ t.2.1 = x3 := (hset t.2.1).mp (by simp [inTri, t])
  have ht3 : t.2.2 = x1 ∨ t.2.2 = x2 ∨ t.2.2 = x3 := (hset t.2.2).mp (by simp [inTri, t])
  change triClosed (pos t.1) (pos t.2.1) (pos t.2.2) = triClosed (pos x1) (pos x2) (pos x3)
  rcases ht1 with h1 | h1 | h1
  · rcases ht2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hd.1
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h3.trans h1.symm) hd.2.2
      · exact absurd (h2.trans h3.symm) hd.2.1
      · rw [h1, h2, h3]
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h3.trans h1.symm) hd.2.2
      · rw [h1, h2, h3]; exact triClosed_swap_bc _ _ _
      · exact absurd (h2.trans h3.symm) hd.2.1
  · rcases ht2 with h2 | h2 | h2
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h2.trans h3.symm) hd.2.1
      · exact absurd (h3.trans h1.symm) hd.2.2
      · rw [h1, h2, h3]; rw [triClosed_swap_bc, triClosed_cyc, triClosed_cyc]
    · exact absurd (h1.trans h2.symm) hd.1
    · rcases ht3 with h3 | h3 | h3
      · rw [h1, h2, h3]; exact triClosed_cyc _ _ _
      · exact absurd (h3.trans h1.symm) hd.2.2
      · exact absurd (h2.trans h3.symm) hd.2.1
  · rcases ht2 with h2 | h2 | h2
    · rcases ht3 with h3 | h3 | h3
      · exact absurd (h2.trans h3.symm) hd.2.1
      · rw [h1, h2, h3]; rw [triClosed_cyc, triClosed_cyc]
      · exact absurd (h3.trans h1.symm) hd.2.2
    · rcases ht3 with h3 | h3 | h3
      · rw [h1, h2, h3]; rw [triClosed_cyc, triClosed_swap_bc]
      · exact absurd (h2.trans h3.symm) hd.2.1
      · exact absurd (h3.trans h1.symm) hd.2.2
    · exact absurd (h1.trans h2.symm) hd.1

lemma t1_adj_of_inTri : ∀ (k : Fin 16) (a b : Fin 10),
    inTri k a = true → inTri k b = true → a ≠ b → t1AdjB a b = true := by
  decide

lemma t1_tri_adj (i : Fin 16) :
    let t := triVerts i
    t1Graph.Adj t.1 t.2.1 ∧ t1Graph.Adj t.2.1 t.2.2 ∧ t1Graph.Adj t.2.2 t.1 := by
  have h : ∀ j : Fin 16,
      t1AdjB (triVerts j).1 (triVerts j).2.1 = true ∧
      t1AdjB (triVerts j).2.1 (triVerts j).2.2 = true ∧
      t1AdjB (triVerts j).2.2 (triVerts j).1 = true := by decide
  simpa [t1Graph] using h i

lemma inTri_false_iff (i : Fin 16) (v : Fin 10) :
    inTri i v = false ↔ v ≠ (triVerts i).1 ∧ v ≠ (triVerts i).2.1 ∧ v ≠ (triVerts i).2.2 := by
  simp [inTri, Bool.or_eq_false_iff, and_assoc]

lemma t1_same_side_of_tri {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos) (i : Fin 16) :
    isOuterTri pos i ∨ isNormalTri pos i := by
  have hadj := t1_tri_adj i
  have hd := tri_det_ne_zero hdraw hadj.1 hadj.2.1 hadj.2.2
  have hstep : ∀ n u v, inTri i u = false → reachAvoid i u n v = true →
      (pos u ∈ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 ↔
       pos v ∈ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2) := by
    intro n
    induction n with
    | zero =>
      intro u v _ hr
      simp [reachAvoid] at hr; subst hr; rfl
    | succ n ih =>
      intro u v hu hr
      simp only [reachAvoid, reachAvoidStep, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', List.any_eq_true] at hr
      rcases hr with hr | ⟨hv, w, _, hreach, hwu⟩
      · exact ih u v hu hr
      · have hw_out : inTri i w = false := by
          have hmem_out : ∀ m x y, inTri i x = false → reachAvoid i x m y = true → inTri i y = false := by
            intro m; induction m with
            | zero => intro x y hx h; simp [reachAvoid] at h; subst h; exact hx
            | succ m ihm =>
              intro x y hx h
              simp only [reachAvoid, reachAvoidStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
              rcases h with h | ⟨hy, _⟩
              · exact ihm x y hx h
              · exact hy
          exact hmem_out n u w hu hreach
        have h1 := ih u w hu hreach
        have h2 := edge_same_side_of_tri hdraw hadj.1 hadj.2.1 hadj.2.2 hwu
          ((inTri_false_iff i w).mp hw_out) ((inTri_false_iff i v).mp hv)
        exact h1.trans h2
  -- Pick one vertex outside `triVerts i`
  have hex : ∃ u : Fin 10, inTri i u = false := by
    have : ∀ j : Fin 16, (List.finRange 10).any (fun u => !inTri j u) = true := by decide
    have h := this i
    simp only [List.any_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  rcases hex with ⟨u0, hu0⟩
  by_cases hin : pos u0 ∈ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2
  · left
    intro v hv
    exact (hstep 8 u0 v hu0 (t1_four_connected_bool i u0 v hu0 hv)).mp hin
  · right
    intro v hv
    have hnot : pos v ∉ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 :=
      fun h => hin ((hstep 8 u0 v hu0 (t1_four_connected_bool i u0 v hu0 hv)).mpr h)
    intro hcl
    dsimp only [triPos] at hcl
    rw [triClosed_eq_triInt_union_triBd hd] at hcl
    exact hcl.elim hnot (vertex_not_mem_triBd hdraw hadj.1 hadj.2.1 hadj.2.2 ((inTri_false_iff i v).mp hv))

lemma t1_exists_outer_tri {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos) :
    ∃ i : Fin 16, isOuterTri pos i := by
  -- 1. Pick lexicographically minimum vertex `u`
  let lexLe : Fin 10 → Fin 10 → Prop := fun a b =>
    (pos a).1 < (pos b).1 ∨ ((pos a).1 = (pos b).1 ∧ (pos a).2 ≤ (pos b).2)
  have hlex_min : ∃ u : Fin 10, ∀ w : Fin 10, lexLe u w := by
    classical
    have hfin : (Finset.univ : Finset (Fin 10)).Nonempty := Finset.univ_nonempty
    -- Minimize x, then among those minimizing x, minimize y
    obtain ⟨u1, _, hu1⟩ := Finset.exists_min_image Finset.univ (fun a : Fin 10 => (pos a).1) hfin
    let S := Finset.univ.filter (fun a : Fin 10 => (pos a).1 = (pos u1).1)
    have hS : S.Nonempty := ⟨u1, by simp [S]⟩
    obtain ⟨u, huS, hu2⟩ := Finset.exists_min_image S (fun a : Fin 10 => (pos a).2) hS
    refine ⟨u, fun w => ?_⟩
    have hux : (pos u).1 = (pos u1).1 := (Finset.mem_filter.mp huS).2
    have hle : (pos u).1 ≤ (pos w).1 := hux ▸ hu1 w (Finset.mem_univ w)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, hu2 w ?_⟩
      simp [S, ← hux, heq]
  rcases hlex_min with ⟨u, hu_min⟩
  -- For any w ≠ u, vector (pos w - pos u) lies in the right half-plane H
  have hH : ∀ w : Fin 10, w ≠ u →
      0 < (pos w).1 - (pos u).1 ∨ ((pos w).1 - (pos u).1 = 0 ∧ 0 < (pos w).2 - (pos u).2) := by
    intro w hwu
    rcases hu_min w with hlt | ⟨heq, hle⟩
    · left; linarith
    · right
      refine ⟨by linarith, lt_of_le_of_ne (by linarith) ?_⟩
      intro h0
      exact hwu (hdraw.1 (Prod.ext heq.symm (by linarith)))
  -- For any two distinct neighbors w1, w2 of u, det (pos u) (pos w1) (pos w2) ≠ 0
  have hdet_ne : ∀ w1 w2 : Fin 10, t1Graph.Adj u w1 → t1Graph.Adj u w2 → w1 ≠ w2 →
      det (pos u) (pos w1) (pos w2) ≠ 0 := by
    intro w1 w2 hw1 hw2 hne h0
    have huw1 : w1 ≠ u := (t1Graph.ne_of_adj hw1).symm
    have huw2 : w2 ≠ u := (t1Graph.ne_of_adj hw2).symm
    have hH1 := hH w1 huw1
    have hH2 := hH w2 huw2
    -- In H, collinear with origin means one is a positive scalar multiple of the other
    let p1 := ((pos w1).1 - (pos u).1, (pos w1).2 - (pos u).2)
    let p2 := ((pos w2).1 - (pos u).1, (pos w2).2 - (pos u).2)
    have hcross : p1.1 * p2.2 - p1.2 * p2.1 = 0 := h0
    have hpos_ratio : ∃ c : ℝ, 0 < c ∧ p2.1 = c * p1.1 ∧ p2.2 = c * p1.2 := by
      rcases hH1 with hx1 | ⟨hx1, hy1⟩
      · rcases hH2 with hx2 | ⟨hx2, hy2⟩
        · refine ⟨p2.1 / p1.1, div_pos hx2 hx1, ?_, ?_⟩
          · dsimp only [p1, p2]; field_simp [hx1.ne']
          · dsimp only [p1, p2] at hcross ⊢; field_simp [hx1.ne']; linarith
        · exfalso; dsimp only [p1, p2] at hcross; rw [hx2] at hcross; nlinarith
      · rcases hH2 with hx2 | ⟨hx2, hy2⟩
        · exfalso; dsimp only [p1, p2] at hcross; rw [hx1] at hcross; nlinarith
        · refine ⟨p2.2 / p1.2, div_pos hy2 hy1, ?_, ?_⟩
          · dsimp only [p1, p2]; rw [hx1, hx2, mul_zero]
          · dsimp only [p1, p2]; field_simp [hy1.ne']
    rcases hpos_ratio with ⟨c, hc, hc1, hc2⟩
    have hc_ne1 : c ≠ 1 := by
      intro h1; rw [h1, one_mul] at hc1 hc2
      exact hne (hdraw.1 (Prod.ext (by dsimp [p1, p2] at hc1; linarith) (by dsimp [p1, p2] at hc2; linarith))).symm
    rcases lt_or_gt_of_ne hc_ne1 with hlt | hgt
    · -- 0 < c < 1: pos w2 ∈ openSegment (pos u) (pos w1)
      have hmem : pos w2 ∈ openSegment ℝ (pos u) (pos w1) := by
        refine ⟨1 - c, c, by linarith, hc, by ring, ?_⟩
        ext <;> simp [Prod.smul_def] <;> dsimp [p1, p2] at hc1 hc2 <;> linarith
      exact hdraw.2.1 u w1 hw1 w2 hmem
    · -- c > 1: pos w1 ∈ openSegment (pos u) (pos w2)
      have hmem : pos w1 ∈ openSegment ℝ (pos u) (pos w2) := by
        refine ⟨1 - 1 / c, 1 / c, by rw [sub_pos, div_lt_one hc]; exact hgt,
          div_pos zero_lt_one hc, by ring, ?_⟩
        ext <;> simp [Prod.smul_def] <;> field_simp [hc.ne'] <;> dsimp [p1, p2] at hc1 hc2 <;> linarith
      exact hdraw.2.1 u w2 hw2 w1 hmem
  -- Transitivity of `det (pos u) (pos a) (pos b) > 0` on `H`
  have htrans : ∀ a b c : Fin 10, a ≠ u → b ≠ u → c ≠ u →
      0 < det (pos u) (pos a) (pos b) → 0 < det (pos u) (pos b) (pos c) →
      0 < det (pos u) (pos a) (pos c) := by
    intro a b c hau hbu hcu hab hbc
    rcases hH a hau with hax | ⟨hax, hay⟩ <;>
    rcases hH b hbu with hbx | ⟨hbx, hby⟩ <;>
    rcases hH c hcu with hcx | ⟨hcx, hcy⟩
    · simp only [det] at hab hbc ⊢
      have : ((pos b).1 - (pos u).1) * (((pos a).1 - (pos u).1) * ((pos c).2 - (pos u).2) -
          ((pos a).2 - (pos u).2) * ((pos c).1 - (pos u).1)) =
        ((pos c).1 - (pos u).1) * (((pos a).1 - (pos u).1) * ((pos b).2 - (pos u).2) -
          ((pos a).2 - (pos u).2) * ((pos b).1 - (pos u).1)) +
        ((pos a).1 - (pos u).1) * (((pos b).1 - (pos u).1) * ((pos c).2 - (pos u).2) -
          ((pos b).2 - (pos u).2) * ((pos c).1 - (pos u).1)) := by ring
      nlinarith
    · simp only [det] at ⊢; rw [hcx]; nlinarith
    · simp only [det] at hbc; rw [hbx] at hbc; nlinarith
    · simp only [det] at hbc; rw [hbx, hcx] at hbc; linarith
    · simp only [det] at hab; rw [hax] at hab; nlinarith
    · simp only [det] at hab; rw [hax] at hab; nlinarith
    · simp only [det] at hab; rw [hax, hbx] at hab; linarith
    · simp only [det] at hab; rw [hax, hbx] at hab; linarith
  -- Existence of minimum neighbor `w_min` of `u` in `N(u)` under `det > 0`
  have hN_nonempty : ∃ w : Fin 10, t1Graph.Adj u w := by
    have : ∀ x : Fin 10, (List.finRange 10).any (fun w => t1AdjB x w) = true := by decide
    have h := this u
    simp only [List.any_eq_true] at h
    rcases h with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  have hex_min_nbr : ∃ wmin : Fin 10, t1Graph.Adj u wmin ∧
      ∀ w : Fin 10, t1Graph.Adj u w → w ≠ wmin → 0 < det (pos u) (pos wmin) (pos w) := by
    -- Induction on finite subsets of N(u)
    classical
    let N : Finset (Fin 10) := Finset.univ.filter (fun w => t1Graph.Adj u w)
    have hNne : N.Nonempty := by
      rcases hN_nonempty with ⟨w, hw⟩; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hgen : ∀ (S : Finset (Fin 10)), S.Nonempty → (∀ w ∈ S, t1Graph.Adj u w) →
        ∃ m ∈ S, ∀ w ∈ S, w ≠ m → 0 < det (pos u) (pos m) (pos w) := by
      intro S
      induction S using Finset.induction with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a s ha ih =>
        intro _ hsub
        by_cases hs : s.Nonempty
        · obtain ⟨m, hm, hmin⟩ := ih hs (fun w hw => hsub w (Finset.mem_insert_of_mem hw))
          have ham : a ≠ m := fun h => ha (h ▸ hm)
          have hne := hdet_ne a m (hsub a (Finset.mem_insert_self _ _)) (hsub m (Finset.mem_insert_of_mem hm)) ham
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · -- det u a m < 0, so det u m a > 0; m stays min!
            refine ⟨m, Finset.mem_insert_of_mem hm, fun w hw hwm => ?_⟩
            rcases Finset.mem_insert.mp hw with hwa' | hws
            · subst hwa'
              have : det (pos u) (pos m) (pos w) = -det (pos u) (pos w) (pos m) := det_swap_bc _ _ _
              linarith
            · exact hmin w hws hwm
          · -- det u a m > 0; a is new min!
            refine ⟨a, Finset.mem_insert_self _ _, fun w hw hwa => ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hws
            · exact absurd rfl hwa
            · by_cases hwm : w = m
              · subst hwm; exact hgt
              · exact htrans a m w (t1Graph.ne_of_adj (hsub a (Finset.mem_insert_self _ _))).symm
                  (t1Graph.ne_of_adj (hsub m (Finset.mem_insert_of_mem hm))).symm
                  (t1Graph.ne_of_adj (hsub w (Finset.mem_insert_of_mem hws))).symm hgt (hmin w hws hwm)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          refine ⟨a, Finset.mem_singleton_self a, fun w hw hwa => ?_⟩
          exact absurd (Finset.mem_singleton.mp hw) hwa
    obtain ⟨m, hm, hmin⟩ := hgen N hNne (fun w hw => (Finset.mem_filter.mp hw).2)
    exact ⟨m, (Finset.mem_filter.mp hm).2, fun w hw hwm => hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) hwm⟩
  rcases hex_min_nbr with ⟨wmin, huwmin, hmin_det⟩
  -- Find the 2 distinct triangles sharing edge (u, wmin) and their third vertices v1, v2
  have htwo : ∃ (i1 i2 : Fin 16) (v1 v2 : Fin 10),
      i1 ≠ i2 ∧ v1 ≠ v2 ∧
      inTri i1 u = true ∧ inTri i1 wmin = true ∧ inTri i1 v1 = true ∧
      inTri i2 u = true ∧ inTri i2 wmin = true ∧ inTri i2 v2 = true ∧
      v1 ≠ u ∧ v1 ≠ wmin ∧ v2 ≠ u ∧ v2 ≠ wmin ∧
      t1Graph.Adj u v1 ∧ t1Graph.Adj wmin v1 ∧ t1Graph.Adj u v2 ∧ t1Graph.Adj wmin v2 := by
    let tris := (List.finRange 16).filter (fun i => inTri i u && inTri i wmin)
    have hlen : tris.length = 2 := edge_shared_by_two u wmin huwmin
    have hnd : tris.Nodup := (List.nodup_finRange 16).filter _
    cases htris : tris with
    | nil => simp [htris] at hlen
    | cons i1 rest =>
      cases rest with
      | nil => simp [htris] at hlen
      | cons i2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [htris] at hlen
        | nil =>
          have hi12 : i1 ≠ i2 := by
            rw [htris] at hnd; exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
          have hm1 : inTri i1 u = true ∧ inTri i1 wmin = true := by
            have hmem : i1 ∈ tris := by rw [htris]; exact List.mem_cons_self
            simpa [tris, Bool.and_eq_true] using (List.mem_filter.mp hmem).2
          have hm2 : inTri i2 u = true ∧ inTri i2 wmin = true := by
            have hmem : i2 ∈ tris := by rw [htris]; exact List.mem_cons_of_mem _ List.mem_cons_self
            simpa [tris, Bool.and_eq_true] using (List.mem_filter.mp hmem).2
          let third (i : Fin 16) : Fin 10 :=
            let t := triVerts i
            if t.1 != u && t.1 != wmin then t.1
            else if t.2.1 != u && t.2.1 != wmin then t.2.1
            else t.2.2
          have hthird : ∀ i : Fin 16, inTri i u = true → inTri i wmin = true →
              inTri i (third i) = true ∧ third i ≠ u ∧ third i ≠ wmin ∧
              t1Graph.Adj u (third i) ∧ t1Graph.Adj wmin (third i) := by
            intro i hiu hiw
            have hd := triVerts_distinct i
            have hadj := t1_tri_adj i
            have huw : u ≠ wmin := t1Graph.ne_of_adj huwmin
            simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hiu hiw
            dsimp only [third]
            split_ifs with h1 h2
            · simp only [Bool.and_eq_true, bne_iff_ne] at h1
              refine ⟨by simp [inTri], h1.1, h1.2, ?_, ?_⟩
              · rcases hiu with (rfl | rfl) | rfl
                · exact absurd rfl h1.1
                · exact hadj.1.symm
                · exact hadj.2.2
              · rcases hiw with (rfl | rfl) | rfl
                · exact absurd rfl h1.2
                · exact hadj.1.symm
                · exact hadj.2.2
            · simp only [Bool.and_eq_true, bne_iff_ne] at h2
              refine ⟨by simp [inTri], h2.1, h2.2, ?_, ?_⟩
              · rcases hiu with (rfl | rfl) | rfl
                · exact hadj.1
                · exact absurd rfl h2.1
                · exact hadj.2.1.symm
              · rcases hiw with (rfl | rfl) | rfl
                · exact hadj.1
                · exact absurd rfl h2.2
                · exact hadj.2.1.symm
            · simp only [Bool.and_eq_true, bne_iff_ne, not_and, not_not] at h1 h2
              have h3u : (triVerts i).2.2 ≠ u := by
                intro h
                rcases hiw with (hw | hw) | hw
                · by_cases h2u : (triVerts i).2.1 = u
                  · exact hd.2.1 (h2u.trans h.symm)
                  · exact hd.1 (hw.symm.trans (h2 h2u).symm)
                · by_cases h1u : (triVerts i).1 = u
                  · exact hd.2.2 (h.trans h1u.symm)
                  · exact hd.1 ((h1 h1u).trans hw)
                · exact huw (h.symm.trans hw.symm)
              have h3w : (triVerts i).2.2 ≠ wmin := by
                intro h
                rcases hiu with (hu' | hu') | hu'
                · by_cases h2u : (triVerts i).2.1 = u
                  · exact hd.1 (hu'.symm.trans h2u.symm)
                  · exact hd.2.1 ((h2 h2u).trans h.symm)
                · by_cases h1u : (triVerts i).1 = u
                  · exact hd.1 (h1u.trans hu')
                  · exact hd.2.2 (h.trans (h1 h1u).symm)
                · exact huw (hu'.trans h)
              refine ⟨by simp [inTri], h3u, h3w, ?_, ?_⟩
              · rcases hiu with (rfl | rfl) | rfl
                · exact hadj.2.2.symm
                · exact hadj.2.1
                · exact absurd rfl h3u
              · rcases hiw with (rfl | rfl) | rfl
                · exact hadj.2.2.symm
                · exact hadj.2.1
                · exact absurd rfl h3w
          have ht1 := hthird i1 hm1.1 hm1.2
          have ht2 := hthird i2 hm2.1 hm2.2
          have hv12 : third i1 ≠ third i2 := by
            intro heq
            have hdiff := t1_distinct_tri_diff i1 i2 hi12
            simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdiff
            rcases hdiff with ⟨x, _, hx1, hx2⟩
            have hsub := inTri_eq_triple (t1Graph.ne_of_adj huwmin) ht1.2.2.1.symm ht1.2.1 hm1.1 hm1.2 ht1.1 x
            rcases hsub.mp hx1 with rfl | rfl | rfl
            · exact Bool.false_ne_true (hx2.symm.trans hm2.1)
            · exact Bool.false_ne_true (hx2.symm.trans hm2.2)
            · exact Bool.false_ne_true (hx2.symm.trans (heq ▸ ht2.1))
          exact ⟨i1, i2, third i1, third i2, hi12, hv12,
            hm1.1, hm1.2, ht1.1, hm2.1, hm2.2, ht2.1,
            ht1.2.1, ht1.2.2.1, ht2.2.1, ht2.2.2.1,
            ht1.2.2.2.1, ht1.2.2.2.2, ht2.2.2.2.1, ht2.2.2.2.2⟩
  rcases htwo with ⟨i1, i2, v1, v2, hi12, hv12, hi1u, hi1w, hi1v1, hi2u, hi2w, hi2v2,
    hv1u, hv1w, hv2u, hv2w, huv1, hwv1, huv2, hwv2⟩
  -- Helper: given u, wmin, v1, v2 with det u wmin v1 > 0, det u wmin v2 > 0, det u v1 v2 > 0,
  -- we must have pos v1 ∈ triInt (pos u) (pos wmin) (pos v2), which forces isOuterTri pos i2!
  have hcore : ∀ (j1 j2 : Fin 16) (a1 a2 : Fin 10),
      a1 ≠ a2 → a1 ≠ u → a1 ≠ wmin → a2 ≠ u → a2 ≠ wmin →
      inTri j2 u = true → inTri j2 wmin = true → inTri j2 a2 = true →
      t1Graph.Adj u a1 → t1Graph.Adj wmin a1 → t1Graph.Adj u a2 → t1Graph.Adj wmin a2 →
      0 < det (pos u) (pos a1) (pos a2) →
      isOuterTri pos j2 := by
    intro j1 j2 a1 a2 ha12 ha1u ha1w ha2u ha2w hj2u hj2w hj2a2 hua1 hwa1 hua2 hwa2 h12
    have h1 : 0 < det (pos u) (pos wmin) (pos a1) := hmin_det a1 hua1 ha1w
    have h2 : 0 < det (pos u) (pos wmin) (pos a2) := hmin_det a2 hua2 ha2w
    -- Check sign of det (pos wmin) (pos a2) (pos a1):
    have hthird : 0 < det (pos wmin) (pos a2) (pos a1) := by
      by_contra hle
      push_neg at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · -- Crossing between openSegment (pos u) (pos a1) and openSegment (pos wmin) (pos a2)!
        let pu := pos u; let pw := pos wmin; let p1 := pos a1; let p2 := pos a2
        let dA := det pu pw p2
        let dB := -det pw p2 p1
        let dC := det pu pw p1
        let dD := det pu p1 p2
        have hsum_d : dA + dB = dC + dD := by
          have := det_sum pu pw p2 p1
          have hcyc : det p2 pu p1 = det pu p1 p2 := by rw [det_cyc, det_cyc]
          dsimp only [dA, dB, dC, dD]; linarith
        have hden : 0 < dA + dB := by dsimp only [dA, dB]; linarith
        let t := dA / (dA + dB)
        let s := dC / (dC + dD)
        have ht0 : 0 < t := div_pos h2 hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by dsimp only [dB]; linarith)
        have hs0 : 0 < s := div_pos h1 (by linarith)
        have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by dsimp only [dD]; linarith)
        have heq_pt : (1 - t) • pu + t • p1 = (1 - s) • pw + s • p2 := by
          have hden_ne : dA + dB ≠ 0 := hden.ne'
          have h1mt : 1 - t = dB / (dA + dB) := by dsimp only [t]; field_simp [hden_ne]; ring
          have h1ms : 1 - s = dD / (dA + dB) := by dsimp only [s]; rw [← hsum_d]; field_simp [hden_ne]; linarith [hsum_d]
          have hs' : s = dC / (dA + dB) := by dsimp only [s]; rw [← hsum_d]
          have ht' : t = dA / (dA + dB) := rfl
          have hnum1 : dB * pu.1 + dA * p1.1 = dD * pw.1 + dC * p2.1 := by
            dsimp only [dA, dB, dC, dD, det]; ring
          have hnum2 : dB * pu.2 + dA * p1.2 = dD * pw.2 + dC * p2.2 := by
            dsimp only [dA, dB, dC, dD, det]; ring
          ext
          · simp only [Prod.smul_def, Prod.fst_add, smul_eq_mul]
            rw [h1mt, ht', h1ms, hs']
            field_simp [hden_ne]
            exact hnum1
          · simp only [Prod.smul_def, Prod.snd_add, smul_eq_mul]
            rw [h1mt, ht', h1ms, hs']
            field_simp [hden_ne]
            exact hnum2
        have hne_edge : s(u, a1) ≠ s(wmin, a2) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact t1Graph.ne_of_adj huwmin h'
          · exact ha2u h'.symm
        have hx1 : (1 - t) • pu + t • p1 ∈ openSegment ℝ pu p1 := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
        have hx2 : (1 - t) • pu + t • p1 ∈ openSegment ℝ pw p2 := ⟨1 - s, s, by linarith, hs0, by ring, heq_pt.symm⟩
        exact Set.disjoint_left.mp (hdraw.2.2 u a1 wmin a2 hua1 hwa2 hne_edge) hx1 hx2
      · -- det pw p2 p1 = 0: pos a1 ∈ openSegment (pos wmin) (pos a2)!
        have ⟨hsum, hx, hy⟩ := bary_coords (a := pos u) (b := pos wmin) (c := pos a2) (p := pos a1) h2.ne'
        rw [heq, zero_div, zero_add] at hsum
        have hl1 : 0 < det (pos a2) (pos u) (pos a1) / det (pos u) (pos wmin) (pos a2) := by
          rw [det_cyc, det_cyc]; exact div_pos h12 h2
        have hl2 : 0 < det (pos u) (pos wmin) (pos a1) / det (pos u) (pos wmin) (pos a2) :=
          div_pos h1 h2
        have hmem : pos a1 ∈ openSegment ℝ (pos wmin) (pos a2) := by
          refine ⟨det (pos a2) (pos u) (pos a1) / det (pos u) (pos wmin) (pos a2),
                  det (pos u) (pos wmin) (pos a1) / det (pos u) (pos wmin) (pos a2),
                  hl1, hl2, hsum, ?_⟩
          ext <;> simp [Prod.smul_def, hx, hy, heq]
        exact hdraw.2.1 wmin a2 hwa2 a1 hmem
    -- Now pos a1 ∈ triInt (pos u) (pos wmin) (pos a2)!
    have ha1_in : pos a1 ∈ triInt (pos u) (pos wmin) (pos a2) :=
      Or.inl ⟨h1, hthird, by rw [det_cyc, det_cyc]; exact h12⟩
    -- Identify triInt (triPos pos j2) with triInt (pos u) (pos wmin) (pos a2)
    have htri_eq : triInt (triPos pos j2).1 (triPos pos j2).2.1 (triPos pos j2).2.2 =
        triInt (pos u) (pos wmin) (pos a2) :=
      triInt_eq_of_inTri pos (t1Graph.ne_of_adj huwmin) ha2w.symm ha2u hj2u hj2w hj2a2
    have ha1_out : inTri j2 a1 = false := by
      by_contra h
      have ht : inTri j2 a1 = true := by cases hc : inTri j2 a1 <;> simp_all
      rcases (inTri_eq_triple (t1Graph.ne_of_adj huwmin) ha2w.symm ha2u hj2u hj2w hj2a2 a1).mp ht with
        rfl | rfl | rfl
      · exact ha1u rfl
      · exact ha1w rfl
      · exact ha12 rfl
    rcases t1_same_side_of_tri hdraw j2 with hout | hnorm
    · exact hout
    · exfalso
      have hext := hnorm a1 ha1_out
      have hint : pos a1 ∈ triInt (triPos pos j2).1 (triPos pos j2).2.1 (triPos pos j2).2.2 := htri_eq ▸ ha1_in
      exact hext (triInt_subset_triClosed _ _ _ hint)
  have hne12 := hdet_ne v1 v2 huv1 huv2 hv12
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · have hpos21 : 0 < det (pos u) (pos v2) (pos v1) := by
      rw [det_swap_bc]; linarith
    exact ⟨i1, hcore i2 i1 v2 v1 hv12.symm hv2u hv2w hv1u hv1w hi1u hi1w hi1v1 huv2 hwv2 huv1 hwv1 hpos21⟩
  · exact ⟨i2, hcore i1 i2 v1 v2 hv12 hv1u hv1w hv2u hv2w hi2u hi2w hi2v2 huv1 hwv1 huv2 hwv2 hgt⟩

lemma triInt_of_bary_in_triClosed_with_one_triInt {a b c p q r x : Pt}
    (hd : det a b c ≠ 0) (hd2 : det p q r ≠ 0)
    (hx : x ∈ triInt p q r)
    (hp : p ∈ triClosed a b c) (hq : q ∈ triClosed a b c) (hr : r ∈ triClosed a b c)
    (hone : p ∈ triInt a b c ∨ q ∈ triInt a b c ∨ r ∈ triInt a b c) :
    x ∈ triInt a b c := by
  wlog hpos : 0 < det a b c generalizing b c
  · have hneg : 0 < det a c b := by rw [det_swap_bc]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hd]
    rw [← triInt_swap_bc]
    rw [← triClosed_swap_bc] at hp hq hr
    rw [← triInt_swap_bc, ← triInt_swap_bc, ← triInt_swap_bc] at hone
    exact this hneg.ne' hp hq hr hone hneg
  wlog hpos2 : 0 < det p q r generalizing q r
  · have hneg2 : 0 < det p r q := by rw [det_swap_bc]; linarith [lt_of_le_of_ne (not_lt.mp hpos2) hd2]
    rw [← triInt_swap_bc] at hx
    exact this hneg2.ne' hx hr hq (by tauto) hneg2
  have ⟨hx1, hx2, hx3⟩ := (triInt_iff_pos hpos2).mp hx
  have hl0 : 0 < det q r x / det p q r := div_pos hx2 hpos2
  have hl1 : 0 < det r p x / det p q r := div_pos hx3 hpos2
  have hl2 : 0 < det p q x / det p q r := div_pos hx1 hpos2
  have hpc := (triClosed_iff_pos hpos).mp hp
  have hqc := (triClosed_iff_pos hpos).mp hq
  have hrc := (triClosed_iff_pos hpos).mp hr
  rw [triInt_iff_pos hpos]
  refine ⟨?_, ?_, ?_⟩
  · rw [det_bary (a := p) (b := q) (c := r) hpos2.ne']
    rcases hone with h | h | h
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.1, hqc.1, hrc.1]
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.1, hqc.1, hrc.1]
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.1, hqc.1, hrc.1]
  · rw [det_bary (a := p) (b := q) (c := r) hpos2.ne']
    rcases hone with h | h | h
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.2.1, hqc.2.1, hrc.2.1]
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.2.1, hqc.2.1, hrc.2.1]
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.2.1, hqc.2.1, hrc.2.1]
  · rw [det_bary (a := p) (b := q) (c := r) hpos2.ne']
    rcases hone with h | h | h
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.2.2, hqc.2.2, hrc.2.2]
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.2.2, hqc.2.2, hrc.2.2]
    · have := (triInt_iff_pos hpos).mp h; nlinarith [hpc.2.2, hqc.2.2, hrc.2.2]

lemma mem_triClosed_of_inTri {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    (i : Fin 16) (v : Fin 10) (hv : inTri i v = true) :
    pos v ∈ triClosed (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 := by
  have hadj := t1_tri_adj i
  have hd := tri_det_ne_zero hdraw hadj.1 hadj.2.1 hadj.2.2
  dsimp only [triPos]
  rw [triClosed_eq_triInt_union_triBd hd]
  right
  simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with (rfl | rfl) | rfl
  · left; left; exact left_mem_segment ℝ _ _
  · left; left; exact right_mem_segment ℝ _ _
  · right; exact left_mem_segment ℝ _ _

lemma not_mem_triInt_of_inTri {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    (i : Fin 16) (v : Fin 10) (hv : inTri i v = true) :
    pos v ∉ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 := by
  have hadj := t1_tri_adj i
  have hd := tri_det_ne_zero hdraw hadj.1 hadj.2.1 hadj.2.2
  intro hint
  have hbd : pos v ∈ triBd (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 := by
    simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (rfl | rfl) | rfl
    · left; left; exact left_mem_segment ℝ _ _
    · left; left; exact right_mem_segment ℝ _ _
    · right; exact left_mem_segment ℝ _ _
  exact Set.disjoint_left.mp (triInt_disjoint_triBd hd) hint hbd

lemma t1_outer_tri_unique {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {i1 i2 : Fin 16} (h1 : isOuterTri pos i1) (h2 : isOuterTri pos i2) : i1 = i2 := by
  by_contra hne
  have ha := t1_distinct_tri_diff i1 i2 hne
  have hb := t1_distinct_tri_diff i2 i1 (Ne.symm hne)
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ha hb
  rcases ha with ⟨a, _, ha1, ha2⟩
  rcases hb with ⟨b, _, hb2, hb1⟩
  have ha_in2 : pos a ∈ triInt (triPos pos i2).1 (triPos pos i2).2.1 (triPos pos i2).2.2 := h2 a ha2
  have hmem_cl1 : ∀ v : Fin 10, pos v ∈ triClosed (triPos pos i1).1 (triPos pos i1).2.1 (triPos pos i1).2.2 := by
    intro v
    cases hv : inTri i1 v
    · exact triInt_subset_triClosed _ _ _ (h1 v hv)
    · exact mem_triClosed_of_inTri hdraw i1 v hv
  have hb_in1 : pos b ∈ triInt (triPos pos i1).1 (triPos pos i1).2.1 (triPos pos i1).2.2 := h1 b hb1
  have hone : pos (triVerts i2).1 ∈ triInt (triPos pos i1).1 (triPos pos i1).2.1 (triPos pos i1).2.2 ∨
      pos (triVerts i2).2.1 ∈ triInt (triPos pos i1).1 (triPos pos i1).2.1 (triPos pos i1).2.2 ∨
      pos (triVerts i2).2.2 ∈ triInt (triPos pos i1).1 (triPos pos i1).2.1 (triPos pos i1).2.2 := by
    simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hb2
    rcases hb2 with (rfl | rfl) | rfl
    · exact Or.inl hb_in1
    · exact Or.inr (Or.inl hb_in1)
    · exact Or.inr (Or.inr hb_in1)
  have hd1 := tri_det_ne_zero hdraw (t1_tri_adj i1).1 (t1_tri_adj i1).2.1 (t1_tri_adj i1).2.2
  have hd2 := tri_det_ne_zero hdraw (t1_tri_adj i2).1 (t1_tri_adj i2).2.1 (t1_tri_adj i2).2.2
  have ha_in1 := triInt_of_bary_in_triClosed_with_one_triInt hd1 hd2 ha_in2
    (hmem_cl1 _) (hmem_cl1 _) (hmem_cl1 _) hone
  exact not_mem_triInt_of_inTri hdraw i1 a ha1 ha_in1

lemma t1_normal_triInt_disjoint {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {i j : Fin 16} (hij : i ≠ j) (hi : isNormalTri pos i) (hj : isNormalTri pos j) :
    Disjoint (triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2)
             (triInt (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hdi := tri_det_ne_zero hdraw (t1_tri_adj i).1 (t1_tri_adj i).2.1 (t1_tri_adj i).2.2
  have hdj := tri_det_ne_zero hdraw (t1_tri_adj j).1 (t1_tri_adj j).2.1 (t1_tri_adj j).2.2
  -- Pick a vertex v ∈ j \ i
  have hv_ex := t1_distinct_tri_diff j i hij.symm
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv_ex
  rcases hv_ex with ⟨v, _, hvj, hvi⟩
  have hv_ext_i : pos v ∈ triExt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 := hi v hvi
  rcases tri_separation hdi hpi hv_ext_i with ⟨x, hxseg, hxbdi⟩
  -- Since p ∈ triInt j and pos v ∈ triClosed j, openSegment p (pos v) ⊆ triInt j!
  have hx_in_j : x ∈ triInt (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2 := by
    have hv_cl_j := mem_triClosed_of_inTri hdraw j v hvj
    rcases lt_or_gt_of_ne hdj with hneg | hpos
    · have hpos' : 0 < det (triPos pos j).1 (triPos pos j).2.2 (triPos pos j).2.1 := by
        dsimp only [triPos]
        rw [det_swap_bc]; linarith
      rw [← triInt_swap_bc] at hpj ⊢
      rw [← triClosed_swap_bc] at hv_cl_j
      exact openSegment_subset_triInt_of_triInt_triClosed hpos' hpj hv_cl_j hxseg
    · exact openSegment_subset_triInt_of_triInt_triClosed hpos hpj hv_cl_j hxseg
  -- No vertex w : Fin 10 lies in triInt j (since j is normal)
  have hno_vert_j : ∀ w : Fin 10, pos w ∉ triInt (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2 := by
    intro w
    cases hw : inTri j w
    · exact fun h => hj w hw (triInt_subset_triClosed _ _ _ h)
    · exact not_mem_triInt_of_inTri hdraw j w hw
  -- Now x ∈ triBd i and x ∈ triInt j; analyze which edge (u, w) of i contains x
  have hedge_elim : ∀ u w : Fin 10, t1Graph.Adj u w →
      x ∈ segment ℝ (pos u) (pos w) → False := by
    intro u w huw hxuw
    rw [segment_eq_open_union_ends] at hxuw
    rcases hxuw with hxopen | (rfl | rfl)
    · -- x ∈ openSegment (pos u) (pos w) and x ∈ triInt j
      by_cases huj : inTri j u = true
      · by_cases hwj : inTri j w = true
        · -- Both u, w ∈ j, so segment (pos u) (pos w) ⊆ triBd j!
          have hsub_bd : x ∈ triBd (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2 := by
            simp only [inTri, Bool.or_eq_true, beq_iff_eq] at huj hwj
            have hne := t1Graph.ne_of_adj huw
            have hxcl : x ∈ segment ℝ (pos u) (pos w) := openSegment_subset_segment ℝ _ _ hxopen
            rcases huj with (hu' | hu') | hu' <;> rcases hwj with (hw' | hw') | hw'
            all_goals rw [hu', hw'] at hxcl
            all_goals try exact absurd (hu'.trans hw'.symm) hne
            · exact Or.inl (Or.inl hxcl)
            · exact Or.inr (by rwa [segment_symm])
            · exact Or.inl (Or.inl (by rwa [segment_symm]))
            · exact Or.inl (Or.inr hxcl)
            · exact Or.inr hxcl
            · exact Or.inl (Or.inr (by rwa [segment_symm]))
          exact Set.disjoint_left.mp (triInt_disjoint_triBd hdj) hx_in_j hsub_bd
        · -- w ∉ j, so pos w ∈ triExt j; openSegment x (pos w) ⊆ openSegment (pos u) (pos w) hits triBd j!
          have hw_f : inTri j w = false := Bool.eq_false_iff.mpr hwj
          rcases tri_separation hdj hx_in_j (hj w hw_f) with ⟨y, hyseg, hybd⟩
          have hy_open : y ∈ openSegment ℝ (pos u) (pos w) := by
            rcases hxopen with ⟨r1, s1, hr1, hs1, hrs1, rfl⟩
            rcases hyseg with ⟨r2, s2, hr2, hs2, hrs2, rfl⟩
            refine ⟨r2 * r1, r2 * s1 + s2, by positivity, by positivity, by nlinarith, ?_⟩
            ext <;> simp [Prod.smul_def] <;> ring
          -- y ∈ openSegment (pos u) (pos w) ∩ triBd j, where w ∉ j so s(u,w) is not an edge of j!
          have hseg_not : ∀ p q : Fin 10, t1Graph.Adj p q → inTri j p = true → inTri j q = true →
              y ∉ segment ℝ (pos p) (pos q) := by
            intro p q hpq hpj' hqj' hyseg'
            rw [segment_eq_open_union_ends] at hyseg'
            rcases hyseg' with hyopen' | (rfl | rfl)
            · have hne : s(u, w) ≠ s(p, q) := by
                intro h
                rcases Sym2.eq_iff.mp h with ⟨_, hEq⟩ | ⟨hEq, _⟩ <;> simp_all
              exact Set.disjoint_left.mp (hdraw.2.2 u w p q huw hpq hne) hy_open hyopen'
            · exact hdraw.2.1 u w huw p hy_open
            · exact hdraw.2.1 u w huw q hy_open
          rcases hybd with (h | h) | h
          · exact hseg_not _ _ (t1_tri_adj j).1 (by simp [inTri]) (by simp [inTri]) h
          · exact hseg_not _ _ (t1_tri_adj j).2.1 (by simp [inTri]) (by simp [inTri]) h
          · exact hseg_not _ _ (t1_tri_adj j).2.2 (by simp [inTri]) (by simp [inTri]) h
      · -- u ∉ j, symmetric!
        have hu_f : inTri j u = false := Bool.eq_false_iff.mpr huj
        rcases tri_separation hdj hx_in_j (hj u hu_f) with ⟨y, hyseg, hybd⟩
        have hy_open : y ∈ openSegment ℝ (pos u) (pos w) := by
          rcases hxopen with ⟨r1, s1, hr1, hs1, hrs1, rfl⟩
          rcases hyseg with ⟨r2, s2, hr2, hs2, hrs2, rfl⟩
          refine ⟨r2 * r1 + s2, r2 * s1, by positivity, by positivity, by nlinarith, ?_⟩
          ext <;> simp [Prod.smul_def] <;> ring
        have hseg_not : ∀ p q : Fin 10, t1Graph.Adj p q → inTri j p = true → inTri j q = true →
            y ∉ segment ℝ (pos p) (pos q) := by
          intro p q hpq hpj' hqj' hyseg'
          rw [segment_eq_open_union_ends] at hyseg'
          rcases hyseg' with hyopen' | (rfl | rfl)
          · have hne : s(u, w) ≠ s(p, q) := by
              intro h
              rcases Sym2.eq_iff.mp h with ⟨hEq, _⟩ | ⟨_, hEq⟩ <;> simp_all
            exact Set.disjoint_left.mp (hdraw.2.2 u w p q huw hpq hne) hy_open hyopen'
          · exact hdraw.2.1 u w huw p hy_open
          · exact hdraw.2.1 u w huw q hy_open
        rcases hybd with (h | h) | h
        · exact hseg_not _ _ (t1_tri_adj j).1 (by simp [inTri]) (by simp [inTri]) h
        · exact hseg_not _ _ (t1_tri_adj j).2.1 (by simp [inTri]) (by simp [inTri]) h
        · exact hseg_not _ _ (t1_tri_adj j).2.2 (by simp [inTri]) (by simp [inTri]) h
    · exact hno_vert_j u hx_in_j
    · exact hno_vert_j w hx_in_j
  rcases hxbdi with (h | h) | h
  · exact hedge_elim _ _ (t1_tri_adj i).1 h
  · exact hedge_elim _ _ (t1_tri_adj i).2.1 h
  · exact hedge_elim _ _ (t1_tri_adj i).2.2 h

lemma t1_adj_tris_opp_side {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {i j : Fin 16} (hij : i ≠ j) (hi : isNormalTri pos i) (hj : isNormalTri pos j)
    {u w vi vj : Fin 10}
    (hi_u : inTri i u = true) (hi_w : inTri i w = true) (hi_v : inTri i vi = true)
    (hj_u : inTri j u = true) (hj_w : inTri j w = true) (hj_v : inTri j vj = true)
    (huw : u ≠ w) (hvi_u : vi ≠ u) (hvi_w : vi ≠ w) (hvj_u : vj ≠ u) (hvj_w : vj ≠ w) :
    det (pos u) (pos w) (pos vi) * det (pos u) (pos w) (pos vj) < 0 := by
  have hdisj : Disjoint (triInt (pos u) (pos w) (pos vi)) (triInt (pos u) (pos w) (pos vj)) := by
    rw [← triInt_eq_of_inTri pos huw hvi_w.symm hvi_u hi_u hi_w hi_v,
        ← triInt_eq_of_inTri pos huw hvj_w.symm hvj_u hj_u hj_w hj_v]
    exact t1_normal_triInt_disjoint hdraw hij hi hj
  have hdi : det (pos u) (pos w) (pos vi) ≠ 0 :=
    tri_det_ne_zero hdraw (t1_adj_of_inTri i u w hi_u hi_w huw) (t1_adj_of_inTri i w vi hi_w hi_v hvi_w.symm) (t1_adj_of_inTri i vi u hi_v hi_u hvi_u)
  have hdj : det (pos u) (pos w) (pos vj) ≠ 0 :=
    tri_det_ne_zero hdraw (t1_adj_of_inTri j u w hj_u hj_w huw) (t1_adj_of_inTri j w vj hj_w hj_v hvj_w.symm) (t1_adj_of_inTri j vj u hj_v hj_u hvj_u)
  by_contra hge
  push_neg at hge
  have hpos_prod : 0 < det (pos u) (pos w) (pos vi) * det (pos u) (pos w) (pos vj) :=
    lt_of_le_of_ne hge (mul_ne_zero hdi hdj).symm
  -- Either both > 0 or both < 0; construct a common point p_δ near midpoint m of (u, w)!
  let pu := pos u; let pw := pos w; let pi := pos vi; let pj := pos vj
  let m : Pt := ((1 / 2 : ℝ) • pu + (1 / 2 : ℝ) • pw)
  let M : ℝ := |det pw pj pi| + |det pj pu pi| + 1
  have hM : 0 < M := by positivity
  let d : ℝ := min (1 / 2 : ℝ) (|det pu pw pj| / (8 * M))
  have hd_pos : 0 < d := lt_min (by norm_num) (div_pos (abs_pos.mpr hdj) (by positivity))
  have hd_lt1 : d < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let p : Pt := (1 - d) • m + d • pi
  have hp_in_i : p ∈ triInt pu pw pi := by
    have h1 : det pu pw p = d * det pu pw pi := by
      rw [det_affine pu pw m pi (1 - d) d (by ring),
          det_affine pu pw pu pw (1 / 2) (1 / 2) (by norm_num), det_self_outer, det_self_right]; ring
    have h2 : det pw pi p = (1 - d) / 2 * det pu pw pi := by
      rw [det_affine pw pi m pi (1 - d) d (by ring), det_self_right,
          det_affine pw pi pu pw (1 / 2) (1 / 2) (by norm_num), det_self_outer, det_cyc]; ring
    have h3 : det pi pu p = (1 - d) / 2 * det pu pw pi := by
      rw [det_affine pi pu m pi (1 - d) d (by ring), det_self_outer,
          det_affine pi pu pu pw (1 / 2) (1 / 2) (by norm_num), det_self_right, det_cyc, det_cyc]; ring
    rcases lt_or_gt_of_ne hdi with hi_neg | hi_pos
    · right; rw [h1, h2, h3]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · left; rw [h1, h2, h3]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hp_in_j : p ∈ triInt pu pw pj := by
    have h1 : det pu pw p = d * det pu pw pi := by
      rw [det_affine pu pw m pi (1 - d) d (by ring),
          det_affine pu pw pu pw (1 / 2) (1 / 2) (by norm_num), det_self_outer, det_self_right]; ring
    have h2 : det pw pj p = (1 - d) / 2 * det pu pw pj + d * det pw pj pi := by
      rw [det_affine pw pj m pi (1 - d) d (by ring),
          det_affine pw pj pu pw (1 / 2) (1 / 2) (by norm_num), det_self_outer, det_cyc]; ring
    have h3 : det pj pu p = (1 - d) / 2 * det pu pw pj + d * det pj pu pi := by
      rw [det_affine pj pu m pi (1 - d) d (by ring),
          det_affine pj pu pu pw (1 / 2) (1 / 2) (by norm_num), det_self_right, det_cyc, det_cyc]; ring
    have hd_le : d ≤ |det pu pw pj| / (8 * M) := min_le_right _ _
    have hbound1 : d * |det pw pj pi| ≤ |det pu pw pj| / 8 := by
      have h1' : |det pw pj pi| ≤ M := by dsimp [M]; linarith [abs_nonneg (det pj pu pi)]
      calc d * |det pw pj pi| ≤ (|det pu pw pj| / (8 * M)) * M := by nlinarith [abs_nonneg (det pw pj pi)]
        _ = |det pu pw pj| / 8 := by field_simp [hM.ne']
    have hbound2 : d * |det pj pu pi| ≤ |det pu pw pj| / 8 := by
      have h2' : |det pj pu pi| ≤ M := by dsimp [M]; linarith [abs_nonneg (det pw pj pi)]
      calc d * |det pj pu pi| ≤ (|det pu pw pj| / (8 * M)) * M := by nlinarith [abs_nonneg (det pj pu pi)]
        _ = |det pu pw pj| / 8 := by field_simp [hM.ne']
    have hhalf : (1 / 4 : ℝ) ≤ (1 - d) / 2 := by linarith [min_le_left (1 / 2 : ℝ) (|det pu pw pj| / (8 * M))]
    rcases lt_or_gt_of_ne hdj with hj_neg | hj_pos
    · have hj_neg' : det pu pw pj < 0 := hj_neg
      have hi_neg : det pu pw pi < 0 := by nlinarith
      have habs : |det pu pw pj| = -det pu pw pj := abs_of_neg hj_neg'
      rw [habs] at hbound1 hbound2
      have hdm1 : d * det pw pj pi ≤ d * |det pw pj pi| := mul_le_mul_of_nonneg_left (le_abs_self _) hd_pos.le
      have hdm2 : d * det pj pu pi ≤ d * |det pj pu pi| := mul_le_mul_of_nonneg_left (le_abs_self _) hd_pos.le
      have hm_pj : (1 - d) / 2 * det pu pw pj ≤ (1 / 4 : ℝ) * det pu pw pj := by nlinarith
      right
      refine ⟨by rw [h1]; nlinarith, by rw [h2]; linarith, by rw [h3]; linarith⟩
    · have hj_pos' : 0 < det pu pw pj := hj_pos
      have hi_pos : 0 < det pu pw pi := by nlinarith
      have habs : |det pu pw pj| = det pu pw pj := abs_of_pos hj_pos'
      rw [habs] at hbound1 hbound2
      have hdm1 : d * (-|det pw pj pi|) ≤ d * det pw pj pi := mul_le_mul_of_nonneg_left (neg_abs_le _) hd_pos.le
      have hdm2 : d * (-|det pj pu pi|) ≤ d * det pj pu pi := mul_le_mul_of_nonneg_left (neg_abs_le _) hd_pos.le
      have hm_pj : (1 / 4 : ℝ) * det pu pw pj ≤ (1 - d) / 2 * det pu pw pj := by nlinarith
      left
      refine ⟨by rw [h1]; nlinarith, by rw [h2]; linarith, by rw [h3]; linarith⟩
  exact Set.disjoint_left.mp hdisj hp_in_i hp_in_j

/-! ### Section 5: Horizontal Line Walk, Shear Coverage & Subgraph Localization -/

def otherTri (i : Fin 16) (u w : Fin 10) : Fin 16 :=
  match (List.finRange 16).find? (fun j => j != i && inTri j u && inTri j w) with
  | some j => j
  | none => i

def thirdVert (i : Fin 16) (u w : Fin 10) : Fin 10 :=
  let t := triVerts i
  if t.1 != u && t.1 != w then t.1
  else if t.2.1 != u && t.2.1 != w then t.2.1
  else t.2.2

lemma otherTri_spec : ∀ (i : Fin 16) (u w : Fin 10),
    u ≠ w → inTri i u = true → inTri i w = true →
    let j := otherTri i u w
    j ≠ i ∧ inTri j u = true ∧ inTri j w = true ∧ dualAdjB i j = true := by
  decide

lemma otherTri_involution : ∀ (i : Fin 16) (u w : Fin 10),
    u ≠ w → inTri i u = true → inTri i w = true →
    otherTri (otherTri i u w) u w = i := by
  decide

lemma otherTri_comm : ∀ (i : Fin 16) (u w : Fin 10),
    otherTri i u w = otherTri i w u := by
  decide

lemma thirdVert_spec : ∀ (i : Fin 16) (u w : Fin 10),
    u ≠ w → inTri i u = true → inTri i w = true →
    inTri i (thirdVert i u w) = true ∧ thirdVert i u w ≠ u ∧ thirdVert i u w ≠ w := by
  decide

lemma otherTri_three_distinct : ∀ (i : Fin 16),
    let t := triVerts i
    otherTri i t.1 t.2.1 ≠ otherTri i t.2.1 t.2.2 ∧
    otherTri i t.2.1 t.2.2 ≠ otherTri i t.2.2 t.1 ∧
    otherTri i t.2.2 t.1 ≠ otherTri i t.1 t.2.1 := by
  decide

lemma otherTri_topNbr : ∀ (m : Fin 9),
    let i := markedIdx m
    let t := triVerts i
    otherTri i t.2.1 t.2.2 = topNbr i := by
  decide

lemma otherTri_15_edges :
    otherTri 15 1 2 = 0 ∧ otherTri 15 2 0 = 1 ∧ otherTri 15 0 1 = 2 := by
  decide

lemma otherTri_eq_of_shared {i j : Fin 16} {u w : Fin 10} (huw : u ≠ w) (hij : i ≠ j)
    (hiu : inTri i u = true) (hiw : inTri i w = true)
    (hju : inTri j u = true) (hjw : inTri j w = true) :
    j = otherTri i u w := by
  have hspec := otherTri_spec i u w huw hiu hiw
  have hadj : t1AdjB u w = true := t1_adj_of_inTri i u w hiu hiw huw
  let L := (List.finRange 16).filter (fun k => inTri k u && inTri k w)
  have hlen : L.length = 2 := edge_shared_by_two u w hadj
  have hnd : L.Nodup := (List.nodup_finRange 16).filter _
  have hmem_i : i ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hiu, hiw]⟩
  have hmem_j : j ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hju, hjw]⟩
  have hmem_o : otherTri i u w ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hspec.2.1, hspec.2.2.1]⟩
  cases hL : L with
  | nil => simp [hL] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hL] at hlen
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => simp [hL] at hlen
      | nil =>
        rw [hL] at hmem_i hmem_j hmem_o
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_i hmem_j hmem_o
        rcases hmem_i with rfl | rfl <;> rcases hmem_j with rfl | rfl <;> rcases hmem_o with h | h
        all_goals try exact absurd rfl hij
        all_goals try exact absurd h.symm hspec.1
        all_goals try exact absurd h hspec.1
        all_goals first | exact h.symm | exact h

open scoped Classical

def edgeCrosses (ε : ℝ) (p q : Pt) : Prop :=
  (p.2 - ε) * (q.2 - ε) < 0

noncomputable def crossX (ε : ℝ) (p q : Pt) : ℝ :=
  p.1 + (ε - p.2) / (q.2 - p.2) * (q.1 - p.1)

lemma edgeCrosses_symm (ε : ℝ) (p q : Pt) : edgeCrosses ε p q ↔ edgeCrosses ε q p := by
  simp only [edgeCrosses, mul_comm]

lemma edgeCrosses_ne_y {ε : ℝ} {p q : Pt} (h : edgeCrosses ε p q) : p.2 ≠ q.2 := by
  intro heq; rw [edgeCrosses, heq] at h; nlinarith [sq_nonneg (q.2 - ε)]

lemma crossX_symm {ε : ℝ} {p q : Pt} (hne : p.2 ≠ q.2) : crossX ε q p = crossX ε p q := by
  have h1 : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hne
  dsimp only [crossX]
  field_simp [h1, h2]
  ring

lemma crossX_mem_openSegment {ε : ℝ} {p q : Pt} (h : edgeCrosses ε p q) :
    (crossX ε p q, ε) ∈ openSegment ℝ p q := by
  have hne : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr (edgeCrosses_ne_y h).symm
  let t : ℝ := (ε - p.2) / (q.2 - p.2)
  have ht0 : 0 < t := by
    dsimp only [t, edgeCrosses] at h ⊢
    rcases lt_or_gt_of_ne (show p.2 - ε ≠ 0 by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h) with hp | hp
    · have hq : 0 < q.2 - ε := by nlinarith
      exact div_pos (by linarith) (by linarith)
    · have hq : q.2 - ε < 0 := by nlinarith
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t, edgeCrosses] at h ⊢
    rcases lt_or_gt_of_ne (show p.2 - ε ≠ 0 by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h) with hp | hp
    · have hq : 0 < q.2 - ε := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
    · have hq : q.2 - ε < 0 := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  ext
  · simp only [Prod.smul_def, Prod.fst_add, smul_eq_mul, crossX, t]; ring
  · simp only [Prod.smul_def, Prod.snd_add, smul_eq_mul, t]
    field_simp [hne]; ring

lemma det_crossX {ε : ℝ} {p q : Pt} (hne : p.2 ≠ q.2) (x : ℝ) :
    det p q (x, ε) = (q.2 - p.2) * (crossX ε p q - x) := by
  have hne' : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [det, crossX]
  field_simp [hne']
  ring

lemma tri_horiz_section {ε : ℝ} {a b c : Pt} (hd : det a b c ≠ 0)
    (hab : edgeCrosses ε a b) (hac : edgeCrosses ε a c) :
    let x1 := crossX ε a b
    let x2 := crossX ε a c
    x1 ≠ x2 ∧
    (∀ x : ℝ, (x, ε) ∈ triInt a b c ↔ min x1 x2 < x ∧ x < max x1 x2) ∧
    (∀ x : ℝ, (x, ε) ∈ triClosed a b c ↔ min x1 x2 ≤ x ∧ x ≤ max x1 x2) := by
  wlog hpos : 0 < det a b c generalizing b c
  · have hneg : 0 < det a c b := by rw [det_swap_bc]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hd]
    have h := this hneg.ne' hac hab hneg
    refine ⟨h.1.symm, fun x => ?_, fun x => ?_⟩
    · rw [← triInt_swap_bc, h.2.1 x, min_comm, max_comm]
    · rw [← triClosed_swap_bc, h.2.2 x, min_comm, max_comm]
  dsimp only
  let x1 := crossX ε a b
  let x2 := crossX ε a c
  have h1seg := crossX_mem_openSegment hab
  have h2seg := crossX_mem_openSegment hac
  have h1_ab : det a b (x1, ε) = 0 := det_openSegment_eq_zero h1seg
  have h2_ca : det c a (x2, ε) = 0 := det_openSegment_eq_zero (openSegment_symm ℝ a c ▸ h2seg)
  have h1_bc : 0 < det b c (x1, ε) := by
    rcases h1seg with ⟨r, s, hr, hs, hrs, hq⟩
    rw [← hq, det_affine b c a b r s hrs, det_cyc, det_self_outer]; nlinarith
  have h1_ca : 0 < det c a (x1, ε) := by
    rcases h1seg with ⟨r, s, hr, hs, hrs, hq⟩
    rw [← hq, det_affine c a a b r s hrs, det_self_right, det_cyc, det_cyc]; nlinarith
  have h2_ab : 0 < det a b (x2, ε) := by
    rcases h2seg with ⟨r, s, hr, hs, hrs, hq⟩
    rw [← hq, det_affine a b a c r s hrs, det_self_outer]; nlinarith
  have h2_bc : 0 < det b c (x2, ε) := by
    rcases h2seg with ⟨r, s, hr, hs, hrs, hq⟩
    rw [← hq, det_affine b c a c r s hrs, det_cyc, det_self_right]; nlinarith
  have hne : x1 ≠ x2 := by
    intro heq; rw [heq] at h1_ab; linarith
  have hcomb : ∀ x : ℝ, let u := (x - x1) / (x2 - x1);
      (x, ε) = (1 - u) • (x1, ε) + u • (x2, ε) := by
    intro x u
    have hne' : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
    ext
    · simp only [Prod.smul_def, Prod.fst_add, smul_eq_mul, u]; field_simp [hne']; ring
    · simp only [Prod.smul_def, Prod.snd_add, smul_eq_mul]; ring
  have hu_iff_int : ∀ x : ℝ,
      (0 < (x - x1) / (x2 - x1) ∧ (x - x1) / (x2 - x1) < 1) ↔ min x1 x2 < x ∧ x < max x1 x2 := by
    intro x
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, div_pos_iff_of_pos_right (by linarith), div_lt_one (by linarith)]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      have hneg : x2 - x1 < 0 := by linarith
      rw [div_pos_iff, div_lt_one_of_neg hneg]
      constructor
      · rintro ⟨(⟨_, h2⟩ | ⟨h1, _⟩), h3⟩
        · linarith
        · exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr ⟨by linarith, hneg⟩, by linarith⟩
  have hu_iff_cl : ∀ x : ℝ,
      (0 ≤ (x - x1) / (x2 - x1) ∧ (x - x1) / (x2 - x1) ≤ 1) ↔ min x1 x2 ≤ x ∧ x ≤ max x1 x2 := by
    intro x
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, div_nonneg_iff, div_le_one (by linarith)]
      constructor
      · rintro ⟨(⟨h1, _⟩ | ⟨_, h2⟩), h3⟩
        · exact ⟨by linarith, by linarith⟩
        · linarith
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      have hneg : x2 - x1 < 0 := by linarith
      rw [div_nonneg_iff, div_le_one_of_neg hneg]
      constructor
      · rintro ⟨(⟨_, h2⟩ | ⟨h1, _⟩), h3⟩
        · linarith
        · exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr ⟨by linarith, by linarith⟩, by linarith⟩
  refine ⟨hne, fun x => ?_, fun x => ?_⟩
  · rw [triInt_iff_pos hpos, ← hu_iff_int x]
    let u := (x - x1) / (x2 - x1)
    have hpt := hcomb x
    have hd1 : det a b (x, ε) = u * det a b (x2, ε) := by
      rw [hpt, det_affine a b (x1, ε) (x2, ε) (1 - u) u (by ring), h1_ab]; ring
    have hd2 : det b c (x, ε) = (1 - u) * det b c (x1, ε) + u * det b c (x2, ε) := by
      rw [hpt, det_affine b c (x1, ε) (x2, ε) (1 - u) u (by ring)]
    have hd3 : det c a (x, ε) = (1 - u) * det c a (x1, ε) := by
      rw [hpt, det_affine c a (x1, ε) (x2, ε) (1 - u) u (by ring), h2_ca]; ring
    rw [hd1, hd2, hd3]
    constructor
    · rintro ⟨ha, _, hc⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rw [triClosed_iff_pos hpos, ← hu_iff_cl x]
    let u := (x - x1) / (x2 - x1)
    have hpt := hcomb x
    have hd1 : det a b (x, ε) = u * det a b (x2, ε) := by
      rw [hpt, det_affine a b (x1, ε) (x2, ε) (1 - u) u (by ring), h1_ab]; ring
    have hd2 : det b c (x, ε) = (1 - u) * det b c (x1, ε) + u * det b c (x2, ε) := by
      rw [hpt, det_affine b c (x1, ε) (x2, ε) (1 - u) u (by ring)]
    have hd3 : det c a (x, ε) = (1 - u) * det c a (x1, ε) := by
      rw [hpt, det_affine c a (x1, ε) (x2, ε) (1 - u) u (by ring), h2_ca]; ring
    rw [hd1, hd2, hd3]
    constructor
    · rintro ⟨ha, _, hc⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Structure holding the exact horizontal cross-section data of a triangle `i` crossed by `{y = ε}`. -/
structure TriSlice (pos : Fin 10 → Pt) (ε : ℝ) (i : Fin 16) where
  uL : Fin 10
  wL : Fin 10
  uR : Fin 10
  wR : Fin 10
  xL : ℝ
  xR : ℝ
  huL_ne : uL ≠ wL
  huL_in : inTri i uL = true
  hwL_in : inTri i wL = true
  hcrossL : edgeCrosses ε (pos uL) (pos wL)
  hxL : crossX ε (pos uL) (pos wL) = xL
  huR_ne : uR ≠ wR
  huR_in : inTri i uR = true
  hwR_in : inTri i wR = true
  hcrossR : edgeCrosses ε (pos uR) (pos wR)
  hxR : crossX ε (pos uR) (pos wR) = xR
  hlt : xL < xR
  hint : ∀ x : ℝ, (x, ε) ∈ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 ↔ xL < x ∧ x < xR
  hcl : ∀ x : ℝ, (x, ε) ∈ triClosed (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 ↔ xL ≤ x ∧ x ≤ xR
  honly : ∀ u w : Fin 10, u ≠ w → inTri i u = true → inTri i w = true →
    edgeCrosses ε (pos u) (pos w) →
    otherTri i u w = otherTri i uL wL ∨ otherTri i u w = otherTri i uR wR

lemma tri_exists_slice {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {ε : ℝ} (havoid : ∀ v : Fin 10, (pos v).2 ≠ ε) (i : Fin 16)
    (hcross : ∃ x : ℝ, (x, ε) ∈ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2) :
    Nonempty (TriSlice pos ε i) := by
  have hd_v := triVerts_distinct i
  have hadj := t1_tri_adj i
  have hd := tri_det_ne_zero hdraw hadj.1 hadj.2.1 hadj.2.2
  let t := triVerts i
  let a := t.1; let b := t.2.1; let c := t.2.2
  -- Helper: given apex v0 and opposite pair v1, v2 with edgeCrosses v0 v1 and edgeCrosses v0 v2
  have mkSlice : ∀ (v0 v1 v2 : Fin 10),
      v0 ≠ v1 → v1 ≠ v2 → v2 ≠ v0 →
      inTri i v0 = true → inTri i v1 = true → inTri i v2 = true →
      edgeCrosses ε (pos v0) (pos v1) → edgeCrosses ε (pos v0) (pos v2) →
      Nonempty (TriSlice pos ε i) := by
    intro v0 v1 v2 h01 h12 h20 hi0 hi1 hi2 hc01 hc02
    have hnot12 : ¬ edgeCrosses ε (pos v1) (pos v2) := by
      intro hc12
      dsimp only [edgeCrosses] at hc01 hc02 hc12
      have h0ne := havoid v0
      have : ((pos v0).2 - ε) ^ 2 * (((pos v1).2 - ε) * ((pos v2).2 - ε)) =
        (((pos v0).2 - ε) * ((pos v1).2 - ε)) * (((pos v0).2 - ε) * ((pos v2).2 - ε)) := by ring
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0ne)]
    have hdet' : det (pos v0) (pos v1) (pos v2) ≠ 0 :=
      tri_det_ne_zero hdraw (t1_adj_of_inTri i v0 v1 hi0 hi1 h01)
        (t1_adj_of_inTri i v1 v2 hi1 hi2 h12) (t1_adj_of_inTri i v2 v0 hi2 hi0 h20)
    have hsec := tri_horiz_section hdet' hc01 hc02
    have htriI := triInt_eq_of_inTri pos h01 h12 h20 hi0 hi1 hi2
    have htriC := triClosed_eq_of_inTri pos h01 h12 h20 hi0 hi1 hi2
    have honly' : ∀ u w : Fin 10, u ≠ w → inTri i u = true → inTri i w = true →
        edgeCrosses ε (pos u) (pos w) →
        otherTri i u w = otherTri i v0 v1 ∨ otherTri i u w = otherTri i v0 v2 := by
      intro u w huw hiu hiw hc
      have hset := inTri_eq_triple h01 h12 h20 hi0 hi1 hi2
      rcases (hset u).mp hiu with rfl | rfl | rfl <;> rcases (hset w).mp hiw with rfl | rfl | rfl
      all_goals try exact absurd rfl huw
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl (otherTri_comm i u w)
      · exact absurd hc hnot12
      · exact Or.inr (otherTri_comm i u w)
      · exact absurd ((edgeCrosses_symm ε _ _).mp hc) hnot12
    rcases lt_or_gt_of_ne hsec.1 with hlt | hgt
    · refine ⟨⟨v0, v1, v0, v2, crossX ε (pos v0) (pos v1), crossX ε (pos v0) (pos v2),
        h01, hi0, hi1, hc01, rfl, h20.symm, hi0, hi2, hc02, rfl, hlt,
        fun x => ?_, fun x => ?_, honly'⟩⟩
      · rw [htriI, hsec.2.1 x, min_eq_left hlt.le, max_eq_right hlt.le]
      · rw [htriC, hsec.2.2 x, min_eq_left hlt.le, max_eq_right hlt.le]
    · refine ⟨⟨v0, v2, v0, v1, crossX ε (pos v0) (pos v2), crossX ε (pos v0) (pos v1),
        h20.symm, hi0, hi2, hc02, rfl, h01, hi0, hi1, hc01, rfl, hgt,
        fun x => ?_, fun x => ?_, fun u w huw hiu hiw hc => (honly' u w huw hiu hiw hc).symm⟩⟩
      · rw [htriI, hsec.2.1 x, min_eq_right hgt.le, max_eq_left hgt.le]
      · rw [htriC, hsec.2.2 x, min_eq_right hgt.le, max_eq_left hgt.le]
  -- By bary_coords on `hcross`, a, b, c cannot all be > ε or all < ε
  rcases hcross with ⟨x0, hx0⟩
  have hstraddle : ¬ ((pos a).2 < ε ∧ (pos b).2 < ε ∧ (pos c).2 < ε) ∧
      ¬ (ε < (pos a).2 ∧ ε < (pos b).2 ∧ ε < (pos c).2) := by
    dsimp only [triPos] at hx0
    have ⟨hsum, _, hy⟩ := bary_coords (a := pos a) (b := pos b) (c := pos c) (p := (x0, ε)) hd
    simp only at hy
    have hpos_l : 0 < det (pos b) (pos c) (x0, ε) / det (pos a) (pos b) (pos c) ∧
        0 < det (pos c) (pos a) (x0, ε) / det (pos a) (pos b) (pos c) ∧
        0 < det (pos a) (pos b) (x0, ε) / det (pos a) (pos b) (pos c) := by
      rcases hx0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hdp : 0 < det (pos a) (pos b) (pos c) := by linarith [det_sum (pos a) (pos b) (pos c) (x0, ε)]
        exact ⟨div_pos h2 hdp, div_pos h3 hdp, div_pos h1 hdp⟩
      · have hdn : det (pos a) (pos b) (pos c) < 0 := by linarith [det_sum (pos a) (pos b) (pos c) (x0, ε)]
        exact ⟨div_pos_of_neg_of_neg h2 hdn, div_pos_of_neg_of_neg h3 hdn, div_pos_of_neg_of_neg h1 hdn⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      have m1 := mul_lt_mul_of_pos_left h1 hpos_l.1
      have m2 := mul_lt_mul_of_pos_left h2 hpos_l.2.1
      have m3 := mul_lt_mul_of_pos_left h3 hpos_l.2.2
      have hε : det (pos b) (pos c) (x0, ε) / det (pos a) (pos b) (pos c) * ε +
                det (pos c) (pos a) (x0, ε) / det (pos a) (pos b) (pos c) * ε +
                det (pos a) (pos b) (x0, ε) / det (pos a) (pos b) (pos c) * ε = ε := by
        linear_combination ε * hsum
      linarith
    · rintro ⟨h1, h2, h3⟩
      have m1 := mul_lt_mul_of_pos_left h1 hpos_l.1
      have m2 := mul_lt_mul_of_pos_left h2 hpos_l.2.1
      have m3 := mul_lt_mul_of_pos_left h3 hpos_l.2.2
      have hε : det (pos b) (pos c) (x0, ε) / det (pos a) (pos b) (pos c) * ε +
                det (pos c) (pos a) (x0, ε) / det (pos a) (pos b) (pos c) * ε +
                det (pos a) (pos b) (x0, ε) / det (pos a) (pos b) (pos c) * ε = ε := by
        linear_combination ε * hsum
      linarith
  have ha_ne := havoid a; have hb_ne := havoid b; have hc_ne := havoid c
  rcases lt_or_gt_of_ne ha_ne with ha | ha <;>
  rcases lt_or_gt_of_ne hb_ne with hb | hb <;>
  rcases lt_or_gt_of_ne hc_ne with hc | hc
  · exact absurd ⟨ha, hb, hc⟩ hstraddle.1
  · exact mkSlice c a b hd_v.2.2 hd_v.1 hd_v.2.1 (by simp [inTri, c, t]) (by simp [inTri, a, t]) (by simp [inTri, b, t])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mkSlice b c a hd_v.2.1 hd_v.2.2 hd_v.1 (by simp [inTri, b, t]) (by simp [inTri, c, t]) (by simp [inTri, a, t])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mkSlice a b c hd_v.1 hd_v.2.1 hd_v.2.2 (by simp [inTri, a, t]) (by simp [inTri, b, t]) (by simp [inTri, c, t])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mkSlice a b c hd_v.1 hd_v.2.1 hd_v.2.2 (by simp [inTri, a, t]) (by simp [inTri, b, t]) (by simp [inTri, c, t])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mkSlice b c a hd_v.2.1 hd_v.2.2 hd_v.1 (by simp [inTri, b, t]) (by simp [inTri, c, t]) (by simp [inTri, a, t])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mkSlice c a b hd_v.2.2 hd_v.1 hd_v.2.1 (by simp [inTri, c, t]) (by simp [inTri, a, t]) (by simp [inTri, b, t])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact absurd ⟨ha, hb, hc⟩ hstraddle.2

lemma tri_exists_slice_of_edge {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {ε : ℝ} (havoid : ∀ v : Fin 10, (pos v).2 ≠ ε) (i : Fin 16)
    {u w : Fin 10} (huw : u ≠ w) (hiu : inTri i u = true) (hiw : inTri i w = true)
    (hc : edgeCrosses ε (pos u) (pos w)) :
    Nonempty (TriSlice pos ε i) := by
  let v := thirdVert i u w
  have hv := thirdVert_spec i u w huw hiu hiw
  have hdet' : det (pos u) (pos w) (pos v) ≠ 0 :=
    tri_det_ne_zero hdraw (t1_adj_of_inTri i u w hiu hiw huw)
      (t1_adj_of_inTri i w v hiw hv.1 hv.2.2.symm) (t1_adj_of_inTri i v u hv.1 hiu hv.2.1)
  have htriI := triInt_eq_of_inTri pos huw hv.2.2.symm hv.2.1 hiu hiw hv.1
  have hvu : edgeCrosses ε (pos u) (pos v) ∨ edgeCrosses ε (pos w) (pos v) := by
    have hvne := havoid v
    dsimp only [edgeCrosses] at hc ⊢
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · rcases lt_or_gt_of_ne (havoid u) with hu | hu
      · right; have hw : ε < (pos w).2 := by nlinarith
        nlinarith
      · left; nlinarith
    · rcases lt_or_gt_of_ne (havoid u) with hu | hu
      · left; nlinarith
      · right; have hw : (pos w).2 < ε := by nlinarith
        nlinarith
  apply tri_exists_slice hdraw havoid i
  rcases hvu with hc_uv | hc_wv
  · have hsec := tri_horiz_section hdet' hc hc_uv
    let xm := (min (crossX ε (pos u) (pos w)) (crossX ε (pos u) (pos v)) +
               max (crossX ε (pos u) (pos w)) (crossX ε (pos u) (pos v))) / 2
    have hlt : min (crossX ε (pos u) (pos w)) (crossX ε (pos u) (pos v)) <
               max (crossX ε (pos u) (pos w)) (crossX ε (pos u) (pos v)) := by
      rcases lt_or_gt_of_ne hsec.1 with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    exact ⟨xm, htriI.symm ▸ (hsec.2.1 xm).mpr ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩⟩
  · have hdet2 : det (pos w) (pos u) (pos v) ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr hdet'
    have hsec := tri_horiz_section hdet2 ((edgeCrosses_symm ε _ _).mp hc) hc_wv
    let xm := (min (crossX ε (pos w) (pos u)) (crossX ε (pos w) (pos v)) +
               max (crossX ε (pos w) (pos u)) (crossX ε (pos w) (pos v))) / 2
    have hlt : min (crossX ε (pos w) (pos u)) (crossX ε (pos w) (pos v)) <
               max (crossX ε (pos w) (pos u)) (crossX ε (pos w) (pos v)) := by
      rcases lt_or_gt_of_ne hsec.1 with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have htriI2 : triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 =
        triInt (pos w) (pos u) (pos v) := by
      rw [htriI, ← triInt_cyc, ← triInt_swap_bc, triInt_cyc, triInt_cyc]
    exact ⟨xm, htriI2.symm ▸ (hsec.2.1 xm).mpr ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩⟩

lemma slice_edge_endpoint {pos : Fin 10 → Pt} {ε : ℝ} {i : Fin 16} (S : TriSlice pos ε i)
    {u w : Fin 10} (huw : u ≠ w) (hiu : inTri i u = true) (hiw : inTri i w = true)
    (hc : edgeCrosses ε (pos u) (pos w)) :
    crossX ε (pos u) (pos w) = S.xL ∨ crossX ε (pos u) (pos w) = S.xR := by
  have hmem := crossX_mem_openSegment hc
  have hnot_int : (crossX ε (pos u) (pos w), ε) ∉ triInt (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 := by
    intro hint
    have hv := thirdVert_spec i u w huw hiu hiw
    rw [triInt_eq_of_inTri pos huw hv.2.2.symm hv.2.1 hiu hiw hv.1] at hint
    have h0 := det_openSegment_eq_zero hmem
    rcases hint with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith
  have hcl : (crossX ε (pos u) (pos w), ε) ∈ triClosed (triPos pos i).1 (triPos pos i).2.1 (triPos pos i).2.2 := by
    have hv := thirdVert_spec i u w huw hiu hiw
    rw [triClosed_eq_of_inTri pos huw hv.2.2.symm hv.2.1 hiu hiw hv.1]
    rcases hmem with ⟨r, s, hr, hs, hrs, hq⟩
    have h1 : det (pos u) (pos w) (crossX ε (pos u) (pos w), ε) = 0 := by
      rw [← hq, det_affine _ _ _ _ r s hrs, det_self_outer, det_self_right]; ring
    have h2 : det (pos w) (pos (thirdVert i u w)) (crossX ε (pos u) (pos w), ε) = r * det (pos u) (pos w) (pos (thirdVert i u w)) := by
      rw [← hq, det_affine _ _ _ _ r s hrs, det_cyc, det_self_outer]; ring
    have h3 : det (pos (thirdVert i u w)) (pos u) (crossX ε (pos u) (pos w), ε) = s * det (pos u) (pos w) (pos (thirdVert i u w)) := by
      rw [← hq, det_affine _ _ _ _ r s hrs, det_self_right, det_cyc, det_cyc]; ring
    rcases le_total 0 (det (pos u) (pos w) (pos (thirdVert i u w))) with hp | hn
    · left; rw [h1, h2, h3]; exact ⟨le_rfl, mul_nonneg hr.le hp, mul_nonneg hs.le hp⟩
    · right; rw [h1, h2, h3]; exact ⟨le_rfl, mul_nonpos_of_nonneg_of_nonpos hr.le hn, mul_nonpos_of_nonneg_of_nonpos hs.le hn⟩
  have hle := (S.hcl _).mp hcl
  have hni : ¬ (S.xL < crossX ε (pos u) (pos w) ∧ crossX ε (pos u) (pos w) < S.xR) := fun h => hnot_int ((S.hint _).mpr h)
  rcases eq_or_lt_of_le hle.1 with h | h
  · exact Or.inl h.symm
  · rcases eq_or_lt_of_le hle.2 with h' | h'
    · exact Or.inr h'
    · exact absurd ⟨h, h'⟩ hni

lemma slice_side_sign {pos : Fin 10 → Pt} {ε : ℝ} {i : Fin 16} (S : TriSlice pos ε i)
    {u w : Fin 10} (huw : u ≠ w) (hiu : inTri i u = true) (hiw : inTri i w = true)
    (hc : edgeCrosses ε (pos u) (pos w)) {x : ℝ} (hx : S.xL < x ∧ x < S.xR) :
    0 < ((pos w).2 - (pos u).2) * (crossX ε (pos u) (pos w) - x) * det (pos u) (pos w) (pos (thirdVert i u w)) := by
  have hv := thirdVert_spec i u w huw hiu hiw
  have hint := (S.hint x).mpr hx
  rw [triInt_eq_of_inTri pos huw hv.2.2.symm hv.2.1 hiu hiw hv.1] at hint
  have hdc := det_crossX (ε := ε) (edgeCrosses_ne_y hc) x
  rw [← hdc]
  rcases hint with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hsum := det_sum (pos u) (pos w) (pos (thirdVert i u w)) (x, ε)
    nlinarith
  · have hsum := det_sum (pos u) (pos w) (pos (thirdVert i u w)) (x, ε)
    nlinarith

/-- Horizontal walk across `T₁` along `{y = ε}` inside outer triangle `iStar`:
produces a simple `Nodup` dual path `p` covering `(xL_star, xR_star)` and matching crossed edges. -/
lemma t1_horiz_walk {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {iStar : Fin 16} (hStar : isOuterTri pos iStar)
    {ε : ℝ} (havoid : ∀ v : Fin 10, (pos v).2 ≠ ε)
    (Sstar : TriSlice pos ε iStar) :
    ∃ p : List (Fin 16),
      p.Nodup ∧
      (∀ t ∈ p, t ≠ iStar) ∧
      p.IsChain (fun a b => dualAdjB a b = true) ∧
      p.head? = some (otherTri iStar Sstar.uL Sstar.wL) ∧
      p.getLast? = some (otherTri iStar Sstar.uR Sstar.wR) ∧
      (∀ x : ℝ, Sstar.xL < x → x < Sstar.xR →
        ∃ t ∈ p, (x, ε) ∈ triClosed (triPos pos t).1 (triPos pos t).2.1 (triPos pos t).2.2) ∧
      (∀ j : Fin 16, j ≠ iStar →
        (∃ x : ℝ, (x, ε) ∈ triInt (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2) → j ∈ p) ∧
      (iStar = 15 → ∀ (f : Fin 16 → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j : Fin 16, 0 ≤ f j) →
        (∀ j : Fin 16, isMarked j = false → f j = 0) →
        (∀ m : Fin 9, f (markedIdx m) ≤
          if edgeCrosses ε (pos (triVerts (markedIdx m)).2.1) (pos (triVerts (markedIdx m)).2.2)
          then 10 * B else 9 * B) →
        (p.map f).sum ≤ (pathWeightAux 15 p : ℝ) * B) := by
  classical
  have hnorm : ∀ j : Fin 16, j ≠ iStar → isNormalTri pos j := by
    intro j hj
    rcases t1_same_side_of_tri hdraw j with hout | hn
    · exact absurd (t1_outer_tri_unique hdraw hout hStar) hj
    · exact hn
  -- Step relation from any normal `t` across its right edge `(St.uR, St.wR)` to `nxt = otherTri t St.uR St.wR`
  have hstep : ∀ (t : Fin 16) (ht : t ≠ iStar) (St : TriSlice pos ε t),
      let nxt := otherTri t St.uR St.wR
      if nxt = iStar then
        St.xR = Sstar.xR ∧ t = otherTri iStar Sstar.uR Sstar.wR
      else
        ∃ Snxt : TriSlice pos ε nxt,
          Snxt.xL = St.xR ∧ St.xR < Snxt.xR ∧
          otherTri nxt Snxt.uL Snxt.wL = t := by
    intro t ht St
    dsimp only
    have hsp := otherTri_spec t St.uR St.wR St.huR_ne St.huR_in St.hwR_in
    let nxt := otherTri t St.uR St.wR
    have hsign_t := slice_side_sign St St.huR_ne St.huR_in St.hwR_in St.hcrossR
      (x := (St.xL + St.xR) / 2) ⟨by linarith [St.hlt], by linarith [St.hlt]⟩
    rw [St.hxR] at hsign_t
    have hvt := thirdVert_spec t St.uR St.wR St.huR_ne St.huR_in St.hwR_in
    have hvnxt := thirdVert_spec nxt St.uR St.wR St.huR_ne hsp.2.1 hsp.2.2.1
    split_ifs with hhit
    · -- nxt = iStar: t and iStar are on the SAME side of edge (St.uR, St.wR)
      have hsign_s := slice_side_sign Sstar St.huR_ne (hhit ▸ hsp.2.1) (hhit ▸ hsp.2.2.1) St.hcrossR
        (x := (Sstar.xL + Sstar.xR) / 2) ⟨by linarith [Sstar.hlt], by linarith [Sstar.hlt]⟩
      rw [St.hxR] at hsign_s
      -- vt ∉ triVerts iStar, so pos vt ∈ triInt iStar = triInt (uR, wR, vStar), hence dets have SAME sign!
      have hvt_out : inTri iStar (thirdVert t St.uR St.wR) = false := by
        by_contra hc
        have htr : inTri iStar (thirdVert t St.uR St.wR) = true := by cases h : inTri iStar _ <;> simp_all
        have hdiff := t1_distinct_tri_diff t iStar ht
        simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdiff
        rcases hdiff with ⟨x, _, hxt, hxs⟩
        have hset := inTri_eq_triple St.huR_ne hvt.2.2.symm hvt.2.1 St.huR_in St.hwR_in hvt.1 x
        rcases hset.mp hxt with rfl | rfl | rfl
        · exact Bool.false_ne_true (hxs.symm.trans (hhit ▸ hsp.2.1))
        · exact Bool.false_ne_true (hxs.symm.trans (hhit ▸ hsp.2.2.1))
        · exact Bool.false_ne_true (hxs.symm.trans htr)
      have hvt_in := hStar (thirdVert t St.uR St.wR) hvt_out
      have hvStar := thirdVert_spec iStar St.uR St.wR St.huR_ne (hhit ▸ hsp.2.1) (hhit ▸ hsp.2.2.1)
      rw [triInt_eq_of_inTri pos St.huR_ne hvStar.2.2.symm hvStar.2.1 (hhit ▸ hsp.2.1) (hhit ▸ hsp.2.2.1) hvStar.1] at hvt_in
      have hsame_det : 0 < det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
          det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR)) := by
        rcases hvt_in with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have hsum := det_sum (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR)) (pos (thirdVert t St.uR St.wR))
          nlinarith
        · have hsum := det_sum (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR)) (pos (thirdVert t St.uR St.wR))
          nlinarith
      have hprod : 0 < ((pos St.wR).2 - (pos St.uR).2) ^ 2 *
          (St.xR - (St.xL + St.xR) / 2) * (St.xR - (Sstar.xL + Sstar.xR) / 2) *
          (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
           det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR))) := by
        have hmul := mul_pos hsign_t hsign_s
        linarith [show ((pos St.wR).2 - (pos St.uR).2) ^ 2 *
          (St.xR - (St.xL + St.xR) / 2) * (St.xR - (Sstar.xL + Sstar.xR) / 2) *
          (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
           det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR))) =
          (((pos St.wR).2 - (pos St.uR).2) * (St.xR - (St.xL + St.xR) / 2) * det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR))) *
          (((pos St.wR).2 - (pos St.uR).2) * (St.xR - (Sstar.xL + Sstar.xR) / 2) * det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR))) by ring]
      have hsq : 0 < ((pos St.wR).2 - (pos St.uR).2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (edgeCrosses_ne_y St.hcrossR).symm)
      have hfac_pos : 0 < ((pos St.wR).2 - (pos St.uR).2) ^ 2 * (St.xR - (St.xL + St.xR) / 2) *
          (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
           det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR))) :=
        mul_pos (mul_pos hsq (by linarith [St.hlt])) hsame_det
      have hgt_mid : (Sstar.xL + Sstar.xR) / 2 < St.xR := by
        have hre : ((pos St.wR).2 - (pos St.uR).2) ^ 2 * (St.xR - (St.xL + St.xR) / 2) *
            (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
             det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR))) *
            (St.xR - (Sstar.xL + Sstar.xR) / 2) =
            ((pos St.wR).2 - (pos St.uR).2) ^ 2 *
            (St.xR - (St.xL + St.xR) / 2) * (St.xR - (Sstar.xL + Sstar.xR) / 2) *
            (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
             det (pos St.uR) (pos St.wR) (pos (thirdVert iStar St.uR St.wR))) := by ring
        nlinarith
      have hend := slice_edge_endpoint Sstar St.huR_ne (hhit ▸ hsp.2.1) (hhit ▸ hsp.2.2.1) St.hcrossR
      rw [St.hxR] at hend
      have hxR_eq : St.xR = Sstar.xR := by
        rcases hend with hL | hR
        · linarith [Sstar.hlt]
        · exact hR
      -- Also identify t = otherTri iStar Sstar.uR Sstar.wR:
      have ht_eq : t = otherTri iStar Sstar.uR Sstar.wR := by
        have ho := Sstar.honly St.uR St.wR St.huR_ne (hhit ▸ hsp.2.1) (hhit ▸ hsp.2.2.1) St.hcrossR
        have hinv : otherTri iStar St.uR St.wR = t := by
          rw [← hhit]; exact otherTri_involution t St.uR St.wR St.huR_ne St.huR_in St.hwR_in
        rw [hinv] at ho
        rcases ho with hL | hR
        · exfalso
          have hsh : inTri t Sstar.uL = true ∧ inTri t Sstar.wL = true := by
            rw [hL]; exact ⟨(otherTri_spec iStar Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in).2.1,
                            (otherTri_spec iStar Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in).2.2.1⟩
          have hsub_t : Sstar.uL = St.uR ∨ Sstar.uL = St.wR := by
            by_contra hne'
            push_neg at hne'
            have hvt_eq : Sstar.uL = thirdVert t St.uR St.wR := by
              have hset := inTri_eq_triple St.huR_ne hvt.2.2.symm hvt.2.1 St.huR_in St.hwR_in hvt.1 Sstar.uL
              rcases hset.mp hsh.1 with h | h | h
              · exact absurd h hne'.1
              · exact absurd h hne'.2
              · exact h
            exact Bool.false_ne_true (hvt_out.symm.trans (hvt_eq ▸ Sstar.huL_in))
          have hsub_t2 : Sstar.wL = St.uR ∨ Sstar.wL = St.wR := by
            by_contra hne'
            push_neg at hne'
            have hvt_eq : Sstar.wL = thirdVert t St.uR St.wR := by
              have hset := inTri_eq_triple St.huR_ne hvt.2.2.symm hvt.2.1 St.huR_in St.hwR_in hvt.1 Sstar.wL
              rcases hset.mp hsh.2 with h | h | h
              · exact absurd h hne'.1
              · exact absurd h hne'.2
              · exact h
            exact Bool.false_ne_true (hvt_out.symm.trans (hvt_eq ▸ Sstar.hwL_in))
          have hcx_eq : Sstar.xL = St.xR := by
            rw [← Sstar.hxL, ← St.hxR]
            rcases hsub_t with h1 | h1 <;> rcases hsub_t2 with h2 | h2
            · exact absurd (h1.trans h2.symm) Sstar.huL_ne
            · rw [h1, h2]
            · rw [h1, h2]; exact crossX_symm (edgeCrosses_ne_y St.hcrossR)
            · exact absurd (h1.trans h2.symm) Sstar.huL_ne
          linarith [Sstar.hlt]
        · exact hR
      exact ⟨hxR_eq, ht_eq⟩
    · -- nxt ≠ iStar: both t and nxt are normal, so opposite sides of edge (St.uR, St.wR)!
      obtain ⟨Snxt⟩ := tri_exists_slice_of_edge hdraw havoid nxt St.huR_ne hsp.2.1 hsp.2.2.1 St.hcrossR
      have hsign_n := slice_side_sign Snxt St.huR_ne hsp.2.1 hsp.2.2.1 St.hcrossR
        (x := (Snxt.xL + Snxt.xR) / 2) ⟨by linarith [Snxt.hlt], by linarith [Snxt.hlt]⟩
      rw [St.hxR] at hsign_n
      have hopp := t1_adj_tris_opp_side hdraw hsp.1.symm (hnorm t ht) (hnorm nxt hhit)
        St.huR_in St.hwR_in hvt.1 hsp.2.1 hsp.2.2.1 hvnxt.1 St.huR_ne hvt.2.1 hvt.2.2 hvnxt.2.1 hvnxt.2.2
      have hsq : 0 < ((pos St.wR).2 - (pos St.uR).2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (edgeCrosses_ne_y St.hcrossR).symm)
      have hprod : 0 < ((pos St.wR).2 - (pos St.uR).2) ^ 2 *
          (St.xR - (St.xL + St.xR) / 2) * (St.xR - (Snxt.xL + Snxt.xR) / 2) *
          (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
           det (pos St.uR) (pos St.wR) (pos (thirdVert nxt St.uR St.wR))) := by
        have hmul := mul_pos hsign_t hsign_n
        linarith [show ((pos St.wR).2 - (pos St.uR).2) ^ 2 *
          (St.xR - (St.xL + St.xR) / 2) * (St.xR - (Snxt.xL + Snxt.xR) / 2) *
          (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
           det (pos St.uR) (pos St.wR) (pos (thirdVert nxt St.uR St.wR))) =
          (((pos St.wR).2 - (pos St.uR).2) * (St.xR - (St.xL + St.xR) / 2) * det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR))) *
          (((pos St.wR).2 - (pos St.uR).2) * (St.xR - (Snxt.xL + Snxt.xR) / 2) * det (pos St.uR) (pos St.wR) (pos (thirdVert nxt St.uR St.wR))) by ring]
      have hfac_neg : ((pos St.wR).2 - (pos St.uR).2) ^ 2 * (St.xR - (St.xL + St.xR) / 2) *
          (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
           det (pos St.uR) (pos St.wR) (pos (thirdVert nxt St.uR St.wR))) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hsq (by linarith [St.hlt])) hopp
      have hlt_mid : St.xR < (Snxt.xL + Snxt.xR) / 2 := by
        have hre : ((pos St.wR).2 - (pos St.uR).2) ^ 2 * (St.xR - (St.xL + St.xR) / 2) *
            (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
             det (pos St.uR) (pos St.wR) (pos (thirdVert nxt St.uR St.wR))) *
            (St.xR - (Snxt.xL + Snxt.xR) / 2) =
            ((pos St.wR).2 - (pos St.uR).2) ^ 2 *
            (St.xR - (St.xL + St.xR) / 2) * (St.xR - (Snxt.xL + Snxt.xR) / 2) *
            (det (pos St.uR) (pos St.wR) (pos (thirdVert t St.uR St.wR)) *
             det (pos St.uR) (pos St.wR) (pos (thirdVert nxt St.uR St.wR))) := by ring
        nlinarith
      have hend := slice_edge_endpoint Snxt St.huR_ne hsp.2.1 hsp.2.2.1 St.hcrossR
      rw [St.hxR] at hend
      have hxL_eq : Snxt.xL = St.xR := by
        rcases hend with hL | hR
        · exact hL.symm
        · linarith [Snxt.hlt]
      -- Identify otherTri nxt Snxt.uL Snxt.wL = t!
      have ho_eq : otherTri nxt Snxt.uL Snxt.wL = t := by
        have ho := Snxt.honly St.uR St.wR St.huR_ne hsp.2.1 hsp.2.2.1 St.hcrossR
        have hinv : otherTri nxt St.uR St.wR = t := otherTri_involution t St.uR St.wR St.huR_ne St.huR_in St.hwR_in
        rw [hinv] at ho
        rcases ho with hL | hR
        · exact hL.symm
        · exfalso
          have hsh : inTri t Snxt.uR = true ∧ inTri t Snxt.wR = true := by
            rw [hR]; exact ⟨(otherTri_spec nxt Snxt.uR Snxt.wR Snxt.huR_ne Snxt.huR_in Snxt.hwR_in).2.1,
                            (otherTri_spec nxt Snxt.uR Snxt.wR Snxt.huR_ne Snxt.huR_in Snxt.hwR_in).2.2.1⟩
          have hvnxt_out : inTri t (thirdVert nxt St.uR St.wR) = false := by
            by_contra hc
            have htr : inTri t (thirdVert nxt St.uR St.wR) = true := by cases h : inTri t _ <;> simp_all
            have hdiff := t1_distinct_tri_diff nxt t hsp.1
            simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdiff
            rcases hdiff with ⟨x, _, hxn, hxt⟩
            have hset := inTri_eq_triple St.huR_ne hvnxt.2.2.symm hvnxt.2.1 hsp.2.1 hsp.2.2.1 hvnxt.1 x
            rcases hset.mp hxn with rfl | rfl | rfl
            · exact Bool.false_ne_true (hxt.symm.trans St.huR_in)
            · exact Bool.false_ne_true (hxt.symm.trans St.hwR_in)
            · exact Bool.false_ne_true (hxt.symm.trans htr)
          have hsub1 : Snxt.uR = St.uR ∨ Snxt.uR = St.wR := by
            by_contra hne'; push_neg at hne'
            have hset := inTri_eq_triple St.huR_ne hvnxt.2.2.symm hvnxt.2.1 hsp.2.1 hsp.2.2.1 hvnxt.1 Snxt.uR
            rcases hset.mp Snxt.huR_in with h | h | h
            · exact hne'.1 h
            · exact hne'.2 h
            · exact Bool.false_ne_true (hvnxt_out.symm.trans (h ▸ hsh.1))
          have hsub2 : Snxt.wR = St.uR ∨ Snxt.wR = St.wR := by
            by_contra hne'; push_neg at hne'
            have hset := inTri_eq_triple St.huR_ne hvnxt.2.2.symm hvnxt.2.1 hsp.2.1 hsp.2.2.1 hvnxt.1 Snxt.wR
            rcases hset.mp Snxt.hwR_in with h | h | h
            · exact hne'.1 h
            · exact hne'.2 h
            · exact Bool.false_ne_true (hvnxt_out.symm.trans (h ▸ hsh.2))
          have hcx : Snxt.xR = St.xR := by
            rw [← Snxt.hxR, ← St.hxR]
            rcases hsub1 with h1 | h1 <;> rcases hsub2 with h2 | h2
            · exact absurd (h1.trans h2.symm) Snxt.huR_ne
            · rw [h1, h2]
            · rw [h1, h2]; exact crossX_symm (edgeCrosses_ne_y St.hcrossR)
            · exact absurd (h1.trans h2.symm) Snxt.huR_ne
          linarith [Snxt.hlt]
      exact ⟨Snxt, hxL_eq, by linarith [Snxt.hlt], ho_eq⟩
  -- Starting triangle `t0 = otherTri iStar Sstar.uL Sstar.wL`
  let t0 := otherTri iStar Sstar.uL Sstar.wL
  have ht0_sp := otherTri_spec iStar Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in
  have hstart : ∃ S0 : TriSlice pos ε t0, S0.xL = Sstar.xL ∧ otherTri t0 S0.uL S0.wL = iStar := by
    obtain ⟨S0⟩ := tri_exists_slice_of_edge hdraw havoid t0 Sstar.huL_ne ht0_sp.2.1 ht0_sp.2.2.1 Sstar.hcrossL
    have hsign_s := slice_side_sign Sstar Sstar.huL_ne Sstar.huL_in Sstar.hwL_in Sstar.hcrossL
      (x := (Sstar.xL + Sstar.xR) / 2) ⟨by linarith [Sstar.hlt], by linarith [Sstar.hlt]⟩
    rw [Sstar.hxL] at hsign_s
    have hsign_0 := slice_side_sign S0 Sstar.huL_ne ht0_sp.2.1 ht0_sp.2.2.1 Sstar.hcrossL
      (x := (S0.xL + S0.xR) / 2) ⟨by linarith [S0.hlt], by linarith [S0.hlt]⟩
    rw [Sstar.hxL] at hsign_0
    have hv0 := thirdVert_spec t0 Sstar.uL Sstar.wL Sstar.huL_ne ht0_sp.2.1 ht0_sp.2.2.1
    have hvS := thirdVert_spec iStar Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in
    have hv0_out : inTri iStar (thirdVert t0 Sstar.uL Sstar.wL) = false := by
      by_contra hc
      have htr : inTri iStar (thirdVert t0 Sstar.uL Sstar.wL) = true := by cases h : inTri iStar _ <;> simp_all
      have hdiff := t1_distinct_tri_diff t0 iStar ht0_sp.1
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdiff
      rcases hdiff with ⟨x, _, hx0, hxs⟩
      have hset := inTri_eq_triple Sstar.huL_ne hv0.2.2.symm hv0.2.1 ht0_sp.2.1 ht0_sp.2.2.1 hv0.1 x
      rcases hset.mp hx0 with rfl | rfl | rfl
      · exact Bool.false_ne_true (hxs.symm.trans Sstar.huL_in)
      · exact Bool.false_ne_true (hxs.symm.trans Sstar.hwL_in)
      · exact Bool.false_ne_true (hxs.symm.trans htr)
    have hv0_in := hStar (thirdVert t0 Sstar.uL Sstar.wL) hv0_out
    rw [triInt_eq_of_inTri pos Sstar.huL_ne hvS.2.2.symm hvS.2.1 Sstar.huL_in Sstar.hwL_in hvS.1] at hv0_in
    have hsame_det : 0 < det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL)) *
        det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL)) := by
      rcases hv0_in with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hsum := det_sum (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL)) (pos (thirdVert t0 Sstar.uL Sstar.wL))
        nlinarith
      · have hsum := det_sum (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL)) (pos (thirdVert t0 Sstar.uL Sstar.wL))
        nlinarith
    have hsq : 0 < ((pos Sstar.wL).2 - (pos Sstar.uL).2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (edgeCrosses_ne_y Sstar.hcrossL).symm)
    have hprod : 0 < ((pos Sstar.wL).2 - (pos Sstar.uL).2) ^ 2 *
        (Sstar.xL - (Sstar.xL + Sstar.xR) / 2) * (Sstar.xL - (S0.xL + S0.xR) / 2) *
        (det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL)) *
         det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL))) := by
      have hmul := mul_pos hsign_s hsign_0
      linarith [show ((pos Sstar.wL).2 - (pos Sstar.uL).2) ^ 2 *
        (Sstar.xL - (Sstar.xL + Sstar.xR) / 2) * (Sstar.xL - (S0.xL + S0.xR) / 2) *
        (det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL)) *
         det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL))) =
        (((pos Sstar.wL).2 - (pos Sstar.uL).2) * (Sstar.xL - (Sstar.xL + Sstar.xR) / 2) * det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL))) *
        (((pos Sstar.wL).2 - (pos Sstar.uL).2) * (Sstar.xL - (S0.xL + S0.xR) / 2) * det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL))) by ring]
    have hfac_neg : ((pos Sstar.wL).2 - (pos Sstar.uL).2) ^ 2 * (Sstar.xL - (Sstar.xL + Sstar.xR) / 2) *
        (det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL)) *
         det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL))) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsq (by linarith [Sstar.hlt])) hsame_det
    have hlt_mid : Sstar.xL < (S0.xL + S0.xR) / 2 := by
      have hre : ((pos Sstar.wL).2 - (pos Sstar.uL).2) ^ 2 * (Sstar.xL - (Sstar.xL + Sstar.xR) / 2) *
          (det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL)) *
           det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL))) *
          (Sstar.xL - (S0.xL + S0.xR) / 2) =
          ((pos Sstar.wL).2 - (pos Sstar.uL).2) ^ 2 *
          (Sstar.xL - (Sstar.xL + Sstar.xR) / 2) * (Sstar.xL - (S0.xL + S0.xR) / 2) *
          (det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert t0 Sstar.uL Sstar.wL)) *
           det (pos Sstar.uL) (pos Sstar.wL) (pos (thirdVert iStar Sstar.uL Sstar.wL))) := by ring
      nlinarith
    have hend := slice_edge_endpoint S0 Sstar.huL_ne ht0_sp.2.1 ht0_sp.2.2.1 Sstar.hcrossL
    rw [Sstar.hxL] at hend
    have hxL0 : S0.xL = Sstar.xL := by
      rcases hend with hL | hR
      · exact hL.symm
      · linarith [S0.hlt]
    have ho0 : otherTri t0 S0.uL S0.wL = iStar := by
      have ho := S0.honly Sstar.uL Sstar.wL Sstar.huL_ne ht0_sp.2.1 ht0_sp.2.2.1 Sstar.hcrossL
      have hinv : otherTri t0 Sstar.uL Sstar.wL = iStar := otherTri_involution iStar Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in
      rw [hinv] at ho
      rcases ho with hL | hR
      · exact hL.symm
      · exfalso
        have hsh : inTri iStar S0.uR = true ∧ inTri iStar S0.wR = true := by
          rw [hR]; exact ⟨(otherTri_spec t0 S0.uR S0.wR S0.huR_ne S0.huR_in S0.hwR_in).2.1,
                          (otherTri_spec t0 S0.uR S0.wR S0.huR_ne S0.huR_in S0.hwR_in).2.2.1⟩
        have hsub1 : S0.uR = Sstar.uL ∨ S0.uR = Sstar.wL := by
          by_contra hne'; push_neg at hne'
          have hset := inTri_eq_triple Sstar.huL_ne hv0.2.2.symm hv0.2.1 ht0_sp.2.1 ht0_sp.2.2.1 hv0.1 S0.uR
          rcases hset.mp S0.huR_in with h | h | h
          · exact hne'.1 h
          · exact hne'.2 h
          · exact Bool.false_ne_true (hv0_out.symm.trans (h ▸ hsh.1))
        have hsub2 : S0.wR = Sstar.uL ∨ S0.wR = Sstar.wL := by
          by_contra hne'; push_neg at hne'
          have hset := inTri_eq_triple Sstar.huL_ne hv0.2.2.symm hv0.2.1 ht0_sp.2.1 ht0_sp.2.2.1 hv0.1 S0.wR
          rcases hset.mp S0.hwR_in with h | h | h
          · exact hne'.1 h
          · exact hne'.2 h
          · exact Bool.false_ne_true (hv0_out.symm.trans (h ▸ hsh.2))
        have hcx : S0.xR = Sstar.xL := by
          rw [← S0.hxR, ← Sstar.hxL]
          rcases hsub1 with h1 | h1 <;> rcases hsub2 with h2 | h2
          · exact absurd (h1.trans h2.symm) S0.huR_ne
          · rw [h1, h2]
          · rw [h1, h2]; exact crossX_symm (edgeCrosses_ne_y Sstar.hcrossL)
          · exact absurd (h1.trans h2.symm) S0.huR_ne
        linarith [S0.hlt]
    exact ⟨S0, hxL0, ho0⟩
  -- Build the walk by induction on `visited : Finset (Fin 16)` (size ≤ 16, strict decrease of `16 - visited.card`)!
  have hbuild : ∀ (n : ℕ) (vis : Finset (Fin 16)) (cur prev : Fin 16)
      (hcur : cur ≠ iStar) (Scur : TriSlice pos ε cur),
      16 - vis.card ≤ n →
      (∀ t ∈ vis, ∃ St : TriSlice pos ε t, St.xR ≤ Scur.xL) →
      otherTri cur Scur.uL Scur.wL = prev →
      ∃ p : List (Fin 16),
        p.Nodup ∧
        (∀ t ∈ p, t ∉ vis) ∧
        (∀ t ∈ p, t ≠ iStar) ∧
        p.IsChain (fun a b => dualAdjB a b = true) ∧
        p.head? = some cur ∧
        p.getLast? = some (otherTri iStar Sstar.uR Sstar.wR) ∧
        (∀ x : ℝ, Scur.xL ≤ x → x ≤ Sstar.xR →
          ∃ t ∈ p, (x, ε) ∈ triClosed (triPos pos t).1 (triPos pos t).2.1 (triPos pos t).2.2) ∧
        (iStar = 15 → ∀ (f : Fin 16 → ℝ) (B : ℝ), 0 ≤ B →
          (∀ j : Fin 16, 0 ≤ f j) →
          (∀ j : Fin 16, isMarked j = false → f j = 0) →
          (∀ m : Fin 9, f (markedIdx m) ≤
            if edgeCrosses ε (pos (triVerts (markedIdx m)).2.1) (pos (triVerts (markedIdx m)).2.2)
            then 10 * B else 9 * B) →
          (p.map f).sum ≤ (pathWeightAux prev p : ℝ) * B) := by
    intro n
    induction n with
    | zero =>
      intro vis cur _ _ Scur hle hvis _
      exfalso
      have hnot_vis : cur ∉ vis := by
        intro hmem
        rcases hvis cur hmem with ⟨S', hS'⟩
        -- Both S' and Scur describe the same open interval triInt cur ∩ {y = ε}!
        have hmid : (Scur.xL + Scur.xR) / 2 < S'.xR := ((S'.hint _).mp ((Scur.hint _).mpr ⟨by linarith [Scur.hlt], by linarith [Scur.hlt]⟩)).2
        linarith [Scur.hlt]
      have hcard : vis.card < 16 := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ vis, fun heq => hnot_vis (heq ▸ Finset.mem_univ cur)⟩)
        simpa using hlt
      omega
    | succ n ih =>
      intro vis cur prev hcur Scur hle hvis hprev
      have hnot_vis : cur ∉ vis := by
        intro hmem
        rcases hvis cur hmem with ⟨S', hS'⟩
        have hmid : (Scur.xL + Scur.xR) / 2 < S'.xR := ((S'.hint _).mp ((Scur.hint _).mpr ⟨by linarith [Scur.hlt], by linarith [Scur.hlt]⟩)).2
        linarith [Scur.hlt]
      -- Weight bound at current node `cur` with neighbors `prev` and `nxt = otherTri cur Scur.uR Scur.wR`:
      have hf_cur : ∀ (f : Fin 16 → ℝ) (B : ℝ), 0 ≤ B →
          (∀ j : Fin 16, 0 ≤ f j) →
          (∀ j : Fin 16, isMarked j = false → f j = 0) →
          (∀ m : Fin 9, f (markedIdx m) ≤
            if edgeCrosses ε (pos (triVerts (markedIdx m)).2.1) (pos (triVerts (markedIdx m)).2.2)
            then 10 * B else 9 * B) →
          f cur ≤ (nodeWeight cur prev (otherTri cur Scur.uR Scur.wR) : ℝ) * B := by
        intro f B hB hf0 hfunm hf_m
        cases hm : isMarked cur
        · rw [hfunm cur hm]; simp [nodeWeight, hm]
        · obtain ⟨m, rfl⟩ := (isMarked_iff_exists cur).mp hm
          have hfm := hf_m m
          have htop := otherTri_topNbr m
          dsimp only [nodeWeight]
          rw [hm, if_pos rfl]
          split_ifs with hgood
          · by_cases hc : edgeCrosses ε (pos (triVerts (markedIdx m)).2.1) (pos (triVerts (markedIdx m)).2.2)
            · rw [if_pos hc] at hfm; push_cast; exact hfm
            · rw [if_neg hc] at hfm; push_cast; linarith
          · have hnot_top : ¬ edgeCrosses ε (pos (triVerts (markedIdx m)).2.1) (pos (triVerts (markedIdx m)).2.2) := by
              intro hc
              have hd_m := triVerts_distinct (markedIdx m)
              have ho := Scur.honly (triVerts (markedIdx m)).2.1 (triVerts (markedIdx m)).2.2
                hd_m.2.1 (by simp [inTri]) (by simp [inTri]) hc
              rw [htop, hprev] at ho
              simp only [Bool.or_eq_true, beq_iff_eq] at hgood
              exact hgood (ho.imp Eq.symm Eq.symm)
            rw [if_neg hnot_top] at hfm
            push_cast
            exact hfm
      have hst := hstep cur hcur Scur
      dsimp only at hst
      split_ifs at hst with hhit
      · -- Base case: nxt = iStar, return [cur]
        refine ⟨[cur], List.nodup_singleton _, fun t ht => by simp at ht; subst ht; exact hnot_vis,
          fun t ht => by simp at ht; subst ht; exact hcur,
          List.isChain_singleton _, rfl, by simp [hst.2],
          fun x hxL hxR => ⟨cur, List.mem_cons_self, (Scur.hcl x).mpr ⟨hxL, hst.1.symm ▸ hxR⟩⟩,
          fun hi15 f B hB hf0 hfunm hf_m => ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pathWeightAux]
        have h := hf_cur f B hB hf0 hfunm hf_m
        rwa [hhit, hi15] at h
      · -- Inductive step: nxt ≠ iStar
        rcases hst with ⟨Snxt, hxL_nxt, hxR_gt, ho_nxt⟩
        let vis' := insert cur vis
        have hcard' : vis'.card = vis.card + 1 := Finset.card_insert_of_notMem hnot_vis
        have hle' : 16 - vis'.card ≤ n := by omega
        have hvis' : ∀ t ∈ vis', ∃ St : TriSlice pos ε t, St.xR ≤ Snxt.xL := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | htv
          · exact ⟨Scur, hxL_nxt.symm.le⟩
          · rcases hvis t htv with ⟨St, hSt⟩
            exact ⟨St, hSt.trans (Scur.hlt.le.trans hxL_nxt.symm.le)⟩
        obtain ⟨rest, hnd_r, hnot_r, hne_r, hch_r, hhd_r, hlast_r, hcov_r, hwt_r⟩ :=
          ih vis' (otherTri cur Scur.uR Scur.wR) cur hhit Snxt hle' hvis' ho_nxt
        have hcur_not_r : cur ∉ rest := fun h => hnot_r cur h (Finset.mem_insert_self _ _)
        have hdual := (otherTri_spec cur Scur.uR Scur.wR Scur.huR_ne Scur.huR_in Scur.hwR_in).2.2.2
        cases hrest : rest with
        | nil => simp [hrest] at hhd_r
        | cons nxt rest' =>
          simp only [hrest, List.head?_cons, Option.some.injEq] at hhd_r
          refine ⟨cur :: nxt :: rest',
            List.nodup_cons.mpr ⟨hrest ▸ hcur_not_r, hrest ▸ hnd_r⟩,
            fun t ht => by
              rcases List.mem_cons.mp ht with rfl | htr
              · exact hnot_vis
              · exact fun hv => hnot_r t (hrest ▸ htr) (Finset.mem_insert_of_mem hv),
            fun t ht => by
              rcases List.mem_cons.mp ht with rfl | htr
              · exact hcur
              · exact hne_r t (hrest ▸ htr),
            List.isChain_cons_cons.mpr ⟨hhd_r.symm ▸ hdual, hrest ▸ hch_r⟩,
            rfl,
            by simpa [List.getLast?_cons_cons] using (hrest ▸ hlast_r),
            fun x hxL hxR => by
              by_cases hle_x : x ≤ Scur.xR
              · exact ⟨cur, List.mem_cons_self, (Scur.hcl x).mpr ⟨hxL, hle_x⟩⟩
              · push_neg at hle_x
                obtain ⟨t, ht, hclt⟩ := hcov_r x (hxL_nxt ▸ hle_x.le) hxR
                exact ⟨t, List.mem_cons_of_mem _ (hrest ▸ ht), hclt⟩,
            fun hi15 f B hB hf0 hfunm hf_m => ?_⟩
          simp only [List.map_cons, List.sum_cons, pathWeightAux, Nat.cast_add, add_mul]
          have h1 := hf_cur f B hB hf0 hfunm hf_m
          rw [← hhd_r] at h1
          have h2 := hwt_r hi15 f B hB hf0 hfunm hf_m
          rw [hrest] at h2
          simp only [List.map_cons, List.sum_cons] at h2
          linarith
  obtain ⟨S0, hxL0, ho0⟩ := hstart
  obtain ⟨p, hnd, _, hne, hch, hhd, hlast, hcov, hwt⟩ :=
    hbuild 16 ∅ t0 iStar ht0_sp.1 S0 (by simp) (by simp) ho0
  refine ⟨p, hnd, hne, hch, hhd, hlast,
    fun x hxL hxR => hcov x (hxL0 ▸ hxL.le) hxR.le,
    fun j hj ⟨x0, hx0⟩ => ?_, fun hi15 => hi15 ▸ hwt hi15⟩
  -- Completeness: if j ≠ iStar meets {y = ε}, its open interval lies inside (Sstar.xL, Sstar.xR) and meets some t ∈ p!
  obtain ⟨Sj⟩ := tri_exists_slice hdraw havoid j ⟨x0, hx0⟩
  let xm := (Sj.xL + Sj.xR) / 2
  have hxm_j : (xm, ε) ∈ triInt (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2 :=
    (Sj.hint xm).mpr ⟨by dsimp only [xm]; linarith [Sj.hlt], by dsimp only [xm]; linarith [Sj.hlt]⟩
  -- Show (xm, ε) ∈ triInt iStar via triInt_of_bary_in_triClosed_with_one_triInt!
  have hxm_star : (xm, ε) ∈ triInt (triPos pos iStar).1 (triPos pos iStar).2.1 (triPos pos iStar).2.2 := by
    have hdiff := t1_distinct_tri_diff j iStar hj
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdiff
    rcases hdiff with ⟨v, _, hvj, hvs⟩
    have hv_in := hStar v hvs
    have hcl_s : ∀ u : Fin 10, pos u ∈ triClosed (triPos pos iStar).1 (triPos pos iStar).2.1 (triPos pos iStar).2.2 := by
      intro u
      cases hu : inTri iStar u
      · exact triInt_subset_triClosed _ _ _ (hStar u hu)
      · exact mem_triClosed_of_inTri hdraw iStar u hu
    have hone : pos (triVerts j).1 ∈ triInt (triPos pos iStar).1 (triPos pos iStar).2.1 (triPos pos iStar).2.2 ∨
        pos (triVerts j).2.1 ∈ triInt (triPos pos iStar).1 (triPos pos iStar).2.1 (triPos pos iStar).2.2 ∨
        pos (triVerts j).2.2 ∈ triInt (triPos pos iStar).1 (triPos pos iStar).2.1 (triPos pos iStar).2.2 := by
      simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hvj
      rcases hvj with (rfl | rfl) | rfl
      · exact Or.inl hv_in
      · exact Or.inr (Or.inl hv_in)
      · exact Or.inr (Or.inr hv_in)
    have hds := tri_det_ne_zero hdraw (t1_tri_adj iStar).1 (t1_tri_adj iStar).2.1 (t1_tri_adj iStar).2.2
    have hdj := tri_det_ne_zero hdraw (t1_tri_adj j).1 (t1_tri_adj j).2.1 (t1_tri_adj j).2.2
    exact triInt_of_bary_in_triClosed_with_one_triInt hds hdj hxm_j (hcl_s _) (hcl_s _) (hcl_s _) hone
  have hxm_bnd := (Sstar.hint xm).mp hxm_star
  obtain ⟨t, ht_mem, hxm_t⟩ := hcov xm (hxL0 ▸ hxm_bnd.1.le) hxm_bnd.2.le
  by_cases hjt : j = t
  · exact hjt ▸ ht_mem
  · exfalso
    -- Since xm ∈ (Sj.xL, Sj.xR) and (xm, ε) ∈ triClosed t, either (xm, ε) ∈ triInt t (contradicting disjointness)
    -- or xm is an endpoint of t, in which case shifting slightly into triInt t stays in (Sj.xL, Sj.xR)!
    have hcl_t_nonempty : ∃ x' : ℝ, (x', ε) ∈ triInt (triPos pos t).1 (triPos pos t).2.1 (triPos pos t).2.2 ∧
        Sj.xL < x' ∧ x' < Sj.xR := by
      -- Since t ∈ p, t has a slice! Actually let's get St from `hxm_t`? Even simpler:
      -- `t` is on `p` so `t` crosses `{y = ε}`: `x' ∈ triClosed t` and `pos v.2 ≠ ε` forces `triInt t` to meet `{y = ε}`!
      have hdt := tri_det_ne_zero hdraw (t1_tri_adj t).1 (t1_tri_adj t).2.1 (t1_tri_adj t).2.2
      dsimp only [triPos] at hxm_t
      rw [triClosed_eq_triInt_union_triBd hdt] at hxm_t
      rcases hxm_t with hxm_int | hxm_bd
      · exact ⟨xm, hxm_int, by dsimp only [xm]; linarith [Sj.hlt], by dsimp only [xm]; linarith [Sj.hlt]⟩
      · -- (xm, ε) ∈ triBd t; since all vertices have y ≠ ε, it lies on an open edge (u, w) of t crossing {y = ε}!
        have hcross_t : ∃ x1 : ℝ, (x1, ε) ∈ triInt (triPos pos t).1 (triPos pos t).2.1 (triPos pos t).2.2 := by
          have hedge : ∀ u w : Fin 10, u ≠ w → inTri t u = true → inTri t w = true →
              (xm, ε) ∈ segment ℝ (pos u) (pos w) →
              ∃ x1 : ℝ, (x1, ε) ∈ triInt (triPos pos t).1 (triPos pos t).2.1 (triPos pos t).2.2 := by
            intro u w huw htu htw hseg
            rw [segment_eq_open_union_ends] at hseg
            rcases hseg with ⟨r, s, hr, hs, hrs, hq⟩ | (h | h)
            · have hy : r * (pos u).2 + s * (pos w).2 = ε := by
                have := congrArg Prod.snd hq; simpa [Prod.smul_def] using this
              have hcuw : edgeCrosses ε (pos u) (pos w) := by
                dsimp only [edgeCrosses]
                have hu_ne := havoid u; have hw_ne := havoid w
                rcases lt_or_gt_of_ne hu_ne with hu | hu <;> rcases lt_or_gt_of_ne hw_ne with hw | hw
                · have m1 := mul_lt_mul_of_pos_left hu hr
                  have m2 := mul_lt_mul_of_pos_left hw hs
                  have hε : r * ε + s * ε = ε := by linear_combination ε * hrs
                  linarith
                · nlinarith
                · nlinarith
                · have m1 := mul_lt_mul_of_pos_left hu hr
                  have m2 := mul_lt_mul_of_pos_left hw hs
                  have hε : r * ε + s * ε = ε := by linear_combination ε * hrs
                  linarith
              obtain ⟨St⟩ := tri_exists_slice_of_edge hdraw havoid t huw htu htw hcuw
              exact ⟨(St.xL + St.xR) / 2, (St.hint _).mpr ⟨by linarith [St.hlt], by linarith [St.hlt]⟩⟩
            · exact absurd (congrArg Prod.snd h).symm (havoid u)
            · exact absurd (congrArg Prod.snd h).symm (havoid w)
          have hdt_v := triVerts_distinct t
          rcases hxm_bd with (h | h) | h
          · exact hedge _ _ hdt_v.1 (by simp [inTri]) (by simp [inTri]) h
          · exact hedge _ _ hdt_v.2.1 (by simp [inTri]) (by simp [inTri]) h
          · exact hedge _ _ hdt_v.2.2 (by simp [inTri]) (by simp [inTri]) h
        obtain ⟨St⟩ := tri_exists_slice hdraw havoid t hcross_t
        have hxm_cl : St.xL ≤ xm ∧ xm ≤ St.xR := (St.hcl xm).mp (by
          dsimp only [triPos]; rw [triClosed_eq_triInt_union_triBd hdt]; exact Or.inr hxm_bd)
        let x' := (max Sj.xL St.xL + min Sj.xR St.xR) / 2
        have hlt_ov : max Sj.xL St.xL < min Sj.xR St.xR := by
          apply max_lt
          · exact lt_min Sj.hlt (lt_of_lt_of_le (by dsimp only [xm]; linarith [Sj.hlt]) hxm_cl.2)
          · exact lt_min (lt_of_le_of_lt hxm_cl.1 (by dsimp only [xm]; linarith [Sj.hlt])) St.hlt
        refine ⟨x', (St.hint x').mpr ⟨by dsimp only [x']; linarith [le_max_right Sj.xL St.xL, hlt_ov],
            by dsimp only [x']; linarith [min_le_right Sj.xR St.xR, hlt_ov]⟩,
          by dsimp only [x']; linarith [le_max_left Sj.xL St.xL, hlt_ov],
          by dsimp only [x']; linarith [min_le_left Sj.xR St.xR, hlt_ov]⟩
    rcases hcl_t_nonempty with ⟨x', hx'_t, hx'_L, hx'_R⟩
    exact Set.disjoint_left.mp (t1_normal_triInt_disjoint hdraw hjt (hnorm j hj) (hnorm t (hne t ht_mem)))
      ((Sj.hint x').mpr ⟨hx'_L, hx'_R⟩) hx'_t

/-! ### Section 6: Shear Coverage, Subgraph Localization, Principal Induction & `OMA.solution` -/

def shear (lam : ℝ) (p : Pt) : Pt := (p.1, p.2 + lam * p.1)

lemma det_shear (lam : ℝ) (a b c : Pt) : det (shear lam a) (shear lam b) (shear lam c) = det a b c := by
  simp [det, shear]; ring

lemma shear_injective (lam : ℝ) : Function.Injective (shear lam) := by
  intro p q h
  have h1 : p.1 = q.1 := by simpa [shear] using congrArg Prod.fst h
  have h2 : p.2 + lam * p.1 = q.2 + lam * q.1 := by simpa [shear] using congrArg Prod.snd h
  exact Prod.ext h1 (by rw [h1] at h2; linarith)

lemma shear_comb (lam : ℝ) (p q : Pt) (r s : ℝ) (hrs : r + s = 1) :
    shear lam (r • p + s • q) = r • shear lam p + s • shear lam q := by
  ext <;> simp [shear, Prod.smul_def] <;> ring

lemma shear_mem_triInt (lam : ℝ) (a b c p : Pt) :
    shear lam p ∈ triInt (shear lam a) (shear lam b) (shear lam c) ↔ p ∈ triInt a b c := by
  simp only [triInt, Set.mem_setOf_eq, det_shear]

lemma shear_mem_triClosed (lam : ℝ) (a b c p : Pt) :
    shear lam p ∈ triClosed (shear lam a) (shear lam b) (shear lam c) ↔ p ∈ triClosed a b c := by
  simp only [triClosed, Set.mem_setOf_eq, det_shear]

lemma shear_isPlaneDrawing {V : Type*} {G : SimpleGraph V} {pos : V → Pt}
    (hdraw : IsPlaneDrawingG G pos) (lam : ℝ) :
    IsPlaneDrawingG G (fun v => shear lam (pos v)) := by
  have himg : ∀ p q : Pt, shear lam '' openSegment ℝ p q = openSegment ℝ (shear lam p) (shear lam q) := by
    intro p q; ext x; constructor
    · rintro ⟨y, ⟨r, s, hr, hs, hrs, rfl⟩, rfl⟩
      exact ⟨r, s, hr, hs, hrs, (shear_comb lam p q r s hrs).symm⟩
    · rintro ⟨r, s, hr, hs, hrs, rfl⟩
      exact ⟨r • p + s • q, ⟨r, s, hr, hs, hrs, rfl⟩, shear_comb lam p q r s hrs⟩
  refine ⟨(shear_injective lam).comp hdraw.1, ?_, ?_⟩
  · intro u v huv w hw
    rw [← himg] at hw
    rcases hw with ⟨y, hy, hyeq⟩
    exact hdraw.2.1 u v huv w (shear_injective lam hyeq ▸ hy)
  · intro u v x y huv hxy hne
    rw [← himg, ← himg]
    exact Set.disjoint_image_of_injective (shear_injective lam) (hdraw.2.2 u v x y huv hxy hne)

/-- Every point `p ∈ triInt (tri iStar)` avoiding the 10 vertices of `T₁` lies in `triClosed (tri j)`
for some `j ≠ iStar`. -/
lemma t1_cover_triInt {pos : Fin 10 → Pt} (hdraw : IsPlaneDrawingG t1Graph pos)
    {iStar : Fin 16} (hStar : isOuterTri pos iStar)
    {p : Pt} (hp : p ∈ triInt (triPos pos iStar).1 (triPos pos iStar).2.1 (triPos pos iStar).2.2)
    (havoid_p : ∀ v : Fin 10, pos v ≠ p) :
    ∃ j : Fin 16, j ≠ iStar ∧ p ∈ triClosed (triPos pos j).1 (triPos pos j).2.1 (triPos pos j).2.2 := by
  classical
  -- Pick a shear parameter `M` strictly larger than all `|(p.2 - (pos v).2) / ((pos v).1 - p.1)|`
  let M : ℝ := (Finset.univ : Finset (Fin 10)).sum (fun v => |(p.2 - (pos v).2) / ((pos v).1 - p.1)|) + 1
  have hM_gt : ∀ v : Fin 10, |(p.2 - (pos v).2) / ((pos v).1 - p.1)| < M := by
    intro v
    have hle : |(p.2 - (pos v).2) / ((pos v).1 - p.1)| ≤
        (Finset.univ : Finset (Fin 10)).sum (fun w => |(p.2 - (pos w).2) / ((pos w).1 - p.1)|) :=
      Finset.single_le_sum (f := fun w : Fin 10 => |(p.2 - (pos w).2) / ((pos w).1 - p.1)|)
        (fun w _ => abs_nonneg _) (Finset.mem_univ v)
    linarith
  let pos' : Fin 10 → Pt := fun v => shear M (pos v)
  let p' : Pt := shear M p
  have hdraw' : IsPlaneDrawingG t1Graph pos' := shear_isPlaneDrawing hdraw M
  have hStar' : isOuterTri pos' iStar := by
    intro v hv; exact (shear_mem_triInt M _ _ _ _).mpr (hStar v hv)
  have havoid' : ∀ v : Fin 10, (pos' v).2 ≠ p'.2 := by
    intro v heq
    dsimp only [pos', p', shear] at heq
    by_cases hx : (pos v).1 = p.1
    · rw [hx] at heq
      exact havoid_p v (Prod.ext hx (by linarith))
    · have hne : (pos v).1 - p.1 ≠ 0 := sub_ne_zero.mpr hx
      have hMeq : M = (p.2 - (pos v).2) / ((pos v).1 - p.1) := by
        field_simp [hne]; linarith
      have hlt := hM_gt v
      rw [← hMeq] at hlt
      have hMpos : 0 < M := by
        dsimp only [M]
        have : 0 ≤ (Finset.univ : Finset (Fin 10)).sum (fun w => |(p.2 - (pos w).2) / ((pos w).1 - p.1)|) :=
          Finset.sum_nonneg (fun w _ => abs_nonneg _)
        linarith
      rw [abs_of_pos hMpos] at hlt
      exact lt_irrefl M hlt
  have hp'_in : p' ∈ triInt (triPos pos' iStar).1 (triPos pos' iStar).2.1 (triPos pos' iStar).2.2 :=
    (shear_mem_triInt M _ _ _ _).mpr hp
  have hp'_pair : (p'.1, p'.2) = p' := Prod.eta p'
  obtain ⟨Sstar⟩ := tri_exists_slice hdraw' havoid' iStar ⟨p'.1, hp'_pair.symm ▸ hp'_in⟩
  obtain ⟨walk, _, hne, _, _, _, hcov, _, _⟩ := t1_horiz_walk hdraw' hStar' havoid' Sstar
  have hx_bnd := (Sstar.hint p'.1).mp (hp'_pair.symm ▸ hp'_in)
  obtain ⟨j, hj_mem, hj_cl⟩ := hcov p'.1 hx_bnd.1 hx_bnd.2
  rw [hp'_pair] at hj_cl
  exact ⟨j, hne j hj_mem, (shear_mem_triClosed M _ _ _ _).mp hj_cl⟩

/-- Inductive reachability from any inner vertex of `TGraph k` to any boundary vertex `Sum.inl b`
passing only through `InnerVert k`. -/
inductive InnerReach (k : ℕ) (b : Fin 3) : InnerVert k → Prop
  | step {w : InnerVert k} (hadj : (TGraph k).Adj (Sum.inr w) (Sum.inl b)) :
      InnerReach k b w
  | trans {w1 w2 : InnerVert k} (hadj : (TGraph k).Adj (Sum.inr w1) (Sum.inr w2))
      (h : InnerReach k b w2) : InnerReach k b w1

lemma innerReach_all : ∀ (k : ℕ) (w : InnerVert (k + 1)) (b : Fin 3), InnerReach (k + 1) b w := by
  intro k
  induction k with
  | zero =>
    intro w b
    cases w with
    | top _ v =>
      have hnbr := outer_vert_has_inner_nbr b
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnbr
      rcases hnbr with ⟨w0, _, hw0_ge, hw0_adj⟩
      have hreach_top : ∀ (n : ℕ) (u x : Fin 10), 3 ≤ u.val → 3 ≤ x.val →
          reachAvoid 15 u n x = true →
          InnerReach 1 b (.top 0 ⟨x.val - 3, by omega⟩) →
          InnerReach 1 b (.top 0 ⟨u.val - 3, by omega⟩) := by
        intro n
        induction n with
        | zero =>
          intro u x _ _ hr hrx
          simp [reachAvoid] at hr; subst hr; exact hrx
        | succ n ihn =>
          intro u x hu hx hr hrx
          simp only [reachAvoid, reachAvoidStep, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', List.any_eq_true] at hr
          rcases hr with hr | ⟨_, y, _, hry, hyx⟩
          · exact ihn u x hu hx hr hrx
          · have hy_ge : 3 ≤ y.val := by
              have hmem_out : ∀ m a c, inTri 15 a = false → reachAvoid 15 a m c = true → inTri 15 c = false := by
                intro m; induction m with
                | zero => intro a c ha h; simp [reachAvoid] at h; subst h; exact ha
                | succ m ihm =>
                  intro a c ha h
                  simp only [reachAvoid, reachAvoidStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
                  rcases h with h | ⟨hc, _⟩
                  · exact ihm a c ha h
                  · exact hc
              have hu_out : inTri 15 u = false := by
                simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
                        by intro h; have := congrArg Fin.val h; simp at this; omega⟩,
                       by intro h; have := congrArg Fin.val h; simp at this; omega⟩
              have hy_out := hmem_out n u y hu_out hry
              simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hy_out
              by_contra hlt; push_neg at hlt
              rcases y with ⟨yv, hyv⟩
              interval_cases yv
              · exact hy_out.1.1 rfl
              · exact hy_out.1.2 rfl
              · exact hy_out.2 rfl
            have hadj_yx : (TGraph 1).Adj (Sum.inr (.top 0 ⟨y.val - 3, by omega⟩))
                                          (Sum.inr (.top 0 ⟨x.val - 3, by omega⟩)) := by
              left
              refine ⟨y, x, hyx, ?_, ?_⟩
              · have hny : ¬ y.val < 3 := by omega
                simp [embTop, hny]
              · have hnx : ¬ x.val < 3 := by omega
                simp [embTop, hnx]
            exact ihn u y hu hy_ge hry (InnerReach.trans hadj_yx hrx)
      have hbase : InnerReach 1 b (.top 0 ⟨w0.val - 3, by omega⟩) := by
        apply InnerReach.step
        left
        have hadj_bw : t1Graph.Adj ⟨b.val, by omega⟩ w0 := hw0_adj
        refine ⟨w0, ⟨b.val, by omega⟩, hadj_bw.symm, ?_, ?_⟩
        · have hnw : ¬ w0.val < 3 := by omega
          simp [embTop, hnw]
        · simp [embTop, b.isLt]
      have hv_out : inTri 15 ⟨v.val + 3, by omega⟩ = false := by
        simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega,
                by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega⟩,
               by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega⟩
      have hw0_out : inTri 15 w0 = false := by
        simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
                by intro h; have := congrArg Fin.val h; simp at this; omega⟩,
               by intro h; have := congrArg Fin.val h; simp at this; omega⟩
      have hres := hreach_top 8 ⟨v.val + 3, by omega⟩ w0 (by simp) hw0_ge
        (t1_four_connected_bool 15 ⟨v.val + 3, by omega⟩ w0 hv_out hw0_out) hbase
      have hveq : (⟨(⟨v.val + 3, by omega⟩ : Fin 10).val - 3, by omega⟩ : Fin 7) = v := Fin.ext (by simp)
      rwa [hveq] at hres
    | sub _ _ w0 => exact nomatch w0
  | succ k ih =>
    have htop_reach : ∀ (v : Fin 7) (b : Fin 3), InnerReach (k + 2) b (.top (k + 1) v) := by
      intro v b
      have hnbr := outer_vert_has_inner_nbr b
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnbr
      rcases hnbr with ⟨w0, _, hw0_ge, hw0_adj⟩
      have hreach_top : ∀ (n : ℕ) (u x : Fin 10), 3 ≤ u.val → 3 ≤ x.val →
          reachAvoid 15 u n x = true →
          InnerReach (k + 2) b (.top (k + 1) ⟨x.val - 3, by omega⟩) →
          InnerReach (k + 2) b (.top (k + 1) ⟨u.val - 3, by omega⟩) := by
        intro n; induction n with
        | zero => intro u x _ _ hr hrx; simp [reachAvoid] at hr; subst hr; exact hrx
        | succ n ihn =>
          intro u x hu hx hr hrx
          simp only [reachAvoid, reachAvoidStep, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', List.any_eq_true] at hr
          rcases hr with hr | ⟨_, y, _, hry, hyx⟩
          · exact ihn u x hu hx hr hrx
          · have hy_ge : 3 ≤ y.val := by
              have hmem_out : ∀ m a c, inTri 15 a = false → reachAvoid 15 a m c = true → inTri 15 c = false := by
                intro m; induction m with
                | zero => intro a c ha h; simp [reachAvoid] at h; subst h; exact ha
                | succ m ihm =>
                  intro a c ha h
                  simp only [reachAvoid, reachAvoidStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
                  rcases h with h | ⟨hc, _⟩
                  · exact ihm a c ha h
                  · exact hc
              have hu_out : inTri 15 u = false := by
                simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
                        by intro h; have := congrArg Fin.val h; simp at this; omega⟩,
                       by intro h; have := congrArg Fin.val h; simp at this; omega⟩
              have hy_out := hmem_out n u y hu_out hry
              simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hy_out
              by_contra hlt; push_neg at hlt
              rcases y with ⟨yv, hyv⟩
              interval_cases yv
              · exact hy_out.1.1 rfl
              · exact hy_out.1.2 rfl
              · exact hy_out.2 rfl
            have hadj_yx : (TGraph (k + 2)).Adj (Sum.inr (.top (k + 1) ⟨y.val - 3, by omega⟩))
                                                (Sum.inr (.top (k + 1) ⟨x.val - 3, by omega⟩)) := by
              left
              refine ⟨y, x, hyx, ?_, ?_⟩
              · have hny : ¬ y.val < 3 := by omega
                simp [embTop, hny]
              · have hnx : ¬ x.val < 3 := by omega
                simp [embTop, hnx]
            exact ihn u y hu hy_ge hry (InnerReach.trans hadj_yx hrx)
      have hbase : InnerReach (k + 2) b (.top (k + 1) ⟨w0.val - 3, by omega⟩) := by
        apply InnerReach.step
        left
        have hadj_bw : t1Graph.Adj ⟨b.val, by omega⟩ w0 := hw0_adj
        refine ⟨w0, ⟨b.val, by omega⟩, hadj_bw.symm, ?_, ?_⟩
        · have hnw : ¬ w0.val < 3 := by omega
          simp [embTop, hnw]
        · simp [embTop, b.isLt]
      have hv_out : inTri 15 ⟨v.val + 3, by omega⟩ = false := by
        simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega,
                by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega⟩,
               by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega⟩
      have hw0_out : inTri 15 w0 = false := by
        simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
                by intro h; have := congrArg Fin.val h; simp at this; omega⟩,
               by intro h; have := congrArg Fin.val h; simp at this; omega⟩
      have hres := hreach_top 8 ⟨v.val + 3, by omega⟩ w0 (by simp) hw0_ge
        (t1_four_connected_bool 15 ⟨v.val + 3, by omega⟩ w0 hv_out hw0_out) hbase
      have hveq : (⟨(⟨v.val + 3, by omega⟩ : Fin 10).val - 3, by omega⟩ : Fin 7) = v := Fin.ext (by simp)
      rwa [hveq] at hres
    intro w b
    cases w with
    | top _ v => exact htop_reach v b
    | sub _ m w' =>
      have hinner_c : ∃ (c : Fin 3) (v0 : Fin 7),
          embSub (k + 1) m (Sum.inl c) = Sum.inr (.top (k + 1) v0) := by
        have h := inner_tri_has_inner_vert (markedIdx m) (Fin.ne_of_lt (marked_lt_15 m))
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨v0, _, hvin, hvge⟩
        simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hvin
        have hnot3 : ¬ v0.val < 3 := by omega
        rcases hvin with (hv | hv) | hv
        · exact ⟨0, ⟨v0.val - 3, by omega⟩, by simp [embSub, ← hv, embTop, hnot3]⟩
        · exact ⟨1, ⟨v0.val - 3, by omega⟩, by simp [embSub, ← hv, embTop, hnot3]⟩
        · exact ⟨2, ⟨v0.val - 3, by omega⟩, by simp [embSub, ← hv, embTop, hnot3]⟩
      rcases hinner_c with ⟨c, v0, hc_eq⟩
      have hlift : ∀ (x : InnerVert (k + 1)), InnerReach (k + 1) c x →
          InnerReach (k + 2) b (.sub (k + 1) m x) := by
        intro x hx
        induction hx with
        | @step x0 hadj =>
          have hadj' : (TGraph (k + 2)).Adj (Sum.inr (.sub (k + 1) m x0)) (Sum.inr (.top (k + 1) v0)) := by
            right; exact ⟨m, Sum.inr x0, Sum.inl c, hadj, rfl, hc_eq⟩
          exact InnerReach.trans hadj' (htop_reach v0 b)
        | @trans x1 x2 hadj _ ihx =>
          have hadj' : (TGraph (k + 2)).Adj (Sum.inr (.sub (k + 1) m x1)) (Sum.inr (.sub (k + 1) m x2)) := by
            right; exact ⟨m, Sum.inr x1, Sum.inr x2, hadj, rfl, rfl⟩
          exact InnerReach.trans hadj' ihx
      exact hlift w' (ih w' c)

/-- Walking an `InnerReach` chain stays on the same side of any 3-cycle in `TGraph (k+1)` that
avoids `InnerVert.sub k m` and the target boundary corner. -/
lemma innerReach_sub_same_side {k : ℕ} {pos : Vert (k + 1) → Pt}
    (hdraw : IsPlaneDrawingG (TGraph (k + 1)) pos) (m : Fin 9) (j : Fin 16)
    {b : Fin 3} (hb_not : embSub k m (Sum.inl b) ≠ embTop k (triVerts j).1 ∧
                          embSub k m (Sum.inl b) ≠ embTop k (triVerts j).2.1 ∧
                          embSub k m (Sum.inl b) ≠ embTop k (triVerts j).2.2)
    (w : InnerVert k) (hr : InnerReach k b w) :
    pos (Sum.inr (.sub k m w)) ∈ triInt (triPos (pos ∘ embTop k) j).1
                                        (triPos (pos ∘ embTop k) j).2.1
                                        (triPos (pos ∘ embTop k) j).2.2 ↔
    pos (embSub k m (Sum.inl b)) ∈ triInt (triPos (pos ∘ embTop k) j).1
                                          (triPos (pos ∘ embTop k) j).2.1
                                          (triPos (pos ∘ embTop k) j).2.2 := by
  have hadj_j := t1_tri_adj j
  have h1 : (TGraph (k + 1)).Adj (embTop k (triVerts j).1) (embTop k (triVerts j).2.1) :=
    Or.inl ⟨_, _, hadj_j.1, rfl, rfl⟩
  have h2 : (TGraph (k + 1)).Adj (embTop k (triVerts j).2.1) (embTop k (triVerts j).2.2) :=
    Or.inl ⟨_, _, hadj_j.2.1, rfl, rfl⟩
  have h3 : (TGraph (k + 1)).Adj (embTop k (triVerts j).2.2) (embTop k (triVerts j).1) :=
    Or.inl ⟨_, _, hadj_j.2.2, rfl, rfl⟩
  have hsub_ne_top : ∀ (x : InnerVert k) (v : Fin 10), Sum.inr (.sub k m x) ≠ embTop k v := by
    intro x v h; unfold embTop at h; split_ifs at h <;> simp at h
  induction hr with
  | @step x hadj =>
    have hadj' : (TGraph (k + 1)).Adj (Sum.inr (.sub k m x)) (embSub k m (Sum.inl b)) :=
      Or.inr ⟨m, Sum.inr x, Sum.inl b, hadj, rfl, rfl⟩
    exact edge_same_side_of_tri hdraw h1 h2 h3 hadj'
      ⟨hsub_ne_top x _, hsub_ne_top x _, hsub_ne_top x _⟩ hb_not
  | @trans x1 x2 hadj _ ihx =>
    have hadj' : (TGraph (k + 1)).Adj (Sum.inr (.sub k m x1)) (Sum.inr (.sub k m x2)) :=
      Or.inr ⟨m, Sum.inr x1, Sum.inr x2, hadj, rfl, rfl⟩
    exact (edge_same_side_of_tri hdraw h1 h2 h3 hadj'
      ⟨hsub_ne_top x1 _, hsub_ne_top x1 _, hsub_ne_top x1 _⟩
      ⟨hsub_ne_top x2 _, hsub_ne_top x2 _, hsub_ne_top x2 _⟩).trans ihx

lemma isPlaneDrawing_embTop {k : ℕ} {pos : Vert (k + 1) → Pt}
    (hdraw : IsPlaneDrawingG (TGraph (k + 1)) pos) :
    IsPlaneDrawingG t1Graph (pos ∘ embTop k) := by
  refine ⟨hdraw.1.comp (embTop_injective k), ?_, ?_⟩
  · intro u v huv w
    exact hdraw.2.1 (embTop k u) (embTop k v) (Or.inl ⟨u, v, huv, rfl, rfl⟩) (embTop k w)
  · intro u v x y huv hxy hne
    have hne' : s(embTop k u, embTop k v) ≠ s(embTop k x, embTop k y) := by
      intro h; apply hne
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [embTop_injective k h1, embTop_injective k h2]
      · rw [embTop_injective k h1, embTop_injective k h2, Sym2.eq_swap]
    exact hdraw.2.2 _ _ _ _ (Or.inl ⟨u, v, huv, rfl, rfl⟩) (Or.inl ⟨x, y, hxy, rfl, rfl⟩) hne'

lemma isPlaneDrawing_embSub {k : ℕ} {pos : Vert (k + 1) → Pt}
    (hdraw : IsPlaneDrawingG (TGraph (k + 1)) pos) (m : Fin 9) :
    IsPlaneDrawingG (TGraph k) (pos ∘ embSub k m) := by
  refine ⟨hdraw.1.comp (embSub_injective k m), ?_, ?_⟩
  · intro u v huv w
    exact hdraw.2.1 (embSub k m u) (embSub k m v) (Or.inr ⟨m, u, v, huv, rfl, rfl⟩) (embSub k m w)
  · intro u v x y huv hxy hne
    have hne' : s(embSub k m u, embSub k m v) ≠ s(embSub k m x, embSub k m y) := by
      intro h; apply hne
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [embSub_injective k m h1, embSub_injective k m h2]
      · rw [embSub_injective k m h1, embSub_injective k m h2, Sym2.eq_swap]
    exact hdraw.2.2 _ _ _ _ (Or.inr ⟨m, u, v, huv, rfl, rfl⟩) (Or.inr ⟨m, x, y, hxy, rfl, rfl⟩) hne'

/-- Subgraph Localization: for any marked triangle `m` with `markedIdx m ≠ iStar` (the unique outer
triangle of `pos ∘ embTop k`), EVERY child inner vertex `InnerVert.sub k m w` maps strictly inside
`triInt (tri (markedIdx m))`! -/
lemma sub_stays_inside_normal {k : ℕ} {pos : Vert (k + 1) → Pt}
    (hdraw : IsPlaneDrawingG (TGraph (k + 1)) pos)
    {iStar : Fin 16} (hStar : isOuterTri (pos ∘ embTop k) iStar)
    {m : Fin 9} (hm : markedIdx m ≠ iStar) (w : InnerVert k) :
    pos (Sum.inr (.sub k m w)) ∈
      triInt (pos (embSub k m (Sum.inl 0)))
             (pos (embSub k m (Sum.inl 1)))
             (pos (embSub k m (Sum.inl 2))) := by
  cases k with
  | zero => exact nomatch w
  | succ k' =>
    let posTop := pos ∘ embTop (k' + 1)
    have hdrawTop := isPlaneDrawing_embTop hdraw
    have hnorm : ∀ j : Fin 16, j ≠ iStar → isNormalTri posTop j := by
      intro j hj
      rcases t1_same_side_of_tri hdrawTop j with hout | hn
      · exact absurd (t1_outer_tri_unique hdrawTop hout hStar) hj
      · exact hn
    -- Helper: given any `j ≠ markedIdx m`, find a corner `b : Fin 3` of `markedIdx m` outside `triVerts j`
    have hcorner_out : ∀ j : Fin 16, markedIdx m ≠ j →
        ∃ (b : Fin 3) (vb : Fin 10),
          embSub (k' + 1) m (Sum.inl b) = embTop (k' + 1) vb ∧ inTri j vb = false := by
      intro j hmj
      have hdiff := t1_distinct_tri_diff (markedIdx m) j hmj
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdiff
      rcases hdiff with ⟨vb, _, hvm, hvj⟩
      simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hvm
      rcases hvm with (rfl | rfl) | rfl
      · exact ⟨0, _, rfl, hvj⟩
      · exact ⟨1, _, rfl, hvj⟩
      · exact ⟨2, _, rfl, hvj⟩
    -- Step 1: `p := pos (Sum.inr (.sub (k'+1) m w))` lies in `triInt (tri iStar)`!
    let p := pos (Sum.inr (.sub (k' + 1) m w))
    have hp_in_star : p ∈ triInt (triPos posTop iStar).1 (triPos posTop iStar).2.1 (triPos posTop iStar).2.2 := by
      obtain ⟨b, vb, hbeq, hvb_out⟩ := hcorner_out iStar hm
      have hb_not : embSub (k' + 1) m (Sum.inl b) ≠ embTop (k' + 1) (triVerts iStar).1 ∧
                    embSub (k' + 1) m (Sum.inl b) ≠ embTop (k' + 1) (triVerts iStar).2.1 ∧
                    embSub (k' + 1) m (Sum.inl b) ≠ embTop (k' + 1) (triVerts iStar).2.2 := by
        rw [hbeq]
        have hf := (inTri_false_iff iStar vb).mp hvb_out
        exact ⟨fun h => hf.1 (embTop_injective _ h),
               fun h => hf.2.1 (embTop_injective _ h),
               fun h => hf.2.2 (embTop_injective _ h)⟩
      have hiff := innerReach_sub_same_side hdraw m iStar hb_not w (innerReach_all k' w b)
      rw [hiff, hbeq]
      exact hStar vb hvb_out
    -- Step 2: By `t1_cover_triInt`, `p ∈ triClosed (tri j)` for some `j ≠ iStar`
    have havoid_p : ∀ v : Fin 10, posTop v ≠ p := by
      intro v heq
      have h := hdraw.1 heq
      unfold embTop at h; split_ifs at h <;> simp at h
    obtain ⟨j, hj_ne, hp_cl_j⟩ := t1_cover_triInt hdrawTop hStar hp_in_star havoid_p
    -- Since `p` is a vertex of `TGraph (k'+2)` not in `triVerts j`, `p ∉ triBd (tri j)`, so `p ∈ triInt (tri j)`!
    have hp_int_j : p ∈ triInt (triPos posTop j).1 (triPos posTop j).2.1 (triPos posTop j).2.2 := by
      have hadj_j := t1_tri_adj j
      have h1 : (TGraph (k' + 2)).Adj (embTop (k' + 1) (triVerts j).1) (embTop (k' + 1) (triVerts j).2.1) :=
        Or.inl ⟨_, _, hadj_j.1, rfl, rfl⟩
      have h2 : (TGraph (k' + 2)).Adj (embTop (k' + 1) (triVerts j).2.1) (embTop (k' + 1) (triVerts j).2.2) :=
        Or.inl ⟨_, _, hadj_j.2.1, rfl, rfl⟩
      have h3 : (TGraph (k' + 2)).Adj (embTop (k' + 1) (triVerts j).2.2) (embTop (k' + 1) (triVerts j).1) :=
        Or.inl ⟨_, _, hadj_j.2.2, rfl, rfl⟩
      have hd_j := tri_det_ne_zero hdraw h1 h2 h3
      have hnot_bd := vertex_not_mem_triBd hdraw h1 h2 h3
        (w := Sum.inr (.sub (k' + 1) m w))
        ⟨fun h => by unfold embTop at h; split_ifs at h <;> simp at h,
         fun h => by unfold embTop at h; split_ifs at h <;> simp at h,
         fun h => by unfold embTop at h; split_ifs at h <;> simp at h⟩
      dsimp only [triPos, posTop, Function.comp_apply] at hp_cl_j ⊢
      rw [triClosed_eq_triInt_union_triBd hd_j] at hp_cl_j
      exact hp_cl_j.resolve_right hnot_bd
    -- Step 3: If `j ≠ markedIdx m`, walking to a corner of `markedIdx m` outside `j` contradicts `isNormalTri posTop j`!
    by_cases hjm : markedIdx m = j
    · subst hjm; exact hp_int_j
    · exfalso
      obtain ⟨b, vb, hbeq, hvb_out⟩ := hcorner_out j hjm
      have hb_not : embSub (k' + 1) m (Sum.inl b) ≠ embTop (k' + 1) (triVerts j).1 ∧
                    embSub (k' + 1) m (Sum.inl b) ≠ embTop (k' + 1) (triVerts j).2.1 ∧
                    embSub (k' + 1) m (Sum.inl b) ≠ embTop (k' + 1) (triVerts j).2.2 := by
        rw [hbeq]
        have hf := (inTri_false_iff j vb).mp hvb_out
        exact ⟨fun h => hf.1 (embTop_injective _ h),
               fun h => hf.2.1 (embTop_injective _ h),
               fun h => hf.2.2 (embTop_injective _ h)⟩
      have hiff := innerReach_sub_same_side hdraw m j hb_not w (innerReach_all k' w b)
      have hvb_in : posTop vb ∈ triInt (triPos posTop j).1 (triPos posTop j).2.1 (triPos posTop j).2.2 := by
        simpa [posTop, hbeq] using hiff.mp hp_int_j
      exact hnorm j hj_ne vb hvb_out (triInt_subset_triClosed _ _ _ hvb_in)

/-! #### 6.1 Counting zeros on `{y = 0}` and the principal induction -/

noncomputable def countZeroInner (k : ℕ) (pos : Vert k → Pt) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : InnerVert k => (pos (Sum.inr w)).2 = 0)).card

noncomputable def countZero (k : ℕ) (pos : Vert k → Pt) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Vert k => (pos v).2 = 0)).card

lemma zero_in_triInt_implies_eps_cross {a b c p : Pt} (hd : det a b c ≠ 0)
    (hp : p ∈ triInt a b c) (hp0 : p.2 = 0)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_a : 0 < a.2 → ε < a.2) (hε_b : 0 < b.2 → ε < b.2) (hε_c : 0 < c.2 → ε < c.2) :
    ∃ x : ℝ, (x, ε) ∈ triInt a b c := by
  -- From bary_coords at p (y = 0), at least one vertex has y > 0 (hence > ε) and at least one has y < 0 (hence < ε)!
  have ⟨hsum, _, hy⟩ := bary_coords (a := a) (b := b) (c := c) (p := p) hd
  rw [hp0] at hy
  have hpos_l : 0 < det b c p / det a b c ∧ 0 < det c a p / det a b c ∧ 0 < det a b p / det a b c := by
    rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hdp : 0 < det a b c := by linarith [det_sum a b c p]
      exact ⟨div_pos h2 hdp, div_pos h3 hdp, div_pos h1 hdp⟩
    · have hdn : det a b c < 0 := by linarith [det_sum a b c p]
      exact ⟨div_pos_of_neg_of_neg h2 hdn, div_pos_of_neg_of_neg h3 hdn, div_pos_of_neg_of_neg h1 hdn⟩
  have hex_pos : 0 < a.2 ∨ 0 < b.2 ∨ 0 < c.2 := by
    by_contra h; push_neg at h
    have ha0 : a.2 = 0 := by nlinarith [hpos_l.1, hpos_l.2.1, hpos_l.2.2, hy, h.1, h.2.1, h.2.2]
    have hb0 : b.2 = 0 := by nlinarith [hpos_l.1, hpos_l.2.1, hpos_l.2.2, hy, h.1, h.2.1, h.2.2]
    have hc0 : c.2 = 0 := by nlinarith [hpos_l.1, hpos_l.2.1, hpos_l.2.2, hy, h.1, h.2.1, h.2.2]
    exact hd (by simp [det, ha0, hb0, hc0])
  have hex_neg : a.2 < 0 ∨ b.2 < 0 ∨ c.2 < 0 := by
    by_contra h; push_neg at h
    have ha0 : a.2 = 0 := by nlinarith [hpos_l.1, hpos_l.2.1, hpos_l.2.2, hy, h.1, h.2.1, h.2.2]
    have hb0 : b.2 = 0 := by nlinarith [hpos_l.1, hpos_l.2.1, hpos_l.2.2, hy, h.1, h.2.1, h.2.2]
    have hc0 : c.2 = 0 := by nlinarith [hpos_l.1, hpos_l.2.1, hpos_l.2.2, hy, h.1, h.2.1, h.2.2]
    exact hd (by simp [det, ha0, hb0, hc0])
  -- Since a.2, b.2, c.2 are not all < ε (one > ε) and not all > ε (one < 0 < ε), and none equals ε:
  have hne_a : a.2 ≠ ε := fun h => by linarith [hε_a (h ▸ hε_pos)]
  have hne_b : b.2 ≠ ε := fun h => by linarith [hε_b (h ▸ hε_pos)]
  have hne_c : c.2 ≠ ε := fun h => by linarith [hε_c (h ▸ hε_pos)]
  have hgt_ε : ε < a.2 ∨ ε < b.2 ∨ ε < c.2 := by
    rcases hex_pos with h | h | h
    · exact Or.inl (hε_a h)
    · exact Or.inr (Or.inl (hε_b h))
    · exact Or.inr (Or.inr (hε_c h))
  have hlt_ε : a.2 < ε ∨ b.2 < ε ∨ c.2 < ε := by
    rcases hex_neg with h | h | h
    · exact Or.inl (h.trans hε_pos)
    · exact Or.inr (Or.inl (h.trans hε_pos))
    · exact Or.inr (Or.inr (h.trans hε_pos))
  -- Build a point (x, ε) ∈ triInt a b c directly via tri_horiz_section!
  have mk : ∀ (p0 p1 p2 : Pt), det p0 p1 p2 ≠ 0 →
      triInt p0 p1 p2 = triInt a b c →
      edgeCrosses ε p0 p1 → edgeCrosses ε p0 p2 →
      ∃ x : ℝ, (x, ε) ∈ triInt a b c := by
    intro p0 p1 p2 hd' htri hc1 hc2
    have hsec := tri_horiz_section hd' hc1 hc2
    let xm := (min (crossX ε p0 p1) (crossX ε p0 p2) + max (crossX ε p0 p1) (crossX ε p0 p2)) / 2
    have hlt : min (crossX ε p0 p1) (crossX ε p0 p2) < max (crossX ε p0 p1) (crossX ε p0 p2) := by
      rcases lt_or_gt_of_ne hsec.1 with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    exact ⟨xm, htri ▸ (hsec.2.1 xm).mpr ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩⟩
  rcases lt_or_gt_of_ne hne_a with ha | ha <;>
  rcases lt_or_gt_of_ne hne_b with hb | hb <;>
  rcases lt_or_gt_of_ne hne_c with hc | hc
  · rcases hgt_ε with h | h | h <;> linarith
  · exact mk c a b (by rw [det_cyc, det_cyc]; exact hd) (by rw [triInt_cyc, triInt_cyc])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mk b c a (by rw [det_cyc]; exact hd) (triInt_cyc _ _ _)
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mk a b c hd rfl (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mk a b c hd rfl (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mk b c a (by rw [det_cyc]; exact hd) (triInt_cyc _ _ _)
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · exact mk c a b (by rw [det_cyc, det_cyc]; exact hd) (by rw [triInt_cyc, triInt_cyc])
      (by dsimp [edgeCrosses]; nlinarith) (by dsimp [edgeCrosses]; nlinarith)
  · rcases hlt_ε with h | h | h <;> linarith

/-- Normal induction: for any plane drawing of `TGraph k` with all `InnerVert k` inside
`triInt (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)`, and any `ε > 0` below all positive vertex y-coords:
`countZeroInner k pos ≤ 1000 * (871/100)^k`, and `≤ 900 * (871/100)^k` when `{y = ε}` does not
cross the top edge `(1, 2)`. -/
lemma normal_zero_bound : ∀ (k : ℕ) (pos : Vert k → Pt),
    IsPlaneDrawingG (TGraph k) pos →
    (∀ w : InnerVert k, pos (Sum.inr w) ∈ triInt (pos (Sum.inl 0)) (pos (Sum.inl 1)) (pos (Sum.inl 2))) →
    ∀ (ε : ℝ), 0 < ε → (∀ v : Vert k, 0 < (pos v).2 → ε < (pos v).2) →
    (countZeroInner k pos : ℝ) ≤
      (if edgeCrosses ε (pos (Sum.inl 1)) (pos (Sum.inl 2)) then 1000 else 900) * (871 / 100 : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro pos _ _ ε _ _
    have h0 : countZeroInner 0 pos = 0 := by
      classical
      simp only [countZeroInner]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w; exact nomatch w
    rw [h0]; simp; split_ifs <;> norm_num
  | succ k ih =>
    intro pos hdraw hnorm ε hε_pos hε_lt
    classical
    by_cases hcz : countZeroInner (k + 1) pos = 0
    · rw [hcz]; simp only [Nat.cast_zero]
      split_ifs <;> positivity
    -- There exists an inner vertex `w0` with `y = 0`, so `{y = ε}` meets `triInt (tri 15)`!
    have hex0 : ∃ w0 : InnerVert (k + 1), (pos (Sum.inr w0)).2 = 0 := by
      have hne : (Finset.univ.filter (fun w : InnerVert (k + 1) => (pos (Sum.inr w)).2 = 0)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hcz)
      rcases hne with ⟨w0, hw0⟩
      exact ⟨w0, (Finset.mem_filter.mp hw0).2⟩
    rcases hex0 with ⟨w0, hw0_y⟩
    let posTop : Fin 10 → Pt := pos ∘ embTop k
    have hdrawTop : IsPlaneDrawingG t1Graph posTop := isPlaneDrawing_embTop hdraw
    have hStar15 : isOuterTri posTop 15 := by
      intro v hv
      have hv_ge : 3 ≤ v.val := by
        simp only [inTri, triVerts, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
        rcases v with ⟨vv, hvv⟩
        by_contra hlt; push_neg at hlt
        interval_cases vv
        · exact hv.1.1 rfl
        · exact hv.1.2 rfl
        · exact hv.2 rfl
      have hnv : ¬ v.val < 3 := by omega
      have hemb : embTop k v = Sum.inr (.top k ⟨v.val - 3, by omega⟩) := by simp [embTop, hnv]
      have h0 : posTop (triVerts 15).1 = pos (Sum.inl 0) := rfl
      have h1 : posTop (triVerts 15).2.1 = pos (Sum.inl 1) := rfl
      have h2 : posTop (triVerts 15).2.2 = pos (Sum.inl 2) := rfl
      dsimp only [triPos]
      rw [h0, h1, h2]
      dsimp only [posTop, Function.comp_apply]
      rw [hemb]
      exact hnorm _
    have havoid : ∀ v : Fin 10, (posTop v).2 ≠ ε := by
      intro v heq
      have hlt := hε_lt (embTop k v) (by dsimp only [posTop, Function.comp_apply] at heq; linarith)
      dsimp only [posTop, Function.comp_apply] at heq
      linarith
    have hd15 : det (pos (Sum.inl 0)) (pos (Sum.inl 1)) (pos (Sum.inl 2)) ≠ 0 := by
      have hadj15 := t1_tri_adj 15
      exact tri_det_ne_zero hdrawTop hadj15.1 hadj15.2.1 hadj15.2.2
    have hcross15 : ∃ x : ℝ, (x, ε) ∈ triInt (triPos posTop 15).1 (triPos posTop 15).2.1 (triPos posTop 15).2.2 :=
      zero_in_triInt_implies_eps_cross hd15 (hnorm w0) hw0_y hε_pos
        (hε_lt (Sum.inl 0)) (hε_lt (Sum.inl 1)) (hε_lt (Sum.inl 2))
    obtain ⟨Sstar⟩ := tri_exists_slice hdrawTop havoid 15 hcross15
    obtain ⟨walk, hnd, hne15, hch, hhd, hlast, _, hcomp, hwt⟩ :=
      t1_horiz_walk hdrawTop hStar15 havoid Sstar
    -- Define `f : Fin 16 → ℝ` = countZeroInner of the child copy if marked, else 0
    let f : Fin 16 → ℝ := fun i =>
      if h : ∃ m : Fin 9, markedIdx m = i then (countZeroInner k (pos ∘ embSub k h.choose) : ℝ) else 0
    have hf_marked : ∀ m : Fin 9, f (markedIdx m) = (countZeroInner k (pos ∘ embSub k m) : ℝ) := by
      intro m
      dsimp only [f]
      have hex : ∃ m' : Fin 9, markedIdx m' = markedIdx m := ⟨m, rfl⟩
      rw [dif_pos hex]
      have heq : hex.choose = m := markedIdx_inj hex.choose_spec
      rw [heq]
    have hf0 : ∀ j : Fin 16, 0 ≤ f j := by
      intro j; dsimp only [f]; split_ifs <;> positivity
    have hfunm : ∀ j : Fin 16, isMarked j = false → f j = 0 := by
      intro j hj; dsimp only [f]
      split_ifs with hex
      · exfalso; rcases hex with ⟨m, rfl⟩
        have ht : isMarked (markedIdx m) = true := (isMarked_iff_exists _).mpr ⟨m, rfl⟩
        exact Bool.false_ne_true (hj.symm.trans ht)
      · rfl
    have hf_bound : ∀ m : Fin 9, f (markedIdx m) ≤
        if edgeCrosses ε (posTop (triVerts (markedIdx m)).2.1) (posTop (triVerts (markedIdx m)).2.2)
        then 10 * (100 * (871 / 100 : ℝ) ^ k) else 9 * (100 * (871 / 100 : ℝ) ^ k) := by
      intro m
      rw [hf_marked m]
      have hm_ne15 : markedIdx m ≠ 15 := Fin.ne_of_lt (marked_lt_15 m)
      have hsub_norm : ∀ w : InnerVert k, (pos ∘ embSub k m) (Sum.inr w) ∈
          triInt ((pos ∘ embSub k m) (Sum.inl 0)) ((pos ∘ embSub k m) (Sum.inl 1)) ((pos ∘ embSub k m) (Sum.inl 2)) :=
        fun w => sub_stays_inside_normal hdraw hStar15 hm_ne15 w
      have hih := ih (pos ∘ embSub k m) (isPlaneDrawing_embSub hdraw m) hsub_norm ε hε_pos
        (fun v hv => hε_lt (embSub k m v) hv)
      have htop_eq1 : (pos ∘ embSub k m) (Sum.inl 1) = posTop (triVerts (markedIdx m)).2.1 := rfl
      have htop_eq2 : (pos ∘ embSub k m) (Sum.inl 2) = posTop (triVerts (markedIdx m)).2.2 := rfl
      rw [htop_eq1, htop_eq2] at hih
      split_ifs at hih ⊢ <;> linarith
    -- Every `m` with `f (markedIdx m) > 0` has `markedIdx m ∈ walk`!
    have hmem_walk : ∀ m : Fin 9, 0 < countZeroInner k (pos ∘ embSub k m) → markedIdx m ∈ walk := by
      intro m hpos
      have hne' : (Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).Nonempty :=
        Finset.card_pos.mp hpos
      rcases hne' with ⟨w', hw'⟩
      have hw'_y : (pos (Sum.inr (.sub k m w'))).2 = 0 := (Finset.mem_filter.mp hw').2
      have hm_ne15 : markedIdx m ≠ 15 := Fin.ne_of_lt (marked_lt_15 m)
      have hw'_in := sub_stays_inside_normal hdraw hStar15 hm_ne15 w'
      have hadj_m := t1_tri_adj (markedIdx m)
      have hdm := tri_det_ne_zero hdrawTop hadj_m.1 hadj_m.2.1 hadj_m.2.2
      have hcross_m := zero_in_triInt_implies_eps_cross hdm hw'_in hw'_y hε_pos
        (hε_lt (embTop k _)) (hε_lt (embTop k _)) (hε_lt (embTop k _))
      exact hcomp (markedIdx m) hm_ne15 hcross_m
    -- Bound `countZeroInner (k + 1) pos` by `7 + ∑ m : Fin 9, countZeroInner k (pos ∘ embSub k m)`!
    have hcard_split : (countZeroInner (k + 1) pos : ℝ) ≤
        7 + ∑ m : Fin 9, f (markedIdx m) := by
      have hnat : countZeroInner (k + 1) pos ≤ 7 + ∑ m : Fin 9, countZeroInner k (pos ∘ embSub k m) := by
        dsimp only [countZeroInner]
        let S := Finset.univ.filter (fun w : InnerVert (k + 1) => (pos (Sum.inr w)).2 = 0)
        let S_top : Finset (InnerVert (k + 1)) := Finset.univ.image (fun v : Fin 7 => InnerVert.top k v)
        let S_sub : Fin 9 → Finset (InnerVert (k + 1)) := fun m =>
          (Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).image (InnerVert.sub k m)
        have hsub : S ⊆ S_top ∪ Finset.univ.biUnion S_sub := by
          intro w hw
          cases w with
          | top _ v =>
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
          | sub _ m w' =>
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨m, Finset.mem_univ _, Finset.mem_image.mpr ⟨w', ?_, rfl⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
        calc S.card ≤ (S_top ∪ Finset.univ.biUnion S_sub).card := Finset.card_le_card hsub
          _ ≤ S_top.card + (Finset.univ.biUnion S_sub).card := Finset.card_union_le _ _
          _ ≤ 7 + ∑ m : Fin 9, (S_sub m).card := by
            gcongr
            · exact (Finset.card_image_le).trans (by simp)
            · exact Finset.card_biUnion_le
          _ ≤ 7 + ∑ m : Fin 9, (Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).card := by
            gcongr with m
            exact Finset.card_image_le
      have hcast : (countZeroInner (k + 1) pos : ℝ) ≤ (7 : ℝ) + ∑ m : Fin 9, (countZeroInner k (pos ∘ embSub k m) : ℝ) := by
        exact_mod_cast hnat
      simpa only [hf_marked] using hcast
    -- Bound `∑ m : Fin 9, f (markedIdx m) ≤ (walk.map f).sum`!
    have hsum_le_walk : ∑ m : Fin 9, f (markedIdx m) ≤ (walk.map f).sum := by
      have hsub_fin : (Finset.univ.filter (fun m : Fin 9 => 0 < countZeroInner k (pos ∘ embSub k m))).image markedIdx ⊆ walk.toFinset := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
        exact List.mem_toFinset.mpr (hmem_walk m (Finset.mem_filter.mp hm).2)
      calc ∑ m : Fin 9, f (markedIdx m)
          = ∑ m ∈ Finset.univ.filter (fun m : Fin 9 => 0 < countZeroInner k (pos ∘ embSub k m)), f (markedIdx m) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro m _ hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
            rw [hf_marked, hnot, Nat.cast_zero]
        _ = ∑ i ∈ (Finset.univ.filter (fun m : Fin 9 => 0 < countZeroInner k (pos ∘ embSub k m))).image markedIdx, f i := by
            rw [Finset.sum_image (fun a _ b _ h => markedIdx_inj h)]
        _ ≤ ∑ i ∈ walk.toFinset, f i := Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun i _ _ => hf0 i)
        _ = (walk.map f).sum := by
            rw [List.sum_toFinset _ hnd]
    have hwalk_wt := hwt rfl f (100 * (871 / 100 : ℝ) ^ k) (by positivity) hf0 hfunm hf_bound
    -- Identify the endpoints `s = otherTri 15 Sstar.uL Sstar.wL` and `e = otherTri 15 Sstar.uR Sstar.wR` of `walk`!
    have hlt15 : ∀ x ∈ walk, x.val < 15 := fun x hx => by
      have hne := hne15 x hx
      have hlt := x.isLt
      by_contra hge; push_neg at hge
      exact hne (Fin.ext (by omega))
    have hend_in012 : ∀ (u w : Fin 10), u ≠ w → inTri 15 u = true → inTri 15 w = true →
        otherTri 15 u w = 0 ∨ otherTri 15 u w = 1 ∨ otherTri 15 u w = 2 := by
      intro u w huw hu hw
      have hdec : ∀ a b : Fin 10, a ≠ b → inTri 15 a = true → inTri 15 b = true →
          otherTri 15 a b = 0 ∨ otherTri 15 a b = 1 ∨ otherTri 15 a b = 2 := by decide
      exact hdec u w huw hu hw
    have hs_012 := hend_in012 Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in
    have he_012 := hend_in012 Sstar.uR Sstar.wR Sstar.huR_ne Sstar.huR_in Sstar.hwR_in
    have hse_ne : otherTri 15 Sstar.uL Sstar.wL ≠ otherTri 15 Sstar.uR Sstar.wR := by
      intro heq
      -- If same neighbor of 15, then Sstar.xL = Sstar.xR (since the shared edge with 15 is unique)!
      have hsh := otherTri_spec 15 Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in
      have hshR := otherTri_spec 15 Sstar.uR Sstar.wR Sstar.huR_ne Sstar.huR_in Sstar.hwR_in
      have hsame_edge : (Sstar.uL = Sstar.uR ∧ Sstar.wL = Sstar.wR) ∨ (Sstar.uL = Sstar.wR ∧ Sstar.wL = Sstar.uR) := by
        have hdec : ∀ (a1 b1 a2 b2 : Fin 10),
            a1 ≠ b1 → a2 ≠ b2 → inTri 15 a1 = true → inTri 15 b1 = true →
            inTri 15 a2 = true → inTri 15 b2 = true →
            otherTri 15 a1 b1 = otherTri 15 a2 b2 →
            (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by decide
        exact hdec Sstar.uL Sstar.wL Sstar.uR Sstar.wR Sstar.huL_ne Sstar.huR_ne
          Sstar.huL_in Sstar.hwL_in Sstar.huR_in Sstar.hwR_in heq
      have hx_eq : Sstar.xL = Sstar.xR := by
        rw [← Sstar.hxL, ← Sstar.hxR]
        rcases hsame_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact crossX_symm (edgeCrosses_ne_y Sstar.hcrossR)
      linarith [Sstar.hlt]
    have hpow_ge1 : (1 : ℝ) ≤ (871 / 100 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    split_ifs with hgood
    · -- GOOD case: `pathWeight walk ≤ 87` (even for bad endpoints `78 ≤ 87`!)
      have hpw87 : pathWeight walk ≤ 87 := by
        rcases hs_012 with hs | hs | hs <;> rcases he_012 with he | he | he
        · exact absurd (hs.trans he.symm) hse_ne
        · exact tutte_path_bound_good (Or.inl ⟨hs, he⟩) walk hnd hlt15 hhd hlast hch
        · exact tutte_path_bound_good (Or.inr (Or.inr (Or.inl ⟨hs, he⟩))) walk hnd hlt15 hhd hlast hch
        · exact tutte_path_bound_good (Or.inr (Or.inl ⟨hs, he⟩)) walk hnd hlt15 hhd hlast hch
        · exact absurd (hs.trans he.symm) hse_ne
        · exact (tutte_path_bound_bad (Or.inl ⟨hs, he⟩) walk hnd hlt15 hhd hlast hch).trans (by norm_num)
        · exact tutte_path_bound_good (Or.inr (Or.inr (Or.inr ⟨hs, he⟩))) walk hnd hlt15 hhd hlast hch
        · exact (tutte_path_bound_bad (Or.inr ⟨hs, he⟩) walk hnd hlt15 hhd hlast hch).trans (by norm_num)
        · exact absurd (hs.trans he.symm) hse_ne
      have hpwR : (pathWeightAux 15 walk : ℝ) ≤ 87 := by exact_mod_cast hpw87
      calc (countZeroInner (k + 1) pos : ℝ)
          ≤ 7 + ∑ m : Fin 9, f (markedIdx m) := hcard_split
        _ ≤ 7 + (walk.map f).sum := by linarith
        _ ≤ 7 + (pathWeightAux 15 walk : ℝ) * (100 * (871 / 100 : ℝ) ^ k) := by linarith
        _ ≤ 7 + 87 * (100 * (871 / 100 : ℝ) ^ k) := by nlinarith [hpow_ge1]
        _ ≤ 1000 * (871 / 100 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith [hpow_ge1]
    · -- BAD case: neither crossed edge of `tri 15` is `(1, 2)` (whose otherTri is `0`), so `{s, e} = {1, 2}`!
      have hs_ne0 : otherTri 15 Sstar.uL Sstar.wL ≠ 0 := by
        intro h0
        have h12 : (Sstar.uL = 1 ∧ Sstar.wL = 2) ∨ (Sstar.uL = 2 ∧ Sstar.wL = 1) := by
          have hdec : ∀ a b : Fin 10, a ≠ b → inTri 15 a = true → inTri 15 b = true →
              otherTri 15 a b = 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
          exact hdec Sstar.uL Sstar.wL Sstar.huL_ne Sstar.huL_in Sstar.hwL_in h0
        have hc12 : edgeCrosses ε (pos (Sum.inl 1)) (pos (Sum.inl 2)) := by
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hc := Sstar.hcrossL; rw [h1, h2] at hc; exact hc
          · have hc := Sstar.hcrossL; rw [h1, h2] at hc; exact (edgeCrosses_symm ε _ _).mp hc
        exact hgood hc12
      have he_ne0 : otherTri 15 Sstar.uR Sstar.wR ≠ 0 := by
        intro h0
        have h12 : (Sstar.uR = 1 ∧ Sstar.wR = 2) ∨ (Sstar.uR = 2 ∧ Sstar.wR = 1) := by
          have hdec : ∀ a b : Fin 10, a ≠ b → inTri 15 a = true → inTri 15 b = true →
              otherTri 15 a b = 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
          exact hdec Sstar.uR Sstar.wR Sstar.huR_ne Sstar.huR_in Sstar.hwR_in h0
        have hc12 : edgeCrosses ε (pos (Sum.inl 1)) (pos (Sum.inl 2)) := by
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hc := Sstar.hcrossR; rw [h1, h2] at hc; exact hc
          · have hc := Sstar.hcrossR; rw [h1, h2] at hc; exact (edgeCrosses_symm ε _ _).mp hc
        exact hgood hc12
      have hpw78 : pathWeight walk ≤ 78 := by
        rcases hs_012 with hs | hs | hs <;> rcases he_012 with he | he | he
        · exact absurd hs hs_ne0
        · exact absurd hs hs_ne0
        · exact absurd hs hs_ne0
        · exact absurd he he_ne0
        · exact absurd (hs.trans he.symm) hse_ne
        · exact tutte_path_bound_bad (Or.inl ⟨hs, he⟩) walk hnd hlt15 hhd hlast hch
        · exact absurd he he_ne0
        · exact tutte_path_bound_bad (Or.inr ⟨hs, he⟩) walk hnd hlt15 hhd hlast hch
        · exact absurd (hs.trans he.symm) hse_ne
      have hpwR : (pathWeightAux 15 walk : ℝ) ≤ 78 := by exact_mod_cast hpw78
      calc (countZeroInner (k + 1) pos : ℝ)
          ≤ 7 + ∑ m : Fin 9, f (markedIdx m) := hcard_split
        _ ≤ 7 + (walk.map f).sum := by linarith
        _ ≤ 7 + (pathWeightAux 15 walk : ℝ) * (100 * (871 / 100 : ℝ) ^ k) := by linarith
        _ ≤ 7 + 78 * (100 * (871 / 100 : ℝ) ^ k) := by nlinarith [hpow_ge1]
        _ ≤ 900 * (871 / 100 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith [hpow_ge1]

/-- General bound: in ANY plane straight-line drawing of `TGraph k`, at most `2000 * (871/100)^k`
vertices can lie on the x-axis `{y = 0}`. -/
lemma general_zero_bound : ∀ (k : ℕ) (pos : Vert k → Pt),
    IsPlaneDrawingG (TGraph k) pos →
    (countZero k pos : ℝ) ≤ 2000 * (871 / 100 : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro pos _
    classical
    have hle : countZero 0 pos ≤ Fintype.card (Vert 0) := Finset.card_filter_le _ _
    have hc : Fintype.card (Vert 0) = 3 := by have := card_vert_formula 0; omega
    have h3 : (countZero 0 pos : ℝ) ≤ 3 := by exact_mod_cast (hle.trans hc.le)
    simp only [pow_zero, mul_one]; linarith
  | succ k ih =>
    intro pos hdraw
    classical
    -- Existence of ε > 0 strictly below all positive y-coordinates of vertices of TGraph (k + 1)
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ v : Vert (k + 1), 0 < (pos v).2 → ε < (pos v).2 := by
      let P := Finset.univ.filter (fun v : Vert (k + 1) => 0 < (pos v).2)
      by_cases hP : P.Nonempty
      · obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image P (fun v => (pos v).2) hP
        have hpos0 : 0 < (pos v0).2 := (Finset.mem_filter.mp hv0).2
        refine ⟨(pos v0).2 / 2, by linarith, fun v hv => ?_⟩
        have hle := hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hP
        refine ⟨1, zero_lt_one, fun v hv => ?_⟩
        exfalso
        have hmem : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hP] at hmem; exact Finset.notMem_empty v hmem
    rcases hε_ex with ⟨ε, hε_pos, hε_lt⟩
    obtain ⟨iStar, hStar⟩ := t1_exists_outer_tri (isPlaneDrawing_embTop hdraw)
    -- Split `countZero (k + 1) pos` into `embTop k` (≤ 10) + `∑ m : Fin 9, countZeroInner k (pos ∘ embSub k m)`
    have hsplit : countZero (k + 1) pos ≤ 10 + ∑ m : Fin 9, countZeroInner k (pos ∘ embSub k m) := by
      dsimp only [countZero, countZeroInner]
      let S := Finset.univ.filter (fun v : Vert (k + 1) => (pos v).2 = 0)
      let S_top : Finset (Vert (k + 1)) := Finset.univ.image (embTop k)
      let S_sub : Fin 9 → Finset (Vert (k + 1)) := fun m =>
        (Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).image
          (fun w => Sum.inr (.sub k m w))
      have hsub : S ⊆ S_top ∪ Finset.univ.biUnion S_sub := by
        intro v hv
        rcases v with ⟨j, hj⟩ | w
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, by simp [embTop, hj]⟩)
        · cases w with
          | top _ u =>
            apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨⟨u.val + 3, by omega⟩, Finset.mem_univ _, ?_⟩
            have hnot : ¬ (u.val + 3 < 3) := by omega
            simp [embTop, hnot]
          | sub _ m w' =>
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨m, Finset.mem_univ _, Finset.mem_image.mpr ⟨w', ?_, rfl⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      calc S.card ≤ (S_top ∪ Finset.univ.biUnion S_sub).card := Finset.card_le_card hsub
        _ ≤ S_top.card + (Finset.univ.biUnion S_sub).card := Finset.card_union_le _ _
        _ ≤ 10 + ∑ m : Fin 9, (S_sub m).card := by
          gcongr
          · exact (Finset.card_image_le).trans (by simp)
          · exact Finset.card_biUnion_le
        _ ≤ 10 + ∑ m : Fin 9, (Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).card := by
          gcongr with m
          exact Finset.card_image_le
    -- Bound each `m : Fin 9` term: if `markedIdx m ≠ iStar` then `≤ 1000 * r^k`, else `≤ 2000 * r^k`!
    have hm_normal_le : ∀ m : Fin 9, markedIdx m ≠ iStar →
        (countZeroInner k (pos ∘ embSub k m) : ℝ) ≤ 1000 * (871 / 100 : ℝ) ^ k := by
      intro m hm
      have hsub_norm : ∀ w : InnerVert k, (pos ∘ embSub k m) (Sum.inr w) ∈
          triInt ((pos ∘ embSub k m) (Sum.inl 0)) ((pos ∘ embSub k m) (Sum.inl 1)) ((pos ∘ embSub k m) (Sum.inl 2)) :=
        fun w => sub_stays_inside_normal hdraw hStar hm w
      have hnb := normal_zero_bound k (pos ∘ embSub k m) (isPlaneDrawing_embSub hdraw m) hsub_norm
        ε hε_pos (fun v hv => hε_lt (embSub k m v) hv)
      split_ifs at hnb
      · exact hnb
      · linarith [show (0 : ℝ) ≤ (871 / 100 : ℝ) ^ k by positivity]
    have hm_any_le : ∀ m : Fin 9,
        (countZeroInner k (pos ∘ embSub k m) : ℝ) ≤ 2000 * (871 / 100 : ℝ) ^ k := by
      intro m
      have hle_tot : countZeroInner k (pos ∘ embSub k m) ≤ countZero k (pos ∘ embSub k m) := by
        dsimp only [countZeroInner, countZero]
        have hsub : (Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).image Sum.inr ⊆
            Finset.univ.filter (fun v : Vert k => ((pos ∘ embSub k m) v).2 = 0) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
        calc _ = ((Finset.univ.filter (fun w : InnerVert k => ((pos ∘ embSub k m) (Sum.inr w)).2 = 0)).image Sum.inr).card :=
              (Finset.card_image_of_injective _ Sum.inr_injective).symm
          _ ≤ _ := Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hle_tot).trans (ih (pos ∘ embSub k m) (isPlaneDrawing_embSub hdraw m))
    have hsum_le : ∑ m : Fin 9, (countZeroInner k (pos ∘ embSub k m) : ℝ) ≤ 10000 * (871 / 100 : ℝ) ^ k := by
      by_cases hex : ∃ m0 : Fin 9, markedIdx m0 = iStar
      · rcases hex with ⟨m0, hm0⟩
        have hsplit_m : ∑ m : Fin 9, (countZeroInner k (pos ∘ embSub k m) : ℝ) =
            (countZeroInner k (pos ∘ embSub k m0) : ℝ) +
            ∑ m ∈ Finset.univ.erase m0, (countZeroInner k (pos ∘ embSub k m) : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
        rw [hsplit_m]
        have hrest : ∑ m ∈ Finset.univ.erase m0, (countZeroInner k (pos ∘ embSub k m) : ℝ) ≤
            ∑ _m ∈ Finset.univ.erase m0, (1000 * (871 / 100 : ℝ) ^ k) := by
          apply Finset.sum_le_sum
          intro m hm
          have hne : m ≠ m0 := (Finset.mem_erase.mp hm).1
          exact hm_normal_le m (fun h => hne (markedIdx_inj (h.trans hm0.symm)))
        have hcard_er : (Finset.univ.erase m0 : Finset (Fin 9)).card = 8 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ m0)]; simp
        rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hrest
        linarith [hm_any_le m0]
      · push_neg at hex
        calc ∑ m : Fin 9, (countZeroInner k (pos ∘ embSub k m) : ℝ)
            ≤ ∑ _m : Fin 9, (1000 * (871 / 100 : ℝ) ^ k) := Finset.sum_le_sum (fun m _ => hm_normal_le m (hex m))
          _ = 9000 * (871 / 100 : ℝ) ^ k := by simp; ring
          _ ≤ 10000 * (871 / 100 : ℝ) ^ k := by nlinarith [show (0 : ℝ) ≤ (871 / 100 : ℝ) ^ k by positivity]
    have hpow_ge1 : (1 : ℝ) ≤ (871 / 100 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hsplitR : (countZero (k + 1) pos : ℝ) ≤ 10 + ∑ m : Fin 9, (countZeroInner k (pos ∘ embSub k m) : ℝ) := by
      exact_mod_cast hsplit
    calc (countZero (k + 1) pos : ℝ)
        ≤ 10 + 10000 * (871 / 100 : ℝ) ^ k := by linarith
      _ ≤ 2000 * (871 / 100 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith [hpow_ge1]

/-! #### 6.2 Final theorem: `freeSetExponent < Real.log 22 / Real.log 23` -/

lemma hasFreeSetExponent_zero : HasFreeSetExponent 0 := by
  refine ⟨1, zero_lt_one, fun n hn G ⟨pos0, hdraw0⟩ => ?_⟩
  let u0 : Fin n := ⟨0, by omega⟩
  refine ⟨{u0}, ?_, by simp⟩
  refine ⟨fun _ => u0, fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; simp at hi hj; omega),
    fun _ => Finset.mem_singleton_self u0, ?_⟩
  intro x _ y
  let i0 : Fin ({u0} : Finset (Fin n)).card := ⟨0, by simp⟩
  let shift : Pt := ((x i0, y i0).1 - (pos0 u0).1, (x i0, y i0).2 - (pos0 u0).2)
  let pos : Fin n → Pt := fun w => (pos0 w + shift)
  have hshift_comb : ∀ (p q : Pt) (r s : ℝ), r + s = 1 →
      (r • p + s • q) + shift = r • (p + shift) + s • (q + shift) := by
    intro p q r s hrs
    have hs : s = 1 - r := by linarith
    subst hs; ext <;> simp [Prod.smul_def] <;> ring
  have hshift_img : ∀ p q : Pt, (fun z => z + shift) '' openSegment ℝ p q = openSegment ℝ (p + shift) (q + shift) := by
    intro p q; ext z; constructor
    · rintro ⟨w, ⟨r, s, hr, hs, hrs, rfl⟩, rfl⟩
      exact ⟨r, s, hr, hs, hrs, (hshift_comb p q r s hrs).symm⟩
    · rintro ⟨r, s, hr, hs, hrs, rfl⟩
      exact ⟨r • p + s • q, ⟨r, s, hr, hs, hrs, rfl⟩, hshift_comb p q r s hrs⟩
  refine ⟨pos, ⟨?_, ?_, ?_⟩, fun i => ?_⟩
  · intro a b hab; exact hdraw0.1 (add_right_cancel hab)
  · intro u v huv w hw
    dsimp only [pos] at hw
    rw [← hshift_img] at hw
    rcases hw with ⟨z, hz, hzeq⟩
    exact hdraw0.2.1 u v huv w (add_right_cancel hzeq ▸ hz)
  · intro u v a b huv hab hne
    dsimp only [pos]
    rw [← hshift_img, ← hshift_img]
    exact Set.disjoint_image_of_injective (add_left_injective shift) (hdraw0.2.2 u v a b huv hab hne)
  · have hi : i = i0 := Fin.ext (by have hi := i.isLt; simp [i0] at hi ⊢; omega)
    subst hi
    ext <;> simp [pos, shift]

lemma hasFreeSetExponent_le_bound {β : ℝ} (hβ : HasFreeSetExponent β) :
    β ≤ Real.log (871 / 100 : ℝ) / Real.log 9 := by
  by_contra hgt
  push_neg at hgt
  rcases hβ with ⟨c, hc, hbound⟩
  have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (871 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := lt_trans (div_pos hlog_pos hl9) hgt
  have h9β_gt : (871 / 100 : ℝ) < (9 : ℝ) ^ β := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]
    have hmul : Real.log (871 / 100 : ℝ) < Real.log 9 * β := by
      have := (div_lt_iff₀ hl9).mp hgt; linarith
    calc (871 / 100 : ℝ) = Real.exp (Real.log (871 / 100 : ℝ)) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (Real.log 9 * β) := Real.exp_lt_exp.mpr hmul
  let r : ℝ := (9 : ℝ) ^ β / (871 / 100 : ℝ)
  have hr_gt1 : 1 < r := (one_lt_div (by norm_num)).mpr h9β_gt
  let C : ℝ := 2000 / (c * (7 / 8 : ℝ) ^ β)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C < r ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (r - 1))
    refine ⟨k, ?_⟩
    have hbern : 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) k
      simpa using h
    have hmul : C < (k : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith)).mp hk
    linarith
  -- Apply `hbound` to `TGraphFin k`
  let n := Fintype.card (Vert k)
  have hn1 : 1 ≤ n := by have := card_vert_formula k; omega
  obtain ⟨S, hfree, hcard⟩ := hbound n hn1 (TGraphFin k) (TGraphFin_isPlanar k)
  rcases hfree with ⟨v, hv_inj, _, hv_draw⟩
  obtain ⟨posFin, hdrawFin, hpos_v⟩ := hv_draw (fun i => (i.val : ℝ))
    (fun i j hij => Nat.cast_lt.mpr hij) (fun _ => 0)
  -- Pull back `posFin` to `TGraph k`
  let pos : Vert k → Pt := fun u => posFin (vertEquiv k u)
  have hdraw : IsPlaneDrawingG (TGraph k) pos := by
    refine ⟨hdrawFin.1.comp (vertEquiv k).injective, ?_, ?_⟩
    · intro u w huw z
      have huw' : (TGraphFin k).Adj (vertEquiv k u) (vertEquiv k w) := by
        simpa [TGraphFin] using huw
      exact hdrawFin.2.1 _ _ huw' (vertEquiv k z)
    · intro u w a b huw hab hne
      have huw' : (TGraphFin k).Adj (vertEquiv k u) (vertEquiv k w) := by simpa [TGraphFin] using huw
      have hab' : (TGraphFin k).Adj (vertEquiv k a) (vertEquiv k b) := by simpa [TGraphFin] using hab
      have hne' : s(vertEquiv k u, vertEquiv k w) ≠ s(vertEquiv k a, vertEquiv k b) := by
        intro h; apply hne
        have := congrArg (Sym2.map (vertEquiv k).symm) h
        simpa using this
      exact hdrawFin.2.2 _ _ _ _ huw' hab' hne'
  -- `S.card ≤ countZero k pos`
  have hS_le_zero : S.card ≤ countZero k pos := by
    classical
    dsimp only [countZero]
    let img := Finset.univ.image (fun i : Fin S.card => (vertEquiv k).symm (v i))
    have hsub : img ⊆ Finset.univ.filter (fun u : Vert k => (pos u).2 = 0) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [pos, hpos_v i]
    have hcard_img : img.card = S.card := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ (fun a b h => hv_inj ((vertEquiv k).symm.injective h))]
      simp
    exact hcard_img ▸ Finset.card_le_card hsub
  have hS_le_R : (S.card : ℝ) ≤ 2000 * (871 / 100 : ℝ) ^ k :=
    (Nat.cast_le.mpr hS_le_zero).trans (general_zero_bound k pos hdraw)
  -- Lower bound `(n : ℝ) ≥ (7/8) * 9^k`
  have hn_ge : (7 / 8 : ℝ) * (9 : ℝ) ^ k ≤ (n : ℝ) := by
    have hf : 8 * n = 7 * 9 ^ k + 17 := card_vert_formula k
    have hfR : (8 : ℝ) * (n : ℝ) = 7 * (9 : ℝ) ^ k + 17 := by exact_mod_cast hf
    linarith
  have hpow_le : ((7 / 8 : ℝ) * (9 : ℝ) ^ k) ^ β ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow (by positivity) hn_ge hβ_pos.le
  have hmul_pow : ((7 / 8 : ℝ) * (9 : ℝ) ^ k) ^ β = (7 / 8 : ℝ) ^ β * ((9 : ℝ) ^ β) ^ k := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (9 : ℝ) k,
        ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) β, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
  have hineq : c * (7 / 8 : ℝ) ^ β * ((9 : ℝ) ^ β) ^ k ≤ 2000 * (871 / 100 : ℝ) ^ k := by
    calc c * (7 / 8 : ℝ) ^ β * ((9 : ℝ) ^ β) ^ k
        = c * ((7 / 8 : ℝ) * (9 : ℝ) ^ k) ^ β := by rw [hmul_pow]; ring
      _ ≤ c * (n : ℝ) ^ β := by nlinarith
      _ ≤ (S.card : ℝ) := hcard
      _ ≤ 2000 * (871 / 100 : ℝ) ^ k := hS_le_R
  have hden_pos : 0 < c * (7 / 8 : ℝ) ^ β := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) β)
  have hrk_le : r ^ k ≤ C := by
    dsimp only [r, C]
    rw [div_pow, div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  linarith

theorem final_result :
    (1 / 2 : ℝ) < freeSetExponent ∨ freeSetExponent < Real.log 22 / Real.log 23 := by
  right
  have hle : freeSetExponent ≤ Real.log (871 / 100 : ℝ) / Real.log 9 :=
    csSup_le ⟨0, hasFreeSetExponent_zero⟩ (fun _ h => hasFreeSetExponent_le_bound h)
  exact lt_of_le_of_lt hle exp_lt_bound

end FreeSetProof

theorem OMA.solution : type_of% @OMA.S_e_free_set_exponent.main :=
  FreeSetProof.final_result
