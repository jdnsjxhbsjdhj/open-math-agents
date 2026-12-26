import OMAReductions.R_hippchen_longest_paths_conjecture_R1_H2_R2

-- Sections 1 to 7 adapted from @LocalSymmetry's Hippchen R1.H1 proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/hippchen-longest-paths-conjecture.R1.H1.lean
-- under Apache-2.0. The original uses the universal-vertex method of
-- Gutiérrez and Valqui (2024), Grötschel (1984) and Stewart and Thompson (1995).
-- Changes include the R1.H2.R2 import, namespace and exposure of supporting lemmas,
-- and the size parameter in the dihedral normalisation lemma.

-- This proof adds the circumference correction and packed complementary masks
-- described by @para1lel in public board notes 3097476 and 3098475.
-- We computed the certificates for the 5282 canonical orders independently.
-- The weighted argument and bridge expansion below also adapt @LocalSymmetry.

/-
Put an apex over the graph and close each original path through it. Removing the
seven common vertices and the apex leaves a connected graph. Compress the arcs
between successive common vertices and join private points of the two cycles by
a shortest bridge. The two colours each have total length L, with L ≥ 11.

The fast leaf test uses two complementary cycles covering each coloured edge
once and at least one bridge twice. Their combined length exceeds 2L.

For an internal node, let W be the total weight of a family of checked cycles.
Subtract the weighted family from cC red and cD blue copies, writing b for
the vector of coefficients and δ = cC + cD − W ≥ 0. The dot product of b
with the positive edge lengths is at least δL. Each certificate checks
b ≤ 0 off a set A and ∑ b < 11δ. Thus some edge of A has length at least two.
Connectivity forces another bridge from the interiors of A. The expansion
lemma covers every possible destination of a shortest such bridge, including
the interior of an existing bridge.

Canonicalisation reduces the 40320 orders to 5282. A direct exchange at vertex
one handles 2468 of these. The remaining certificates contain
21948 complementary pairs and 891 weighted nodes, of which 757 branch.
Large subtrees are checked separately and used only after matching states.
All masks, weights and cycles are verified by kernel reduction.
-/

namespace EightCone

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

/-! ## Section 1: Abstract Multigraph States, Farkas Checker, Expansion, and Isomorphisms -/

structure GState where
  nv : Nat
  edges : List (Nat × Nat × Nat)
  rverts : List Nat
  redges : List Nat
  untouched : List Nat
  deriving DecidableEq

def checkWalk (nv : Nat) (edges : List (Nat × Nat × Nat)) (start : Nat) :
    Nat → List Nat → List Nat → Bool
  | cur, [], _ => cur == start
  | cur, eid :: rest, vis =>
    match edges[eid]? with
    | none => false
    | some (a, b, _) =>
      let nxt := if a == cur then b else if b == cur then a else nv
      if nxt < nv && !(cur ∈ vis) && !(eid ∈ rest) then
        checkWalk nv edges start nxt rest (cur :: vis)
      else false

def isValidCycle (nv : Nat) (edges : List (Nat × Nat × Nat)) (start : Nat) (cyc : List Nat) : Bool :=
  start < nv && 3 ≤ cyc.length && checkWalk nv edges start start cyc []

def countEdge (eid : Nat) (cycs : List (Nat × List Nat × Nat)) : Nat :=
  cycs.foldl (fun acc (_, el, w) => if eid ∈ el then acc + w else acc) 0

def step1State (t : Nat) (canon : List Nat) : GState :=
  let K := t + 1
  let dVert (j : Nat) : Nat :=
    if j == 0 then K
    else (List.range t).findIdx (fun idx => canon.getD idx 0 == j) + 1
  let cEdges := (List.range K).map (fun i => (i, (i + 1) % K, 0))
  let dEdges := (List.range K).map (fun j => (dVert j, dVert ((j + 1) % K), 1))
  let edges := cEdges ++ dEdges ++ [(0, K, 2)]
  let rverts := [0, K]
  let untouched := (List.range (t - 1)).map (· + 1) ++ (List.range (t - 1)).map (· + (K + 1))
  let redges := [0, t, K, K + t, 2 * K]
  ⟨K + 1, edges, rverts, redges, untouched⟩

def expandState (st : GState) (isEdge : Bool) (uEid attId : Nat) : GState :=
  let z := st.nv
  let m := st.edges.length
  let (ua, ub, utag) := st.edges.getD uEid (0, 0, 2)
  let e1 := st.edges.set uEid (ua, z, utag)
  let newUntouched := st.untouched.filter (· != uEid)
  if !isEdge then
    ⟨st.nv + 1, e1 ++ [(z, ub, utag), (z, attId, 2)],
      st.rverts ++ [z], st.redges ++ [uEid, m, m + 1], newUntouched⟩
  else
    let y := st.nv + 1
    let (aa, ab, atag) := st.edges.getD attId (0, 0, 2)
    let e2 := e1.set attId (aa, y, atag)
    ⟨st.nv + 2, e2 ++ [(z, ub, utag), (y, ab, atag), (z, y, 2)],
      st.rverts ++ [z, y], st.redges ++ [uEid, m, m + 1, m + 2], newUntouched⟩

def activeExpansions (st : GState) (act : List Nat) : List (Bool × Nat × Nat) :=
  act.flatMap fun u =>
    st.rverts.map (fun v => (false, u, v)) ++
    ((List.range st.edges.length).filter (fun a => !(a ∈ act))).map (fun a => (true, u, a))

def checkIso (st1 st2 : GState) (swapCD : Bool) (vmapInv emapInv : List Nat) : Bool :=
  st1.nv == st2.nv &&
  st1.edges.length == st2.edges.length &&
  vmapInv.length == st2.nv &&
  emapInv.length == st2.edges.length &&
  (List.range st1.nv).all (fun v => v ∈ vmapInv) &&
  (List.range st1.edges.length).all (fun i => i ∈ emapInv) &&
  (List.range st2.edges.length).all (fun j =>
    let (a2, b2, tag2) := st2.edges.getD j (0, 0, 2)
    let i := emapInv.getD j 0
    let (a1, b1, tag1) := st1.edges.getD i (0, 0, 2)
    let va := vmapInv.getD a2 st1.nv
    let vb := vmapInv.getD b2 st1.nv
    let mtag := if swapCD && tag2 < 2 then 1 - tag2 else tag2
    a2 < st2.nv && b2 < st2.nv && a2 != b2 &&
    tag1 == mtag && ((va == a1 && vb == b1) || (va == b1 && vb == a1))) &&
  st2.rverts.all (fun w => w < st2.nv && vmapInv.getD w st1.nv ∈ st1.rverts) &&
  (List.range st2.nv).all (fun w => vmapInv.getD w st1.nv ∉ st1.rverts || w ∈ st2.rverts) &&
  (st2.rverts != []) &&
  st2.untouched.all (fun j => j < st2.edges.length && emapInv.getD j st1.edges.length ∈ st1.untouched) &&
  st2.redges.all (fun j => j < st2.edges.length && emapInv.getD j st1.edges.length ∈ st1.redges) &&
  st2.untouched.all (fun j => j ∉ st2.redges) &&
  (List.range st2.edges.length).all (fun j => j ∈ st2.untouched || j ∈ st2.redges)

/-! ## Section 2: Realization, Cycle Lifting, and Farkas Unsatisfiability -/

structure Realization {V : Type*} (G' : SimpleGraph V) (L : ℕ) (X : Finset V) (st : GState) where
  phi : ℕ → V
  phi_inj : ∀ i < st.nv, ∀ j < st.nv, phi i = phi j → i = j
  edges_wf : ∀ e (he : e < st.edges.length),
    (st.edges[e]).1 < st.nv ∧ (st.edges[e]).2.1 < st.nv ∧ (st.edges[e]).1 ≠ (st.edges[e]).2.1
  epath : (e : ℕ) → (he : e < st.edges.length) →
    G'.Walk (phi (st.edges[e]).1) (phi (st.edges[e]).2.1)
  epath_isPath : ∀ e (he : e < st.edges.length), (epath e he).IsPath
  epath_pos : ∀ e (he : e < st.edges.length), 1 ≤ (epath e he).length
  epath_int : ∀ e (he : e < st.edges.length) z,
    z ∈ (epath e he).support → z ≠ phi (st.edges[e]).1 → z ≠ phi (st.edges[e]).2.1 →
    (∀ i < st.nv, z ≠ phi i) ∧ z ∉ X
  epath_disj : ∀ e₁ (h₁ : e₁ < st.edges.length) e₂ (h₂ : e₂ < st.edges.length), e₁ ≠ e₂ →
    ∀ z, z ∈ (epath e₁ h₁).support → z ≠ phi (st.edges[e₁]).1 → z ≠ phi (st.edges[e₁]).2.1 →
    z ∉ (epath e₂ h₂).support
  sum_C : ∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 0),
    (if h : e < st.edges.length then (epath e h).length else 0) = L
  sum_D : ∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 1),
    (if h : e < st.edges.length then (epath e h).length else 0) = L
  rverts_wf : ∀ v ∈ st.rverts, v < st.nv ∧ phi v ∉ X
  rverts_nonempty : st.rverts ≠ []
  phi_X_or_rv : ∀ i < st.nv, phi i ∈ X ∨ i ∈ st.rverts

def edgeLen {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V} {st : GState}
    (ρ : Realization G' L X st) (e : ℕ) : ℕ :=
  if h : e < st.edges.length then (ρ.epath e h).length else 0

def isIntVert {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V} {st : GState}
    (ρ : Realization G' L X st) (e : ℕ) (he : e < st.edges.length) (z : V) : Prop :=
  z ∈ (ρ.epath e he).support ∧ z ≠ ρ.phi (st.edges[e]).1 ∧ z ≠ ρ.phi (st.edges[e]).2.1

lemma support_tail_append_of_pos {V : Type*} {G' : SimpleGraph V} {u v w : V}
    (p : G'.Walk u v) (q : G'.Walk v w) (hp : 1 ≤ p.length) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  cases p with
  | nil => simp at hp
  | cons h p' =>
    simp [Walk.cons_append, Walk.support_append]

lemma mem_support_tail_isPath_cases {V : Type*} {G' : SimpleGraph V} {u v : V}
    {p : G'.Walk u v} (hp : p.IsPath) {z : V}
    (hz : z ∈ p.support.tail) :
    z ∈ p.support ∧ z ≠ u := by
  have hnodup := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hnodup
  refine ⟨List.mem_of_mem_tail hz, fun hzu => hnodup.1 (hzu ▸ hz)⟩

lemma foldl_add_eq {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

lemma foldl_add_int_eq (l : List Int) (init : Int) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

lemma isPath_copy {V : Type*} {G' : SimpleGraph V} {u v u' v' : V}
    {p : G'.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  subst hu hv; exact hp

lemma isPath_copy_iff {V : Type*} {G' : SimpleGraph V} {u v u' v' : V}
    {p : G'.Walk u v} (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath ↔ p.IsPath := by
  subst hu hv; rfl

lemma checkWalk_cons_true {nv : ℕ} {edges : List (ℕ × ℕ × ℕ)} {start cur eid : ℕ}
    {rest vis : List ℕ} (h : checkWalk nv edges start cur (eid :: rest) vis = true) :
    ∃ a b tag, edges[eid]? = some (a, b, tag) ∧
      (let nxt := if a == cur then b else if b == cur then a else nv
       nxt < nv ∧ cur ∉ vis ∧ eid ∉ rest ∧ checkWalk nv edges start nxt rest (cur :: vis) = true) := by
  unfold checkWalk at h
  cases hget : edges[eid]? with
  | none => rw [hget] at h; cases h
  | some e =>
    rcases e with ⟨a, b, tag⟩
    rw [hget] at h
    dsimp only at h
    refine ⟨a, b, tag, rfl, ?_⟩
    set nxt := if a == cur then b else if b == cur then a else nv
    by_cases hc : (decide (nxt < nv) && !decide (cur ∈ vis) && !decide (eid ∈ rest)) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2, h⟩
    · rw [if_neg hc] at h; cases h

lemma list_range_map_sum_eq_finset (n : ℕ) (f : ℕ → Int) :
    ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · have hins : insert a t.toFinset = t.toFinset := Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)
      rw [hins] at h
      have hle := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem (by simpa using ha)] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

lemma exists_walk_of_checkWalk {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st) (start : ℕ) (hstart : start < st.nv) :
    ∀ (cur : ℕ) (cyc : List ℕ) (vis : List ℕ),
      checkWalk st.nv st.edges start cur cyc vis = true →
      cur < st.nv →
      (vis = [] ∧ cur = start ∨ start ∈ vis) →
      ∃ w : G'.Walk (ρ.phi cur) (ρ.phi start),
        w.length = (cyc.map (edgeLen ρ)).sum ∧
        w.length ≥ cyc.length ∧
        w.support.tail.Nodup ∧
        ∀ z ∈ w.support.tail,
          (∃ e ∈ cyc, ∃ he : e < st.edges.length, isIntVert ρ e he z) ∨
          (∃ v < st.nv, z = ρ.phi v ∧ (v ∉ vis ∨ v = start) ∧
            (cyc ≠ [] → v ≠ cur ∨ cur = start)) := by
  intro cur cyc
  induction cyc generalizing cur with
  | nil =>
    intro vis h _ _
    simp only [checkWalk, beq_iff_eq] at h
    refine ⟨Walk.nil.copy rfl (congrArg ρ.phi h), ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
  | cons eid rest ih =>
    intro vis h hcur hvis
    obtain ⟨a, b, tag, hget, hnxt_lt, _, heid_not, hrest⟩ := checkWalk_cons_true h
    set nxt0 := if a == cur then b else if b == cur then a else st.nv
    have he : eid < st.edges.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hval : st.edges[eid] = (a, b, tag) := by
      rw [List.getElem?_eq_getElem he] at hget
      exact Option.some.inj hget
    have hwf := ρ.edges_wf eid he
    rw [hval] at hwf
    have hstep : ∀ (nxt : ℕ) (w1 : G'.Walk (ρ.phi cur) (ρ.phi nxt))
        (hw1_path : w1.IsPath) (hw1_len : w1.length = (ρ.epath eid he).length)
        (hw1_supp : ∀ z, z ∈ w1.support ↔ z ∈ (ρ.epath eid he).support)
        (hw1_ends : (cur = a ∧ nxt = b) ∨ (cur = b ∧ nxt = a))
        (hnxt : nxt < st.nv)
        (hrest' : checkWalk st.nv st.edges start nxt rest (cur :: vis) = true),
        ∃ w : G'.Walk (ρ.phi cur) (ρ.phi start),
          w.length = ((eid :: rest).map (edgeLen ρ)).sum ∧
          w.length ≥ (eid :: rest).length ∧
          w.support.tail.Nodup ∧
          ∀ z ∈ w.support.tail,
            (∃ e' ∈ eid :: rest, ∃ he' : e' < st.edges.length, isIntVert ρ e' he' z) ∨
            (∃ v < st.nv, z = ρ.phi v ∧ (v ∉ vis ∨ v = start) ∧
              ((eid :: rest) ≠ [] → v ≠ cur ∨ cur = start)) := by
      intro nxt w1 hw1_path hw1_len hw1_supp hw1_ends hnxt hrest'
      have hvis2 : (cur :: vis) = [] ∧ nxt = start ∨ start ∈ cur :: vis := by
        right
        rcases hvis with ⟨rfl, rfl⟩ | hs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hs
      obtain ⟨w2, hw2_len, hw2_ge, hw2_nodup, hw2_mem⟩ := ih nxt (cur :: vis) hrest' hnxt hvis2
      have hw1_pos : 1 ≤ w1.length := by rw [hw1_len]; exact ρ.epath_pos eid he
      have htail_eq : (w1.append w2).support.tail = w1.support.tail ++ w2.support.tail :=
        support_tail_append_of_pos w1 w2 hw1_pos
      have hcur_ne_nxt : cur ≠ nxt := by
        rcases hw1_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwf.2.2
        · exact hwf.2.2.symm
      have hw1_tail_cases : ∀ z ∈ w1.support.tail, isIntVert ρ eid he z ∨ z = ρ.phi nxt := by
        intro z hz
        obtain ⟨hzs, hzne⟩ := mem_support_tail_isPath_cases hw1_path hz
        by_cases hzn : z = ρ.phi nxt
        · exact Or.inr hzn
        · left
          refine ⟨(hw1_supp z).mp hzs, ?_, ?_⟩
          · rw [hval]; rcases hw1_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          · rw [hval]; rcases hw1_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hnxt_not_cur_vis : rest ≠ [] → nxt ∉ cur :: vis := by
        intro hne
        cases rest with
        | nil => exact absurd rfl hne
        | cons e2 r2 =>
          obtain ⟨_, _, _, _, _, hnot, _, _⟩ := checkWalk_cons_true hrest'
          exact hnot
      refine ⟨w1.append w2, ?_, ?_, ?_, ?_⟩
      · simp only [Walk.length_append, hw1_len, hw2_len, List.map_cons, List.sum_cons, edgeLen,
          dif_pos he]
      · simp only [Walk.length_append, List.length_cons]
        omega
      · rw [htail_eq, List.nodup_append']
        refine ⟨hw1_path.support_nodup.tail, hw2_nodup, List.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
        rcases hw1_tail_cases z hz1 with hint1 | rfl
        · rcases hw2_mem z hz2 with ⟨e', he'_mem, he', hint2⟩ | ⟨v, hv, hv_eq, _, _⟩
          · exact ρ.epath_disj eid he e' he' (fun h => heid_not (h ▸ he'_mem))
              z hint1.1 hint1.2.1 hint1.2.2 hint2.1
          · exact (ρ.epath_int eid he z hint1.1 hint1.2.1 hint1.2.2).1 v hv hv_eq
        · have hrest_ne : rest ≠ [] := by
            intro hnil; subst hnil
            have hw2_0 : w2.length = 0 := by simpa using hw2_len
            have htail_nil : w2.support.tail = [] := by
              rw [← List.length_eq_zero_iff]
              simp [Walk.length_support, hw2_0]
            rw [htail_nil] at hz2
            cases hz2
          rcases hw2_mem (ρ.phi nxt) hz2 with ⟨e', _, he', hint2⟩ | ⟨v, hv, hv_eq, _, hv_ne⟩
          · exact (ρ.epath_int e' he' (ρ.phi nxt) hint2.1 hint2.2.1 hint2.2.2).1 nxt hnxt rfl
          · have hvn : v = nxt := ρ.phi_inj v hv nxt hnxt hv_eq.symm
            rcases hv_ne hrest_ne with hne | hns
            · exact hne hvn
            · have hs_in : start ∈ cur :: vis := by
                rcases hvis2 with ⟨habs, _⟩ | hs
                · cases habs
                · exact hs
              exact hnxt_not_cur_vis hrest_ne (hns ▸ hs_in)
      · intro z hz
        rw [htail_eq, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · rcases hw1_tail_cases z hz1 with hint1 | rfl
          · exact Or.inl ⟨eid, List.mem_cons_self, he, hint1⟩
          · right
            refine ⟨nxt, hnxt, rfl, ?_, fun _ => Or.inl hcur_ne_nxt.symm⟩
            by_cases hnil : rest = []
            · subst hnil
              simp only [checkWalk, beq_iff_eq] at hrest'
              exact Or.inr hrest'
            · exact Or.inl fun hm => hnxt_not_cur_vis hnil (List.mem_cons_of_mem _ hm)
        · rcases hw2_mem z hz2 with ⟨e', he'_mem, he', hint2⟩ | ⟨v, hv, hv_eq, hv_vis, _⟩
          · exact Or.inl ⟨e', List.mem_cons_of_mem _ he'_mem, he', hint2⟩
          · right
            refine ⟨v, hv, hv_eq, ?_, ?_⟩
            · rcases hv_vis with hnot | rfl
              · exact Or.inl fun hm => hnot (List.mem_cons_of_mem _ hm)
              · exact Or.inr rfl
            · intro _
              rcases hv_vis with hnot | hvs
              · exact Or.inl fun hm => hnot (hm ▸ List.mem_cons_self)
              · by_cases hcs : cur = start
                · exact Or.inr hcs
                · exact Or.inl fun hvc => hcs (hvc.symm.trans hvs)
    by_cases ha : a = cur
    · have hnxt_eq : nxt0 = b := by simp [nxt0, ha]
      rw [hnxt_eq] at hnxt_lt hrest
      let w1 : G'.Walk (ρ.phi cur) (ρ.phi b) :=
        (ρ.epath eid he).copy (by rw [hval, ha]) (by rw [hval])
      exact hstep b w1 (isPath_copy (ρ.epath_isPath eid he) _ _) (Walk.length_copy _ _ _)
        (fun z => by simp [w1]) (Or.inl ⟨ha.symm, rfl⟩) hnxt_lt hrest
    · by_cases hb : b = cur
      · have hne : (a == cur) = false := beq_false_of_ne ha
        have hnxt_eq : nxt0 = a := by simp [nxt0, hne, hb]
        rw [hnxt_eq] at hnxt_lt hrest
        let w1 : G'.Walk (ρ.phi cur) (ρ.phi a) :=
          (ρ.epath eid he).reverse.copy (by rw [hval, hb]) (by rw [hval])
        exact hstep a w1 (isPath_copy (ρ.epath_isPath eid he).reverse _ _)
          (by simp [w1]) (fun z => by simp [w1]) (Or.inr ⟨hb.symm, rfl⟩) hnxt_lt hrest
      · have hne1 : (a == cur) = false := beq_false_of_ne ha
        have hne2 : (b == cur) = false := beq_false_of_ne hb
        have hnxt_eq : nxt0 = st.nv := by simp [nxt0, hne1, hne2]
        rw [hnxt_eq] at hnxt_lt
        exact absurd hnxt_lt (lt_irrefl _)

lemma lift_cycle_le {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (start : ℕ) (cyc : List ℕ) (hval : isValidCycle st.nv st.edges start cyc = true) :
    (cyc.map (edgeLen ρ)).sum ≤ L := by
  unfold isValidCycle at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨hstart, hlen3⟩, hwalk⟩ := hval
  obtain ⟨w, hw_len, hw_ge, hw_nodup, _⟩ :=
    exists_walk_of_checkWalk ρ start hstart start cyc [] hwalk hstart (Or.inl ⟨rfl, rfl⟩)
  have hw_len3 : 3 ≤ w.length := le_trans hlen3 hw_ge
  have hw_ne_nil : ¬ w.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have htail_path : w.tail.IsPath := by
    rw [Walk.isPath_def]
    have ht : w.tail.support = w.support.tail := by
      cases w with
      | nil => exact absurd Walk.Nil.nil hw_ne_nil
      | cons _ _ => simp [Walk.tail_cons, Walk.support_cons]
    rw [ht]
    exact hw_nodup
  have hcyc : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail_path, hw_len3⟩
  rw [← hw_len]
  exact hmax _ w hcyc

lemma checkWalk_nodup_edges (nv : ℕ) (edges : List (ℕ × ℕ × ℕ)) (start : ℕ) :
    ∀ cur cyc vis, checkWalk nv edges start cur cyc vis = true →
      cyc.Nodup ∧ ∀ e ∈ cyc, e < edges.length := by
  intro cur cyc
  induction cyc generalizing cur with
  | nil => intro _ _; simp
  | cons eid rest ih =>
    intro vis h
    obtain ⟨_, _, _, hget, _, _, heid_not, hrest⟩ := checkWalk_cons_true h
    have he : eid < edges.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    obtain ⟨hnod, hlt⟩ := ih _ (cur :: vis) hrest
    refine ⟨List.nodup_cons.mpr ⟨heid_not, hnod⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact he
    · exact hlt x hx'

lemma sum_edgeLen_eq_finset {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st) (cyc : List ℕ)
    (hnod : cyc.Nodup) (hlt : ∀ e ∈ cyc, e < st.edges.length) :
    ((cyc.map (edgeLen ρ)).sum : Int) =
      ∑ e ∈ Finset.range st.edges.length, if e ∈ cyc then (edgeLen ρ e : Int) else 0 := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range st.edges.length).filter (· ∈ cyc) = cyc.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hlt e h, h⟩⟩
  rw [hsub, ← Nat.cast_sum]
  congr 1
  clear hsub
  induction cyc with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnod
    have hlt_t : ∀ e ∈ t, e < st.edges.length := fun e he => hlt e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using ha), ih ht hlt_t]

lemma countEdge_eq_sum (e : ℕ) (cycs : List (ℕ × List ℕ × ℕ)) :
    (countEdge e cycs : Int) =
      ((cycs.map fun (_, el, w) => if e ∈ el then (w : Int) else 0).sum) := by
  unfold countEdge
  have h1 : cycs.foldl (fun acc (_, el, w) => if e ∈ el then acc + w else acc) 0 =
      cycs.foldl (fun acc x => acc + if e ∈ x.2.1 then x.2.2 else 0) 0 := by
    congr 1; funext acc x; rcases x with ⟨_, el, w⟩; dsimp only; split_ifs <;> omega
  rw [h1, foldl_add_eq cycs (fun x => if e ∈ x.2.1 then x.2.2 else 0) 0, zero_add]
  clear h1
  induction cycs with
  | nil => simp
  | cons x t ih =>
    rcases x with ⟨s, el, w⟩
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    split_ifs <;> simp

/-! ## Section 3: Shortest-Bridge Expansion Lemma (`expand_weighted`) -/

lemma split_path_at_int {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u v z : V}
    (p : G'.Walk u v) (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    (p.takeUntil z hz).IsPath ∧ (p.dropUntil z hz).IsPath ∧
    1 ≤ (p.takeUntil z hz).length ∧ 1 ≤ (p.dropUntil z hz).length ∧
    (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length ∧
    (∀ w, w ∈ (p.takeUntil z hz).support → w ∈ p.support) ∧
    (∀ w, w ∈ (p.dropUntil z hz).support → w ∈ p.support) ∧
    (∀ w, w ∈ p.support → w ∈ (p.takeUntil z hz).support ∨ w ∈ (p.dropUntil z hz).support) ∧
    (∀ w, w ∈ (p.takeUntil z hz).support → w ∈ (p.dropUntil z hz).support → w = z) := by
  let p1 := p.takeUntil z hz
  let p2 := p.dropUntil z hz
  have hspec : p1.append p2 = p := p.take_spec hz
  have hlen : p1.length + p2.length = p.length := by
    rw [← Walk.length_append, hspec]
  have hp1 : p1.IsPath := hp.takeUntil hz
  have hp2 : p2.IsPath := hp.dropUntil hz
  have hpos1 : 1 ≤ p1.length := Walk.not_nil_iff_lt_length.mp (p1.not_nil_of_ne hzu.symm)
  have hpos2 : 1 ≤ p2.length := Walk.not_nil_iff_lt_length.mp (p2.not_nil_of_ne hzv)
  have hdisj : ∀ w, w ∈ p1.support → w ∈ p2.support → w = z := by
    intro w hw1 hw2
    by_contra hwz
    have hnod := hp.support_nodup
    rw [← hspec, Walk.support_append, List.nodup_append'] at hnod
    have hw2_tail : w ∈ p2.support.tail := by
      have hc := p2.cons_tail_support
      rw [← hc, List.mem_cons] at hw2
      exact hw2.resolve_left hwz
    exact List.disjoint_left.mp hnod.2.2 hw1 hw2_tail
  refine ⟨hp1, hp2, hpos1, hpos2, hlen,
    fun w hw => p.support_takeUntil_subset_support hz hw,
    fun w hw => p.support_dropUntil_subset_support hz hw,
    fun w hw => by rw [← hspec, Walk.mem_support_append_iff] at hw; exact hw,
    hdisj⟩

lemma exists_intVert_of_ge_two {V : Type*} {G' : SimpleGraph V} {u v : V}
    (p : G'.Walk u v) (hp : p.IsPath) (h2 : 2 ≤ p.length) :
    ∃ z ∈ p.support, z ≠ u ∧ z ≠ v := by
  refine ⟨p.getVert 1, p.getVert_mem_support 1, ?_, ?_⟩
  · intro heq
    have h := hp.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show 0 ∈ {i | i ≤ p.length} by simp) (by simpa using heq)
    omega
  · intro heq
    have h := hp.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show p.length ∈ {i | i ≤ p.length} by simp) (by simpa using heq)
    omega

noncomputable def expandV_realization {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {L : ℕ} {X : Finset V} {st : GState} (ρ : Realization G' L X st)
    (u : ℕ) (hu_lt : u < st.edges.length)
    (z : V) (hz_int : isIntVert ρ u hu_lt z)
    (v : ℕ) (hv_mem : v ∈ st.rverts)
    (R : G'.Walk z (ρ.phi v)) (hR_path : R.IsPath) (hR_pos : 1 ≤ R.length)
    (hR_int_clean : ∀ w ∈ R.support, w ≠ z → w ≠ ρ.phi v →
      (∀ i < st.nv, w ≠ ρ.phi i) ∧ w ∉ X ∧
      (∀ e (he : e < st.edges.length), w ∉ (ρ.epath e he).support)) :
    Realization G' L X (expandState st false u v) := by
  have hu_wf := ρ.edges_wf u hu_lt
  let pU1 := (ρ.epath u hu_lt).takeUntil z hz_int.1
  let pU2 := (ρ.epath u hu_lt).dropUntil z hz_int.1
  obtain ⟨hu1_path, hu2_path, hu1_pos, hu2_pos, hu_sum, hu1_sub, hu2_sub, _, hu_disj⟩ :=
    split_path_at_int (ρ.epath u hu_lt) (ρ.epath_isPath u hu_lt) hz_int.1 hz_int.2.1 hz_int.2.2
  change pU1.length + pU2.length = (ρ.epath u hu_lt).length at hu_sum
  let m := st.edges.length
  have hu_lt_m : u < m := hu_lt
  let ua := (st.edges[u]).1
  let ub := (st.edges[u]).2.1
  let utag := (st.edges[u]).2.2
  have hu_getD : st.edges.getD u (0, 0, 2) = (ua, ub, utag) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, ua, ub, utag]
  have hz_not_phi : ∀ i < st.nv, z ≠ ρ.phi i :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).1
  have hz_not_X : z ∉ X :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).2
  set st' := expandState st false u v
  have hst'_nv : st'.nv = st.nv + 1 := by dsimp only [st', expandState]; rw [hu_getD]; rfl
  have hst'_edges : st'.edges = st.edges.set u (ua, st.nv, utag) ++ [(st.nv, ub, utag), (st.nv, v, 2)] := by
    dsimp only [st', expandState]; rw [hu_getD]; rfl
  have hst'_rv : st'.rverts = st.rverts ++ [st.nv] := by
    dsimp only [st', expandState]; rw [hu_getD]; rfl
  have hst'_len : st'.edges.length = m + 2 := by
    rw [hst'_edges, List.length_append, List.length_set]; simp [m]
  let phi' : ℕ → V := fun i => if i = st.nv then z else ρ.phi i
  have hphi'_old : ∀ i < st.nv, phi' i = ρ.phi i := fun i hi => if_neg (by omega)
  have hphi'_z : phi' st.nv = z := if_pos rfl
  have hv_lt : v < st.nv := (ρ.rverts_wf v hv_mem).1
  have hphi'_inj : ∀ i < st'.nv, ∀ j < st'.nv, phi' i = phi' j → i = j := by
    intro i hi j hj hij
    rw [hst'_nv] at hi hj
    by_cases hi' : i = st.nv <;> by_cases hj' : j = st.nv
    · omega
    · rw [hi', hphi'_z, hphi'_old j (by omega)] at hij
      exact absurd hij (hz_not_phi j (by omega))
    · rw [hj', hphi'_z, hphi'_old i (by omega)] at hij
      exact absurd hij.symm (hz_not_phi i (by omega))
    · rw [hphi'_old i (by omega), hphi'_old j (by omega)] at hij
      exact ρ.phi_inj i (by omega) j (by omega) hij
  have hed_idx : ∀ e (he : e < st'.edges.length),
      (∃ hem : e < m, e ≠ u ∧ st'.edges[e] = st.edges[e]'hem) ∨
      (e = u ∧ st'.edges[e] = (ua, st.nv, utag)) ∨
      (e = m ∧ st'.edges[e] = (st.nv, ub, utag)) ∨
      (e = m + 1 ∧ st'.edges[e] = (st.nv, v, 2)) := by
    intro e he
    have he2 : e < m + 2 := hst'_len ▸ he
    by_cases hem : e < m
    · have hlen_set : e < (st.edges.set u (ua, st.nv, utag)).length := by simp [m] at hem; simp [hem]
      have h1 : st'.edges[e] = (st.edges.set u (ua, st.nv, utag))[e]'hlen_set := by
        have hget : st'.edges[e]? = (st.edges.set u (ua, st.nv, utag))[e]? := by
          rw [hst'_edges, List.getElem?_append_left hlen_set]
        rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem hlen_set] at hget
        exact Option.some.inj hget
      by_cases heu : e = u
      · right; left; refine ⟨heu, ?_⟩
        rw [h1]; subst heu; simp
      · left; refine ⟨hem, heu, ?_⟩
        rw [h1, List.getElem_set_ne (Ne.symm heu)]
    · by_cases he1 : e = m
      · right; right; left; refine ⟨he1, ?_⟩
        have hget : st'.edges[e]? = some (st.nv, ub, utag) := by
          rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
          have : e - (st.edges.set u (ua, st.nv, utag)).length = 0 := by simp; omega
          rw [this]; rfl
        rw [List.getElem?_eq_getElem he] at hget
        exact Option.some.inj hget
      · have he_last : e = m + 1 := by omega
        right; right; right; refine ⟨he_last, ?_⟩
        have hget : st'.edges[e]? = some (st.nv, v, 2) := by
          rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
          have : e - (st.edges.set u (ua, st.nv, utag)).length = 1 := by simp; omega
          rw [this]; rfl
        rw [List.getElem?_eq_getElem he] at hget
        exact Option.some.inj hget
  have hedges_wf' : ∀ e (he : e < st'.edges.length),
      (st'.edges[e]).1 < st'.nv ∧ (st'.edges[e]).2.1 < st'.nv ∧ (st'.edges[e]).1 ≠ (st'.edges[e]).2.1 := by
    intro e he
    rcases hed_idx e he with ⟨hem, _, hval⟩ | ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨_, hval⟩
    · rw [hval, hst'_nv]; have := ρ.edges_wf e hem; omega
    · rw [hval, hst'_nv]; dsimp; omega
    · rw [hval, hst'_nv]; dsimp; omega
    · rw [hval, hst'_nv]; dsimp; omega
  let ep' : (e : ℕ) → (he : e < st'.edges.length) →
      G'.Walk (phi' (st'.edges[e]).1) (phi' (st'.edges[e]).2.1) := fun e he =>
    if hem : e < m then
      if heu : e = u then
        have hval : st'.edges[e] = (ua, st.nv, utag) := by
          rcases hed_idx e he with ⟨_, hne, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd heu hne
          · exact hv
          · omega
          · omega
        pU1.copy (by rw [hval, hphi'_old ua hu_wf.1]) (by rw [hval, hphi'_z])
      else
        have hval : st'.edges[e] = st.edges[e] := by
          rcases hed_idx e he with ⟨_, _, hv⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact hv
          · exact absurd h1 heu
          · omega
          · omega
        have hwf := ρ.edges_wf e hem
        (ρ.epath e hem).copy (by rw [hval, hphi'_old _ hwf.1]) (by rw [hval, hphi'_old _ hwf.2.1])
    else if he1 : e = m then
      have hval : st'.edges[e] = (st.nv, ub, utag) := by
        rcases hed_idx e he with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, hv⟩ | ⟨h2, _⟩
        · exact absurd h1 hem
        · exact absurd (h1 ▸ hu_lt) hem
        · exact hv
        · omega
      pU2.copy (by rw [hval, hphi'_z]) (by rw [hval, hphi'_old ub hu_wf.2.1])
    else
      have hval : st'.edges[e] = (st.nv, v, 2) := by
        rcases hed_idx e he with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hv⟩
        · exact absurd h1 hem
        · exact absurd (h1 ▸ hu_lt) hem
        · exact absurd h2 he1
        · exact hv
      R.copy (by rw [hval, hphi'_z]) (by rw [hval, hphi'_old v hv_lt])
  have hep'_len : ∀ e (he : e < st'.edges.length),
      (ep' e he).length =
        if hem : e < m then (if e = u then pU1.length else (ρ.epath e hem).length)
        else if e = m then pU2.length else R.length := by
    intro e he; dsimp only [ep']; split_ifs <;> simp
  have hep'_supp : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support ↔
        if hem : e < m then (if e = u then w ∈ pU1.support else w ∈ (ρ.epath e hem).support)
        else if e = m then w ∈ pU2.support else w ∈ R.support := by
    intro e he w; dsimp only [ep']; split_ifs <;> simp
  have hep'_isPath : ∀ e (he : e < st'.edges.length), (ep' e he).IsPath := by
    intro e he; dsimp only [ep']; split_ifs
    · exact isPath_copy hu1_path _ _
    · exact isPath_copy (ρ.epath_isPath e _) _ _
    · exact isPath_copy hu2_path _ _
    · exact isPath_copy hR_path _ _
  have hep'_pos : ∀ e (he : e < st'.edges.length), 1 ≤ (ep' e he).length := by
    intro e he; rw [hep'_len]; split_ifs
    · exact hu1_pos
    · exact ρ.epath_pos e _
    · exact hu2_pos
    · exact hR_pos
  have hep'_int : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support → w ≠ phi' (st'.edges[e]).1 → w ≠ phi' (st'.edges[e]).2.1 →
      (∀ i < st'.nv, w ≠ phi' i) ∧ w ∉ X := by
    intro e he w hws hw1 hw2
    rw [hep'_supp] at hws
    rcases hed_idx e he with ⟨hem, heu, hval⟩ | ⟨heu, hval⟩ | ⟨hem1, hval⟩ | ⟨hem2, hval⟩
    · simp only [hem, heu, ↓reduceDIte, ↓reduceIte] at hws
      have hwf := ρ.edges_wf e hem
      rw [hval, hphi'_old _ hwf.1] at hw1
      rw [hval, hphi'_old _ hwf.2.1] at hw2
      have hint := ρ.epath_int e hem w hws hw1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt e hem (Ne.symm heu) z hz_int.1 hz_int.2.1 hz_int.2.2 (hwz ▸ hws)
      · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [heu] at hws
      simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
      rw [hval, hphi'_old ua hu_wf.1] at hw1
      rw [hval, hphi'_z] at hw2
      have hw_ne2 : w ≠ ρ.phi ub := fun h => hw2 (hu_disj w hws (by rw [h]; exact pU2.end_mem_support))
      have hint := ρ.epath_int u hu_lt w (hu1_sub w hws) hw1 hw_ne2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; exact hw2
      · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hem1] at hws
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
      rw [hval, hphi'_z] at hw1
      rw [hval, hphi'_old ub hu_wf.2.1] at hw2
      have hw_ne1 : w ≠ ρ.phi ua := fun h => hw1 (hu_disj w (by rw [h]; exact pU1.start_mem_support) hws)
      have hint := ρ.epath_int u hu_lt w (hu2_sub w hws) hw_ne1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; exact hw1
      · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hem2] at hws
      have hnot1 : ¬ (m + 1 < m) := by omega
      have hnot2 : ¬ (m + 1 = m) := by omega
      simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte] at hws
      rw [hval, hphi'_z] at hw1
      rw [hval, hphi'_old v hv_lt] at hw2
      have hcl := hR_int_clean w hws hw1 hw2
      refine ⟨fun i hi => ?_, hcl.2.1⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; exact hw1
      · rw [hphi'_old i (by omega)]; exact hcl.1 i (by omega)
  have hep'_disj : ∀ e₁ (h₁ : e₁ < st'.edges.length) e₂ (h₂ : e₂ < st'.edges.length), e₁ ≠ e₂ →
      ∀ w, w ∈ (ep' e₁ h₁).support → w ≠ phi' (st'.edges[e₁]).1 → w ≠ phi' (st'.edges[e₁]).2.1 →
      w ∉ (ep' e₂ h₂).support := by
    intro e₁ h₁ e₂ h₂ hne w hw1 hne1 hne2 hw2
    have hint1 := hep'_int e₁ h₁ w hw1 hne1 hne2
    have hw_not_z : w ≠ z := by simpa [hphi'_z] using hint1.1 st.nv (by omega)
    have hw_not_old : ∀ i < st.nv, w ≠ ρ.phi i := fun i hi => by
      simpa [hphi'_old i hi] using hint1.1 i (by omega)
    have hparent : ∀ e (he : e < st'.edges.length), w ∈ (ep' e he).support →
        (∃ e0, ∃ h0 : e0 < m, w ∈ (ρ.epath e0 h0).support ∧ (e = e0 ∨ (e = m ∧ e0 = u))) ∨
        (e = m + 1 ∧ w ∈ R.support) := by
      intro e he hws
      rw [hep'_supp] at hws
      rcases hed_idx e he with ⟨hem, heu, _⟩ | ⟨heu, _⟩ | ⟨hem1, _⟩ | ⟨hem2, _⟩
      · simp only [hem, heu, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨e, hem, hws, Or.inl rfl⟩
      · rw [heu] at hws; simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu1_sub w hws, Or.inl heu⟩
      · rw [hem1] at hws; simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu2_sub w hws, Or.inr ⟨hem1, rfl⟩⟩
      · rw [hem2] at hws
        simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inr ⟨hem2, hws⟩
    rcases hparent e₁ h₁ hw1 with ⟨p1, hp1, hw_p1, hrel1⟩ | ⟨h1R, hw_R1⟩
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, hrel2⟩ | ⟨_, hw_R2⟩
      · by_cases hp_eq : p1 = p2
        · subst hp_eq
          rw [hep'_supp] at hw1 hw2
          rcases hrel1 with h1e | ⟨h1m, h1u⟩ <;> rcases hrel2 with h2e | ⟨h2m, h2u⟩
          · exact hne (h1e.trans h2e.symm)
          · rw [h1e, h2u] at hw1; rw [h2m] at hw2
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw1 hw2)
          · rw [h1m] at hw1; rw [h2e, h1u] at hw2
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw2 hw1)
          · exact hne (h1m.trans h2m.symm)
        · have hwf1 := ρ.edges_wf p1 hp1
          exact ρ.epath_disj p1 hp1 p2 hp2 hp_eq w hw_p1
            (hw_not_old _ hwf1.1) (hw_not_old _ hwf1.2.1) hw_p2
      · exact (hR_int_clean w hw_R2 hw_not_z (hw_not_old v hv_lt)).2.2 p1 hp1 hw_p1
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, _⟩ | ⟨h2R, _⟩
      · exact (hR_int_clean w hw_R1 hw_not_z (hw_not_old v hv_lt)).2.2 p2 hp2 hw_p2
      · exact hne (h1R.trans h2R.symm)
  have hsum_tag : ∀ tg : ℕ, tg < 2 →
      ∑ e ∈ (Finset.range st'.edges.length).filter (fun e => (st'.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < st'.edges.length then (ep' e h).length else 0) =
      ∑ e ∈ (Finset.range m).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < m then (ρ.epath e h).length else 0) := by
    intro tg htg
    have hrange : Finset.range st'.edges.length = Finset.range (m + 2) := congrArg Finset.range hst'_len
    rw [hrange]
    have hgetD_tag : ∀ e < m + 2, (st'.edges.getD e (0,0,2)).2.2 =
        if e < m then (st.edges.getD e (0,0,2)).2.2 else if e = m then utag else 2 := by
      intro e he
      have he' : e < st'.edges.length := by rw [hst'_len]; exact he
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
      rcases hed_idx e he' with ⟨hem, _, hv⟩ | ⟨heu, hv⟩ | ⟨hem1, hv⟩ | ⟨hem2, hv⟩
      · rw [hv, if_pos hem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hem, Option.getD_some]
      · rw [hv, heu, if_pos hu_lt, hu_getD]
      · rw [hv, hem1, if_neg (by omega), if_pos rfl]
      · rw [hv, hem2, if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : (if ((st'.edges.getD (m + 1) (0, 0, 2)).2.2 == tg) = true then
        (if h : m + 1 < st'.edges.length then (ep' (m + 1) h).length else 0) else 0) = 0 := by
      rw [hgetD_tag (m + 1) (by omega)]
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceIte,
        show (2 == tg) = false from beq_false_of_ne (by omega), Bool.false_eq_true]
    rw [hlast, add_zero]
    have hm_term : (if ((st'.edges.getD m (0, 0, 2)).2.2 == tg) = true then
        (if h : m < st'.edges.length then (ep' m h).length else 0) else 0) =
        if utag == tg then pU2.length else 0 := by
      rw [hgetD_tag m (by omega)]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hm_lt : m < st'.edges.length := by rw [hst'_len]; omega
      rw [dif_pos hm_lt, hep'_len m hm_lt, dif_neg (by omega), if_pos rfl]
    rw [hm_term]
    have hu_in : u ∈ Finset.range m := Finset.mem_range.mpr hu_lt
    rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ hu_in]
    have hrest_eq : ∑ e ∈ (Finset.range m).erase u,
        (if (st'.edges.getD e (0,0,2)).2.2 == tg then
          (if h : e < st'.edges.length then (ep' e h).length else 0) else 0) =
        ∑ e ∈ (Finset.range m).erase u,
          (if (st.edges.getD e (0,0,2)).2.2 == tg then
            (if h : e < m then (ρ.epath e h).length else 0) else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨heu, hem⟩ := Finset.mem_erase.mp he
      have hem' : e < m := Finset.mem_range.mp hem
      have hel : e < st'.edges.length := by rw [hst'_len]; omega
      rw [hgetD_tag e (by omega), if_pos hem', dif_pos hel, dif_pos hem',
        hep'_len e hel, dif_pos hem', if_neg heu]
    rw [hrest_eq]
    have hu_lt' : u < st'.edges.length := by rw [hst'_len]; omega
    rw [hgetD_tag u (by omega), if_pos hu_lt, hu_getD, dif_pos hu_lt', dif_pos hu_lt,
      hep'_len u hu_lt', dif_pos hu_lt, if_pos rfl]
    split_ifs <;> omega
  exact {
    phi := phi'
    phi_inj := hphi'_inj
    edges_wf := hedges_wf'
    epath := ep'
    epath_isPath := hep'_isPath
    epath_pos := hep'_pos
    epath_int := hep'_int
    epath_disj := hep'_disj
    sum_C := (hsum_tag 0 (by omega)).trans ρ.sum_C
    sum_D := (hsum_tag 1 (by omega)).trans ρ.sum_D
    rverts_wf := by
      intro w hw
      rw [hst'_rv, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · have := ρ.rverts_wf w hw
        exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_old w this.1]; exact this.2⟩
      · exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_z]; exact hz_not_X⟩
    rverts_nonempty := by rw [hst'_rv]; simp
    phi_X_or_rv := by
      intro i hi
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · right; subst hin; rw [hst'_rv]; simp
      · rw [hphi'_old i (by omega)]
        rcases ρ.phi_X_or_rv i (by omega) with hX | hrv
        · exact Or.inl hX
        · right; rw [hst'_rv]; exact List.mem_append_left _ hrv
  }

noncomputable def expandE_realization {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {L : ℕ} {X : Finset V} {st : GState} (ρ : Realization G' L X st)
    (u : ℕ) (hu_lt : u < st.edges.length)
    (z : V) (hz_int : isIntVert ρ u hu_lt z)
    (a : ℕ) (ha_lt : a < st.edges.length) (hua_ne : u ≠ a)
    (y : V) (hy_int : isIntVert ρ a ha_lt y)
    (R : G'.Walk z y) (hR_path : R.IsPath) (hR_pos : 1 ≤ R.length)
    (hR_int_clean : ∀ w ∈ R.support, w ≠ z → w ≠ y →
      (∀ i < st.nv, w ≠ ρ.phi i) ∧ w ∉ X ∧
      (∀ e (he : e < st.edges.length), w ∉ (ρ.epath e he).support)) :
    Realization G' L X (expandState st true u a) := by
  have hu_wf := ρ.edges_wf u hu_lt
  have ha_wf := ρ.edges_wf a ha_lt
  let pU1 := (ρ.epath u hu_lt).takeUntil z hz_int.1
  let pU2 := (ρ.epath u hu_lt).dropUntil z hz_int.1
  let pA1 := (ρ.epath a ha_lt).takeUntil y hy_int.1
  let pA2 := (ρ.epath a ha_lt).dropUntil y hy_int.1
  obtain ⟨hu1_path, hu2_path, hu1_pos, hu2_pos, hu_sum, hu1_sub, hu2_sub, _, hu_disj⟩ :=
    split_path_at_int (ρ.epath u hu_lt) (ρ.epath_isPath u hu_lt) hz_int.1 hz_int.2.1 hz_int.2.2
  obtain ⟨ha1_path, ha2_path, ha1_pos, ha2_pos, ha_sum, ha1_sub, ha2_sub, _, ha_disj⟩ :=
    split_path_at_int (ρ.epath a ha_lt) (ρ.epath_isPath a ha_lt) hy_int.1 hy_int.2.1 hy_int.2.2
  change pU1.length + pU2.length = (ρ.epath u hu_lt).length at hu_sum
  change pA1.length + pA2.length = (ρ.epath a ha_lt).length at ha_sum
  let m := st.edges.length
  have hu_lt_m : u < m := hu_lt
  have ha_lt_m : a < m := ha_lt
  let ua := (st.edges[u]).1
  let ub := (st.edges[u]).2.1
  let utag := (st.edges[u]).2.2
  let aa := (st.edges[a]).1
  let ab := (st.edges[a]).2.1
  let atag := (st.edges[a]).2.2
  have hu_getD : st.edges.getD u (0, 0, 2) = (ua, ub, utag) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, ua, ub, utag]
  have ha_getD : st.edges.getD a (0, 0, 2) = (aa, ab, atag) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, aa, ab, atag]
  have hz_not_phi : ∀ i < st.nv, z ≠ ρ.phi i :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).1
  have hz_not_X : z ∉ X :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).2
  have hy_not_phi : ∀ i < st.nv, y ≠ ρ.phi i :=
    (ρ.epath_int a ha_lt y hy_int.1 hy_int.2.1 hy_int.2.2).1
  have hy_not_X : y ∉ X :=
    (ρ.epath_int a ha_lt y hy_int.1 hy_int.2.1 hy_int.2.2).2
  have hzy_ne : z ≠ y := fun h =>
    ρ.epath_disj u hu_lt a ha_lt hua_ne z hz_int.1 hz_int.2.1 hz_int.2.2 (h ▸ hy_int.1)
  set st' := expandState st true u a
  have hst'_nv : st'.nv = st.nv + 2 := by dsimp only [st', expandState]; rw [hu_getD, ha_getD]; rfl
  have hst'_edges : st'.edges =
      (st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag) ++
        [(st.nv, ub, utag), (st.nv + 1, ab, atag), (st.nv, st.nv + 1, 2)] := by
    dsimp only [st', expandState]; rw [hu_getD, ha_getD]; rfl
  have hst'_rv : st'.rverts = st.rverts ++ [st.nv, st.nv + 1] := by
    dsimp only [st', expandState]; rw [hu_getD, ha_getD]; rfl
  have hst'_len : st'.edges.length = m + 3 := by
    rw [hst'_edges, List.length_append, List.length_set, List.length_set]; simp [m]
  let phi' : ℕ → V := fun i => if i = st.nv then z else if i = st.nv + 1 then y else ρ.phi i
  have hphi'_old : ∀ i < st.nv, phi' i = ρ.phi i := fun i hi => by
    simp [phi', show i ≠ st.nv by omega, show i ≠ st.nv + 1 by omega]
  have hphi'_z : phi' st.nv = z := if_pos rfl
  have hphi'_y : phi' (st.nv + 1) = y := by simp [phi']
  have hphi'_inj : ∀ i < st'.nv, ∀ j < st'.nv, phi' i = phi' j → i = j := by
    intro i hi j hj hij
    rw [hst'_nv] at hi hj
    by_cases hi1 : i = st.nv <;> by_cases hi2 : i = st.nv + 1 <;>
      by_cases hj1 : j = st.nv <;> by_cases hj2 : j = st.nv + 1
    all_goals try omega
    · rw [hi1, hj2, hphi'_z, hphi'_y] at hij; exact absurd hij hzy_ne
    · rw [hi1, hphi'_z, hphi'_old j (by omega)] at hij; exact absurd hij (hz_not_phi j (by omega))
    · rw [hi2, hj1, hphi'_y, hphi'_z] at hij; exact absurd hij.symm hzy_ne
    · rw [hi2, hphi'_y, hphi'_old j (by omega)] at hij; exact absurd hij (hy_not_phi j (by omega))
    · rw [hj1, hphi'_z, hphi'_old i (by omega)] at hij; exact absurd hij.symm (hz_not_phi i (by omega))
    · rw [hj2, hphi'_y, hphi'_old i (by omega)] at hij; exact absurd hij.symm (hy_not_phi i (by omega))
    · rw [hphi'_old i (by omega), hphi'_old j (by omega)] at hij
      exact ρ.phi_inj i (by omega) j (by omega) hij
  have hed_idx : ∀ e (he : e < st'.edges.length),
      (∃ hem : e < m, e ≠ u ∧ e ≠ a ∧ st'.edges[e] = st.edges[e]'hem) ∨
      (e = u ∧ st'.edges[e] = (ua, st.nv, utag)) ∨
      (e = a ∧ st'.edges[e] = (aa, st.nv + 1, atag)) ∨
      (e = m ∧ st'.edges[e] = (st.nv, ub, utag)) ∨
      (e = m + 1 ∧ st'.edges[e] = (st.nv + 1, ab, atag)) ∨
      (e = m + 2 ∧ st'.edges[e] = (st.nv, st.nv + 1, 2)) := by
    intro e he
    have he3 : e < m + 3 := hst'_len ▸ he
    by_cases hem : e < m
    · have hlen_set : e < ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length := by
        simp [m] at hem; simp [hem]
      have h1 : st'.edges[e] =
          ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag))[e]'hlen_set := by
        have hget : st'.edges[e]? =
            ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag))[e]? := by
          rw [hst'_edges, List.getElem?_append_left hlen_set]
        rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem hlen_set] at hget
        exact Option.some.inj hget
      by_cases hea : e = a
      · right; right; left; refine ⟨hea, ?_⟩
        rw [h1]; subst hea; simp
      · by_cases heu : e = u
        · right; left; refine ⟨heu, ?_⟩
          rw [h1, List.getElem_set_ne (Ne.symm hea)]; subst heu; simp
        · left; refine ⟨hem, heu, hea, ?_⟩
          rw [h1, List.getElem_set_ne (Ne.symm hea), List.getElem_set_ne (Ne.symm heu)]
    · by_cases h0 : e = m
      · right; right; right; left; refine ⟨h0, ?_⟩
        have hget : st'.edges[e]? = some (st.nv, ub, utag) := by
          rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
          have : e - ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length = 0 := by
            simp; omega
          rw [this]; rfl
        rw [List.getElem?_eq_getElem he] at hget; exact Option.some.inj hget
      · by_cases h1 : e = m + 1
        · right; right; right; right; left; refine ⟨h1, ?_⟩
          have hget : st'.edges[e]? = some (st.nv + 1, ab, atag) := by
            rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
            have : e - ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length = 1 := by
              simp; omega
            rw [this]; rfl
          rw [List.getElem?_eq_getElem he] at hget; exact Option.some.inj hget
        · have h2 : e = m + 2 := by omega
          right; right; right; right; right; refine ⟨h2, ?_⟩
          have hget : st'.edges[e]? = some (st.nv, st.nv + 1, 2) := by
            rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
            have : e - ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length = 2 := by
              simp; omega
            rw [this]; rfl
          rw [List.getElem?_eq_getElem he] at hget; exact Option.some.inj hget
  have hedges_wf' : ∀ e (he : e < st'.edges.length),
      (st'.edges[e]).1 < st'.nv ∧ (st'.edges[e]).2.1 < st'.nv ∧ (st'.edges[e]).1 ≠ (st'.edges[e]).2.1 := by
    intro e he
    rcases hed_idx e he with ⟨hem, _, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv, hst'_nv]; have := ρ.edges_wf e hem; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
  let ep' : (e : ℕ) → (he : e < st'.edges.length) →
      G'.Walk (phi' (st'.edges[e]).1) (phi' (st'.edges[e]).2.1) := fun e he =>
    if hem : e < m then
      if heu : e = u then
        have hv : st'.edges[e] = (ua, st.nv, utag) := by
          rcases hed_idx e he with ⟨_, hne, _, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd heu hne
          · exact hv
          · exact absurd (heu.symm.trans h1) hua_ne
          · omega
          · omega
          · omega
        pU1.copy (by rw [hv, hphi'_old ua hu_wf.1]) (by rw [hv, hphi'_z])
      else if hea : e = a then
        have hv : st'.edges[e] = (aa, st.nv + 1, atag) := by
          rcases hed_idx e he with ⟨_, _, hne, _⟩ | ⟨h1, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd hea hne
          · exact absurd h1 heu
          · exact hv
          · omega
          · omega
          · omega
        pA1.copy (by rw [hv, hphi'_old aa ha_wf.1]) (by rw [hv, hphi'_y])
      else
        have hv : st'.edges[e] = st.edges[e] := by
          rcases hed_idx e he with ⟨_, _, _, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv
          · exact absurd h1 heu
          · exact absurd h1 hea
          · omega
          · omega
          · omega
        have hwf := ρ.edges_wf e hem
        (ρ.epath e hem).copy (by rw [hv, hphi'_old _ hwf.1]) (by rw [hv, hphi'_old _ hwf.2.1])
    else if h0 : e = m then
      have hv : st'.edges[e] = (st.nv, ub, utag) := by
        rcases hed_idx e he with ⟨h1, _, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hem
        · exact absurd (h1 ▸ hu_lt) hem
        · exact absurd (h1 ▸ ha_lt) hem
        · exact hv
        · omega
        · omega
      pU2.copy (by rw [hv, hphi'_z]) (by rw [hv, hphi'_old ub hu_wf.2.1])
    else if h1 : e = m + 1 then
      have hv : st'.edges[e] = (st.nv + 1, ab, atag) := by
        rcases hed_idx e he with ⟨h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h, _⟩
        · exact absurd h hem
        · exact absurd (h ▸ hu_lt) hem
        · exact absurd (h ▸ ha_lt) hem
        · exact absurd h h0
        · exact hv
        · omega
      pA2.copy (by rw [hv, hphi'_y]) (by rw [hv, hphi'_old ab ha_wf.2.1])
    else
      have hv : st'.edges[e] = (st.nv, st.nv + 1, 2) := by
        rcases hed_idx e he with ⟨h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩
        · exact absurd h hem
        · exact absurd (h ▸ hu_lt) hem
        · exact absurd (h ▸ ha_lt) hem
        · exact absurd h h0
        · exact absurd h h1
        · exact hv
      R.copy (by rw [hv, hphi'_z]) (by rw [hv, hphi'_y])
  have hep'_len : ∀ e (he : e < st'.edges.length),
      (ep' e he).length =
        if hem : e < m then
          if e = u then pU1.length else if e = a then pA1.length else (ρ.epath e hem).length
        else if e = m then pU2.length else if e = m + 1 then pA2.length else R.length := by
    intro e he; dsimp only [ep']; split_ifs <;> simp
  have hep'_supp : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support ↔
        if hem : e < m then
          if e = u then w ∈ pU1.support else if e = a then w ∈ pA1.support else w ∈ (ρ.epath e hem).support
        else if e = m then w ∈ pU2.support else if e = m + 1 then w ∈ pA2.support else w ∈ R.support := by
    intro e he w; dsimp only [ep']; split_ifs <;> simp
  have hep'_isPath : ∀ e (he : e < st'.edges.length), (ep' e he).IsPath := by
    intro e he; dsimp only [ep']; split_ifs
    · exact isPath_copy hu1_path _ _
    · exact isPath_copy ha1_path _ _
    · exact isPath_copy (ρ.epath_isPath e _) _ _
    · exact isPath_copy hu2_path _ _
    · exact isPath_copy ha2_path _ _
    · exact isPath_copy hR_path _ _
  have hep'_pos : ∀ e (he : e < st'.edges.length), 1 ≤ (ep' e he).length := by
    intro e he; rw [hep'_len]; split_ifs
    · exact hu1_pos
    · exact ha1_pos
    · exact ρ.epath_pos e _
    · exact hu2_pos
    · exact ha2_pos
    · exact hR_pos
  have hep'_int : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support → w ≠ phi' (st'.edges[e]).1 → w ≠ phi' (st'.edges[e]).2.1 →
      (∀ i < st'.nv, w ≠ phi' i) ∧ w ∉ X := by
    intro e he w hws hw1 hw2
    rw [hep'_supp] at hws
    rcases hed_idx e he with ⟨hem, heu, hea, hv⟩ | ⟨heu, hv⟩ | ⟨hea, hv⟩ | ⟨hm0, hv⟩ | ⟨hm1, hv⟩ | ⟨hm2, hv⟩
    · simp only [hem, heu, hea, ↓reduceDIte, ↓reduceIte] at hws
      have hwf := ρ.edges_wf e hem
      rw [hv, hphi'_old _ hwf.1] at hw1
      rw [hv, hphi'_old _ hwf.2.1] at hw2
      have hint := ρ.epath_int e hem w hws hw1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt e hem (Ne.symm heu) z hz_int.1 hz_int.2.1 hz_int.2.2 (hwz ▸ hws)
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; intro hwy
          exact ρ.epath_disj a ha_lt e hem (Ne.symm hea) y hy_int.1 hy_int.2.1 hy_int.2.2 (hwy ▸ hws)
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [heu] at hws
      simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_old ua hu_wf.1] at hw1; rw [hv, hphi'_z] at hw2
      have hne2 : w ≠ ρ.phi ub := fun h => hw2 (hu_disj w hws (by rw [h]; exact pU2.end_mem_support))
      have hint := ρ.epath_int u hu_lt w (hu1_sub w hws) hw1 hne2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; exact hw2
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; intro hwy
          exact ρ.epath_disj a ha_lt u hu_lt hua_ne.symm y hy_int.1 hy_int.2.1 hy_int.2.2 (hu1_sub y (hwy ▸ hws))
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hea] at hws
      simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_old aa ha_wf.1] at hw1; rw [hv, hphi'_y] at hw2
      have hne2 : w ≠ ρ.phi ab := fun h => hw2 (ha_disj w hws (by rw [h]; exact pA2.end_mem_support))
      have hint := ρ.epath_int a ha_lt w (ha1_sub w hws) hw1 hne2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt a ha_lt hua_ne z hz_int.1 hz_int.2.1 hz_int.2.2 (ha1_sub z (hwz ▸ hws))
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; exact hw2
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hm0] at hws
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_z] at hw1; rw [hv, hphi'_old ub hu_wf.2.1] at hw2
      have hne1 : w ≠ ρ.phi ua := fun h => hw1 (hu_disj w (by rw [h]; exact pU1.start_mem_support) hws)
      have hint := ρ.epath_int u hu_lt w (hu2_sub w hws) hne1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; exact hw1
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; intro hwy
          exact ρ.epath_disj a ha_lt u hu_lt hua_ne.symm y hy_int.1 hy_int.2.1 hy_int.2.2 (hu2_sub y (hwy ▸ hws))
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hm1] at hws
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_y] at hw1; rw [hv, hphi'_old ab ha_wf.2.1] at hw2
      have hne1 : w ≠ ρ.phi aa := fun h => hw1 (ha_disj w (by rw [h]; exact pA1.start_mem_support) hws)
      have hint := ρ.epath_int a ha_lt w (ha2_sub w hws) hne1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt a ha_lt hua_ne z hz_int.1 hz_int.2.1 hz_int.2.2 (ha2_sub z (hwz ▸ hws))
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; exact hw1
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hm2] at hws
      simp only [show ¬ m + 2 < m by omega, show ¬ m + 2 = m by omega, show ¬ m + 2 = m + 1 by omega,
          ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_z] at hw1; rw [hv, hphi'_y] at hw2
      have hcl := hR_int_clean w hws hw1 hw2
      refine ⟨fun i hi => ?_, hcl.2.1⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; exact hw1
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; exact hw2
        · rw [hphi'_old i (by omega)]; exact hcl.1 i (by omega)
  have hep'_disj : ∀ e₁ (h₁ : e₁ < st'.edges.length) e₂ (h₂ : e₂ < st'.edges.length), e₁ ≠ e₂ →
      ∀ w, w ∈ (ep' e₁ h₁).support → w ≠ phi' (st'.edges[e₁]).1 → w ≠ phi' (st'.edges[e₁]).2.1 →
      w ∉ (ep' e₂ h₂).support := by
    intro e₁ h₁ e₂ h₂ hne w hw1 hne1 hne2 hw2
    have hint1 := hep'_int e₁ h₁ w hw1 hne1 hne2
    have hw_not_z : w ≠ z := by simpa [hphi'_z] using hint1.1 st.nv (by omega)
    have hw_not_y : w ≠ y := by simpa [hphi'_y] using hint1.1 (st.nv + 1) (by omega)
    have hw_not_old : ∀ i < st.nv, w ≠ ρ.phi i := fun i hi => by
      simpa [hphi'_old i hi] using hint1.1 i (by omega)
    have hparent : ∀ e (he : e < st'.edges.length), w ∈ (ep' e he).support →
        (∃ e0, ∃ h0 : e0 < m, w ∈ (ρ.epath e0 h0).support ∧
          (e = e0 ∨ (e = m ∧ e0 = u) ∨ (e = m + 1 ∧ e0 = a))) ∨
        (e = m + 2 ∧ w ∈ R.support) := by
      intro e he hws
      rw [hep'_supp] at hws
      rcases hed_idx e he with ⟨hem, heu, hea, _⟩ | ⟨heu, _⟩ | ⟨hea, _⟩ | ⟨hm0, _⟩ | ⟨hm1, _⟩ | ⟨hm2, _⟩
      · simp only [hem, heu, hea, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨e, hem, hws, Or.inl rfl⟩
      · rw [heu] at hws; simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu1_sub w hws, Or.inl heu⟩
      · rw [hea] at hws; simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨a, ha_lt_m, ha1_sub w hws, Or.inl hea⟩
      · rw [hm0] at hws; simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu2_sub w hws, Or.inr (Or.inl ⟨hm0, rfl⟩)⟩
      · rw [hm1] at hws
        simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨a, ha_lt_m, ha2_sub w hws, Or.inr (Or.inr ⟨hm1, rfl⟩)⟩
      · rw [hm2] at hws
        simp only [show ¬ m + 2 < m by omega, show ¬ m + 2 = m by omega, show ¬ m + 2 = m + 1 by omega,
            ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inr ⟨hm2, hws⟩
    rcases hparent e₁ h₁ hw1 with ⟨p1, hp1, hw_p1, hrel1⟩ | ⟨h1R, hw_R1⟩
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, hrel2⟩ | ⟨_, hw_R2⟩
      · by_cases hp_eq : p1 = p2
        · subst hp_eq
          rw [hep'_supp] at hw1 hw2
          rcases hrel1 with h1e | ⟨h1m, h1u⟩ | ⟨h1m, h1a⟩ <;>
            rcases hrel2 with h2e | ⟨h2m, h2u⟩ | ⟨h2m, h2a⟩
          · exact hne (h1e.trans h2e.symm)
          · rw [h1e, h2u] at hw1; rw [h2m] at hw2
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw1 hw2)
          · rw [h1e, h2a] at hw1; rw [h2m] at hw2
            simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_y (ha_disj w hw1 hw2)
          · rw [h1m] at hw1; rw [h2e, h1u] at hw2
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw2 hw1)
          · exact hne (h1m.trans h2m.symm)
          · exact hua_ne (h1u.symm.trans h2a)
          · rw [h1m] at hw1; rw [h2e, h1a] at hw2
            simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_y (ha_disj w hw2 hw1)
          · exact hua_ne (h2u.symm.trans h1a)
          · exact hne (h1m.trans h2m.symm)
        · have hwf1 := ρ.edges_wf p1 hp1
          exact ρ.epath_disj p1 hp1 p2 hp2 hp_eq w hw_p1
            (hw_not_old _ hwf1.1) (hw_not_old _ hwf1.2.1) hw_p2
      · exact (hR_int_clean w hw_R2 hw_not_z hw_not_y).2.2 p1 hp1 hw_p1
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, _⟩ | ⟨h2R, _⟩
      · exact (hR_int_clean w hw_R1 hw_not_z hw_not_y).2.2 p2 hp2 hw_p2
      · exact hne (h1R.trans h2R.symm)
  have hsum_tag : ∀ tg : ℕ, tg < 2 →
      ∑ e ∈ (Finset.range st'.edges.length).filter (fun e => (st'.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < st'.edges.length then (ep' e h).length else 0) =
      ∑ e ∈ (Finset.range m).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < m then (ρ.epath e h).length else 0) := by
    intro tg htg
    have hrange : Finset.range st'.edges.length = Finset.range (m + 3) := congrArg Finset.range hst'_len
    rw [hrange]
    have hgetD_tag : ∀ e < m + 3, (st'.edges.getD e (0,0,2)).2.2 =
        if e < m then (st.edges.getD e (0,0,2)).2.2
        else if e = m then utag else if e = m + 1 then atag else 2 := by
      intro e he
      have he' : e < st'.edges.length := by rw [hst'_len]; exact he
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
      rcases hed_idx e he' with ⟨hem, _, _, hv⟩ | ⟨heu, hv⟩ | ⟨hea, hv⟩ | ⟨hm0, hv⟩ | ⟨hm1, hv⟩ | ⟨hm2, hv⟩
      · rw [hv, if_pos hem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hem, Option.getD_some]
      · rw [hv, heu, if_pos hu_lt_m, hu_getD]
      · rw [hv, hea, if_pos ha_lt_m, ha_getD]
      · rw [hv, hm0, if_neg (by omega), if_pos rfl]
      · rw [hv, hm1, if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [hv, hm2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlast : (if ((st'.edges.getD (m + 2) (0,0,2)).2.2 == tg) = true then
        (if h : m + 2 < st'.edges.length then (ep' (m + 2) h).length else 0) else 0) = 0 := by
      rw [hgetD_tag (m + 2) (by omega)]
      simp only [show ¬ m + 2 < m by omega, show ¬ m + 2 = m by omega, show ¬ m + 2 = m + 1 by omega,
        ↓reduceIte, show (2 == tg) = false from beq_false_of_ne (by omega), Bool.false_eq_true]
    rw [hlast, add_zero]
    have hm1_term : (if ((st'.edges.getD (m + 1) (0,0,2)).2.2 == tg) = true then
        (if h : m + 1 < st'.edges.length then (ep' (m + 1) h).length else 0) else 0) =
        if atag == tg then pA2.length else 0 := by
      rw [hgetD_tag (m + 1) (by omega)]
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceIte]
      have hlt : m + 1 < st'.edges.length := by rw [hst'_len]; omega
      rw [dif_pos hlt, hep'_len (m + 1) hlt]
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte]
    have hm0_term : (if ((st'.edges.getD m (0,0,2)).2.2 == tg) = true then
        (if h : m < st'.edges.length then (ep' m h).length else 0) else 0) =
        if utag == tg then pU2.length else 0 := by
      rw [hgetD_tag m (by omega)]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hlt : m < st'.edges.length := by rw [hst'_len]; omega
      rw [dif_pos hlt, hep'_len m hlt]
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    rw [hm1_term, hm0_term]
    have hu_in : u ∈ Finset.range m := Finset.mem_range.mpr hu_lt
    have ha_in : a ∈ (Finset.range m).erase u := Finset.mem_erase.mpr ⟨hua_ne.symm, Finset.mem_range.mpr ha_lt⟩
    rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ ha_in,
        ← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ ha_in]
    have hrest_eq : ∑ e ∈ ((Finset.range m).erase u).erase a,
        (if (st'.edges.getD e (0,0,2)).2.2 == tg then
          (if h : e < st'.edges.length then (ep' e h).length else 0) else 0) =
        ∑ e ∈ ((Finset.range m).erase u).erase a,
          (if (st.edges.getD e (0,0,2)).2.2 == tg then
            (if h : e < m then (ρ.epath e h).length else 0) else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hea, he'⟩ := Finset.mem_erase.mp he
      obtain ⟨heu, hem⟩ := Finset.mem_erase.mp he'
      have hem' : e < m := Finset.mem_range.mp hem
      have hel : e < st'.edges.length := by rw [hst'_len]; omega
      rw [hgetD_tag e (by omega), if_pos hem', dif_pos hel, dif_pos hem',
        hep'_len e hel, dif_pos hem', if_neg heu, if_neg hea]
    rw [hrest_eq]
    have hu_lt' : u < st'.edges.length := by rw [hst'_len]; omega
    have ha_lt' : a < st'.edges.length := by rw [hst'_len]; omega
    rw [hgetD_tag u (by omega), if_pos hu_lt, hu_getD, dif_pos hu_lt', dif_pos hu_lt,
        hep'_len u hu_lt', dif_pos hu_lt, if_pos rfl,
        hgetD_tag a (by omega), if_pos ha_lt, ha_getD, dif_pos ha_lt', dif_pos ha_lt,
        hep'_len a ha_lt', dif_pos ha_lt, if_neg hua_ne.symm, if_pos rfl]
    split_ifs <;> omega
  exact {
    phi := phi'
    phi_inj := hphi'_inj
    edges_wf := hedges_wf'
    epath := ep'
    epath_isPath := hep'_isPath
    epath_pos := hep'_pos
    epath_int := hep'_int
    epath_disj := hep'_disj
    sum_C := (hsum_tag 0 (by omega)).trans ρ.sum_C
    sum_D := (hsum_tag 1 (by omega)).trans ρ.sum_D
    rverts_wf := by
      intro w hw
      rw [hst'_rv, List.mem_append] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · have := ρ.rverts_wf w hw
        exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_old w this.1]; exact this.2⟩
      · exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_z]; exact hz_not_X⟩
      · exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_y]; exact hy_not_X⟩
    rverts_nonempty := by rw [hst'_rv]; simp
    phi_X_or_rv := by
      intro i hi
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · right; subst h1; rw [hst'_rv]; simp
      · by_cases h2 : i = st.nv + 1
        · right; subst h2; rw [hst'_rv]; simp
        · rw [hphi'_old i (by omega)]
          rcases ρ.phi_X_or_rv i (by omega) with hX | hrv
          · exact Or.inl hX
          · right; rw [hst'_rv]; exact List.mem_append_left _ hrv
  }

/-! ## Section 4: Isomorphism Pullback (`iso_pullback`) -/

lemma list_bijection_of_range_subset (l : List ℕ) (n : ℕ)
    (hlen : l.length = n) (hcov : ∀ v < n, v ∈ l) :
    (∀ i < n, l.getD i n < n) ∧ (∀ i < n, ∀ j < n, l.getD i n = l.getD j n → i = j) := by
  have hsub : Finset.range n ⊆ l.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hcov v (Finset.mem_range.mp hv))
  have hcard_ge : n ≤ l.toFinset.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hcard_le : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hcard_eq : l.toFinset.card = l.length := by omega
  have hnod : l.Nodup := nodup_of_toFinset_card_eq l hcard_eq
  have heq_set : l.toFinset = Finset.range n :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range]; omega)).symm
  have hlt : ∀ i (hi : i < n), l[i]'(by omega) < n := by
    intro i hi
    have hm : l[i]'(by omega) ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [heq_set, Finset.mem_range] at hm
    exact hm
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hlt i hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hij
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij)

noncomputable def iso_pullback {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st1 st2 : GState} (ρ : Realization G' L X st1)
    (swapCD : Bool) (vmapInv emapInv : List ℕ)
    (hiso : checkIso st1 st2 swapCD vmapInv emapInv = true) :
    Realization G' L X st2 := by
  unfold checkIso at hiso
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hiso
  rcases hiso with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnv, hed_len⟩, hvlen⟩, helen⟩, hvcov⟩, hecov⟩, hedge_ok⟩,
    hrv2⟩, hrv2_rev⟩, hrv2_ne⟩, _⟩, _⟩, _⟩, _⟩
  obtain ⟨hv_lt, hv_inj⟩ := list_bijection_of_range_subset vmapInv st1.nv (by omega) hvcov
  obtain ⟨he_lt, he_inj⟩ := list_bijection_of_range_subset emapInv st1.edges.length (by omega) hecov
  have hv_lt2 : ∀ w < st2.nv, vmapInv.getD w st1.nv < st1.nv := fun w hw => hv_lt w (by omega)
  have he_lt2 : ∀ j < st2.edges.length, emapInv.getD j 0 < st1.edges.length := by
    intro j hj
    have h1 := he_lt j (by omega)
    have hlen_eq : j < emapInv.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_eq, Option.getD_some] at h1 ⊢
    exact h1
  have he_inj2 : ∀ j₁ < st2.edges.length, ∀ j₂ < st2.edges.length,
      emapInv.getD j₁ 0 = emapInv.getD j₂ 0 → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ hij
    apply he_inj j₁ (by omega) j₂ (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hij ⊢
    exact hij
  have hed_spec : ∀ j (hj : j < st2.edges.length),
      let a2 := (st2.edges[j]).1
      let b2 := (st2.edges[j]).2.1
      let tag2 := (st2.edges[j]).2.2
      let i := emapInv.getD j 0
      let hi : i < st1.edges.length := he_lt2 j hj
      a2 < st2.nv ∧ b2 < st2.nv ∧ a2 ≠ b2 ∧
      (st1.edges[i]).2.2 = (if swapCD = true ∧ tag2 < 2 then 1 - tag2 else tag2) ∧
      ((vmapInv.getD a2 st1.nv = (st1.edges[i]).1 ∧ vmapInv.getD b2 st1.nv = (st1.edges[i]).2.1) ∨
       (vmapInv.getD a2 st1.nv = (st1.edges[i]).2.1 ∧ vmapInv.getD b2 st1.nv = (st1.edges[i]).1)) := by
    intro j hj
    have h := hedge_ok j hj
    have hg2 : st2.edges.getD j (0, 0, 2) = st2.edges[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hi := he_lt2 j hj
    have hg1 : st1.edges.getD (emapInv.getD j 0) (0, 0, 2) = st1.edges[emapInv.getD j 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hg2, hg1] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  let phi2 : ℕ → V := fun w => ρ.phi (vmapInv.getD w st1.nv)
  let ep2 : (j : ℕ) → (hj : j < st2.edges.length) →
      G'.Walk (phi2 (st2.edges[j]).1) (phi2 (st2.edges[j]).2.1) := fun j hj =>
    let i := emapInv.getD j 0
    let hi : i < st1.edges.length := he_lt2 j hj
    if hdir : vmapInv.getD (st2.edges[j]).1 st1.nv = (st1.edges[i]).1 ∧
              vmapInv.getD (st2.edges[j]).2.1 st1.nv = (st1.edges[i]).2.1 then
      (ρ.epath i hi).copy (by dsimp only [phi2]; rw [hdir.1]) (by dsimp only [phi2]; rw [hdir.2])
    else
      (ρ.epath i hi).reverse.copy
        (by dsimp only [phi2]; rw [((hed_spec j hj).2.2.2.2.resolve_left hdir).1])
        (by dsimp only [phi2]; rw [((hed_spec j hj).2.2.2.2.resolve_left hdir).2])
  have hep2_len : ∀ j (hj : j < st2.edges.length),
      (ep2 j hj).length = (ρ.epath (emapInv.getD j 0) (he_lt2 j hj)).length := by
    intro j hj; dsimp only [ep2]; split_ifs <;> simp
  have hep2_supp : ∀ j (hj : j < st2.edges.length) z,
      z ∈ (ep2 j hj).support ↔ z ∈ (ρ.epath (emapInv.getD j 0) (he_lt2 j hj)).support := by
    intro j hj z; dsimp only [ep2]; split_ifs <;> simp
  have hsum_cd : ∀ tg : ℕ, tg < 2 →
      ∑ j ∈ (Finset.range st2.edges.length).filter (fun j => (st2.edges.getD j (0,0,2)).2.2 == tg),
        (if h : j < st2.edges.length then (ep2 j h).length else 0) = L := by
    intro tg htg
    let tg1 := if swapCD then 1 - tg else tg
    have htg1 : tg1 = 0 ∨ tg1 = 1 := by
      cases swapCD <;> simp only [tg1, ↓reduceIte, Bool.false_eq_true] <;> omega
    have hbij : ∑ j ∈ (Finset.range st2.edges.length).filter (fun j => (st2.edges.getD j (0,0,2)).2.2 == tg),
        (if h : j < st2.edges.length then (ep2 j h).length else 0) =
        ∑ i ∈ (Finset.range st1.edges.length).filter (fun i => (st1.edges.getD i (0,0,2)).2.2 == tg1),
        (if h : i < st1.edges.length then (ρ.epath i h).length else 0) := by
      refine Finset.sum_bij (fun j _ => emapInv.getD j 0) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hj ⊢
        have hi := he_lt2 j hj.1
        refine ⟨hi, ?_⟩
        have hs := (hed_spec j hj.1).2.2.2.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some] at hj
        rw [hj.2]
        cases swapCD <;> simp [tg1, htg]
      · intro j₁ h₁ j₂ h₂ hij
        exact he_inj2 j₁ (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1)
          j₂ (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1) hij
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hi
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp (hecov i hi.1)
        have hj2 : j < st2.edges.length := by omega
        have hej : emapInv.getD j 0 = i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some, hj_eq]
        refine ⟨j, ?_, hej⟩
        simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
        refine ⟨hj2, ?_⟩
        have hs := (hed_spec j hj2).2.2.2.1
        have hg1 : st1.edges[emapInv.getD j 0]'(he_lt2 j hj2) = st1.edges[i]'hi.1 := by congr 1
        rw [hg1] at hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1, Option.getD_some] at hi
        rw [hi.2] at hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
        cases swapCD <;> simp only [tg1, ↓reduceIte, Bool.false_eq_true, true_and, false_and] at hs ⊢
        · exact hs.symm
        · split_ifs at hs <;> omega
      · intro j hj
        have hj' : j < st2.edges.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rw [dif_pos hj', dif_pos (he_lt2 j hj'), hep2_len j hj']
    rw [hbij]
    rcases htg1 with h0 | h1
    · rw [h0]; exact ρ.sum_C
    · rw [h1]; exact ρ.sum_D
  exact {
    phi := phi2
    phi_inj := fun w₁ h₁ w₂ h₂ heq =>
      hv_inj w₁ (by omega) w₂ (by omega) (ρ.phi_inj _ (hv_lt2 w₁ h₁) _ (hv_lt2 w₂ h₂) heq)
    edges_wf := fun j hj => let s := hed_spec j hj; ⟨s.1, s.2.1, s.2.2.1⟩
    epath := ep2
    epath_isPath := fun j hj => by
      dsimp only [ep2]
      split_ifs <;> first
        | exact isPath_copy (ρ.epath_isPath _ _) _ _
        | exact isPath_copy (ρ.epath_isPath _ _).reverse _ _
    epath_pos := fun j hj => by rw [hep2_len]; exact ρ.epath_pos _ _
    epath_int := fun j hj z hzs hz1 hz2 => by
      rw [hep2_supp] at hzs
      have hs := (hed_spec j hj).2.2.2.2
      have hne_both : z ≠ ρ.phi (st1.edges[emapInv.getD j 0]'(he_lt2 j hj)).1 ∧
                      z ≠ ρ.phi (st1.edges[emapInv.getD j 0]'(he_lt2 j hj)).2.1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hz1, h2 ▸ hz2⟩
        · exact ⟨h2 ▸ hz2, h1 ▸ hz1⟩
      have hint := ρ.epath_int _ (he_lt2 j hj) z hzs hne_both.1 hne_both.2
      exact ⟨fun w hw => hint.1 _ (hv_lt2 w hw), hint.2⟩
    epath_disj := fun j₁ h₁ j₂ h₂ hne z hzs hz1 hz2 hzs2 => by
      rw [hep2_supp] at hzs hzs2
      have hs := (hed_spec j₁ h₁).2.2.2.2
      have hne_both : z ≠ ρ.phi (st1.edges[emapInv.getD j₁ 0]'(he_lt2 j₁ h₁)).1 ∧
                      z ≠ ρ.phi (st1.edges[emapInv.getD j₁ 0]'(he_lt2 j₁ h₁)).2.1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hz1, h2 ▸ hz2⟩
        · exact ⟨h2 ▸ hz2, h1 ▸ hz1⟩
      have hi_ne : emapInv.getD j₁ 0 ≠ emapInv.getD j₂ 0 := fun h => hne (he_inj2 j₁ h₁ j₂ h₂ h)
      exact ρ.epath_disj _ (he_lt2 j₁ h₁) _ (he_lt2 j₂ h₂) hi_ne z hzs hne_both.1 hne_both.2 hzs2
    sum_C := hsum_cd 0 (by omega)
    sum_D := hsum_cd 1 (by omega)
    rverts_wf := fun w hw => ⟨(hrv2 w hw).1, (ρ.rverts_wf _ (hrv2 w hw).2).2⟩
    rverts_nonempty := hrv2_ne
    phi_X_or_rv := fun w hw => by
      rcases ρ.phi_X_or_rv _ (hv_lt2 w hw) with hX | hrv1
      · exact Or.inl hX
      · right
        rcases hrv2_rev w hw with hnot | hmem
        · exact absurd hrv1 hnot
        · exact hmem
  }

/-! ## Section 5: Universal-Vertex Graph `liftGraph` and Longest-Cycle Reduction -/

def liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

lemma liftGraph_connected_compl {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKConnected G k)
    (S : Finset (Option (Fin n))) (hS : S.card ≤ k) :
    ((liftGraph G).induce (S : Set (Option (Fin n)))ᶜ).Connected := by
  classical
  by_cases hnone : none ∈ S
  · let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => some i ∈ S)
    have hS0_card : S0.card < k := by
      have hinj : S0.image some ⊆ S.erase none := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact Finset.mem_erase.mpr ⟨Option.some_ne_none i, (Finset.mem_filter.mp hi).2⟩
      have h1 : S0.card = (S0.image some).card := (Finset.card_image_of_injective _ (Option.some_injective (Fin n))).symm
      have h2 := Finset.card_le_card hinj
      rw [Finset.card_erase_of_mem hnone] at h2
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨none, hnone⟩
      omega
    have hconn0 := hG.2 S0 hS0_card
    have hne : Nonempty ↥((S : Set (Option (Fin n)))ᶜ) := by
      obtain ⟨⟨v, hv⟩⟩ := hconn0.nonempty
      refine ⟨⟨some v, fun hs => hv ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs⟩
    refine ⟨fun x y => ?_⟩
    rcases x with ⟨_ | u, hu⟩
    · exact (hu hnone).elim
    · rcases y with ⟨_ | v, hv⟩
      · exact (hv hnone).elim
      · have hu0 : u ∉ S0 := fun h => hu (Finset.mem_filter.mp h).2
        have hv0 : v ∉ S0 := fun h => hv (Finset.mem_filter.mp h).2
        obtain ⟨w⟩ := hconn0.preconnected ⟨u, hu0⟩ ⟨v, hv0⟩
        let f : G.induce (S0 : Set (Fin n))ᶜ →g (liftGraph G).induce (S : Set (Option (Fin n)))ᶜ :=
          ⟨fun a => ⟨some a.1, fun hs => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩,
           fun hab => hab⟩
        exact ⟨w.map f⟩
  · have hne : Nonempty ↥((S : Set (Option (Fin n)))ᶜ) := ⟨⟨none, hnone⟩⟩
    refine ⟨fun x y => ?_⟩
    have hto : ∀ a : ↥((S : Set (Option (Fin n)))ᶜ),
        ((liftGraph G).induce (S : Set (Option (Fin n)))ᶜ).Reachable a ⟨none, hnone⟩ := by
      rintro ⟨_ | u, hu⟩
      · exact Reachable.refl _
      · exact Adj.reachable (by trivial)
    exact (hto x).trans (hto y).symm

lemma liftPath_toCycle {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (hp : p.IsPath) (hlen : 1 ≤ p.length) :
    ∃ C : (liftGraph G).Walk none none,
      C.IsCycle ∧ C.length = p.length + 2 ∧
      C.support.toFinset = insert none (p.support.toFinset.image some) := by
  classical
  let f : G →g liftGraph G := ⟨some, fun h => h⟩
  let pm : (liftGraph G).Walk (some a) (some b) := p.map f
  have hpm_path : pm.IsPath := (Walk.isPath_map_iff_of_injective (Option.some_injective (Fin n))).mpr hp
  have hnone_not : (none : Option (Fin n)) ∉ pm.support := by
    intro h; rw [Walk.support_map, List.mem_map] at h
    obtain ⟨_, _, hc⟩ := h; cases hc
  have h_bn : (liftGraph G).Adj (some b) none := trivial
  have h_na : (liftGraph G).Adj none (some a) := trivial
  let q : (liftGraph G).Walk (some a) none := pm.concat h_bn
  have hq_path : q.IsPath := hpm_path.concat hnone_not h_bn
  let C : (liftGraph G).Walk none none := Walk.cons h_na q
  have hC_len : C.length = p.length + 2 := by
    dsimp only [C, q, pm]
    rw [Walk.length_cons, Walk.length_concat, Walk.length_map]
  have hC_cyc : C.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    dsimp only [C]; rw [Walk.tail_cons]; exact (isPath_copy_iff _ _).mpr hq_path
  have hC_supp : C.support.toFinset = insert none (p.support.toFinset.image some) := by
    ext x
    dsimp only [C, q, pm]
    rw [List.mem_toFinset, Walk.support_cons, Walk.support_concat, Walk.support_map]
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro (rfl | ⟨u, hu, rfl⟩ | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
  exact ⟨C, hC_cyc, hC_len, hC_supp⟩

lemma unlift_path_aux {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Option (Fin n)} (w : (liftGraph G).Walk u v) (x y : Fin n),
      u = some x → v = some y → (none : Option (Fin n)) ∉ w.support →
      ∃ p : G.Walk x y, p.length = w.length ∧ p.support.map some = w.support := by
  intro u v w
  induction w with
  | nil =>
    intro x y hx hy _
    cases hx.symm.trans hy
    exact ⟨Walk.nil, rfl, by simp [hx]⟩
  | @cons u1 u2 u3 hadj rest ih =>
    intro x y hx hy hnone
    subst hx
    cases u2 with
    | none =>
      exfalso; apply hnone
      simp [Walk.support_cons]
    | some z =>
      have hnone' : none ∉ rest.support := fun h => hnone (List.mem_cons_of_mem _ h)
      obtain ⟨p', hp'_len, hp'_supp⟩ := ih z y rfl hy hnone'
      have hadj' : G.Adj x z := hadj
      exact ⟨Walk.cons hadj' p', by rw [Walk.length_cons, Walk.length_cons, hp'_len],
        by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp'_supp]⟩

lemma unlift_path {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin n} (w : (liftGraph G).Walk (some x) (some y))
    (hnone : (none : Option (Fin n)) ∉ w.support) :
    ∃ p : G.Walk x y, p.length = w.length ∧ p.support.map some = w.support :=
  unlift_path_aux w x y rfl rfl hnone

lemma liftGraph_cycle_le {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {p : G.Walk a b} (hp : IsLongestPath G p)
    (v : Option (Fin n)) (E : (liftGraph G).Walk v v) (hE : E.IsCycle) :
    E.length ≤ p.length + 2 := by
  by_cases hnone : (none : Option (Fin n)) ∈ E.support
  · let E' := E.rotate none hnone
    have hE' : E'.IsCycle := hE.rotate _
    have hE'_len : E'.length = E.length := Walk.length_rotate E none hnone
    have h3 : 3 ≤ E'.length := hE'.three_le_length
    cases hE'_eq : E' with
    | nil => rw [hE'_eq] at h3; simp at h3
    | @cons _ w1 _ h1 rest =>
      cases w1 with
      | none => exact absurd h1 ((liftGraph G).loopless.irrefl none)
      | some x =>
        have hrest_path : rest.IsPath := by
          have ht := hE'.isPath_tail
          rw [hE'_eq, Walk.tail_cons] at ht
          exact (isPath_copy_iff _ _).mp ht
        have hrest_pos : 2 ≤ rest.length := by
          rw [hE'_eq, Walk.length_cons] at h3; omega
        have hrest_ne : ¬ rest.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        let q := rest.dropLast
        have hq_path : q.IsPath := hrest_path.dropLast
        have hq_len : q.length = rest.length - 1 := Walk.length_dropLast rest
        have hpen : rest.penultimate ≠ none := by
          intro hpn
          have h := rest.adj_penultimate hrest_ne
          rw [hpn] at h
          exact h
        cases hpen_eq : rest.penultimate with
        | none => exact absurd hpen_eq hpen
        | some y =>
          let q' : (liftGraph G).Walk (some x) (some y) := q.copy rfl hpen_eq
          have hq'_not_none : (none : Option (Fin n)) ∉ q'.support := by
            intro hmem
            rw [Walk.support_copy] at hmem
            have hnod := hrest_path.support_nodup
            rw [← Walk.support_dropLast_concat hrest_ne, List.nodup_append'] at hnod
            exact List.disjoint_left.mp hnod.2.2 hmem (List.mem_singleton_self none)
          obtain ⟨q0, hq0_len, hq0_supp⟩ := unlift_path q' hq'_not_none
          have hq0_path : q0.IsPath := by
            rw [Walk.isPath_def]
            have hnod : (q0.support.map some).Nodup := by
              rw [hq0_supp, Walk.support_copy]; exact hq_path.support_nodup
            exact List.Nodup.of_map some hnod
          have hle := hp.2 x y q0 hq0_path
          have hlen_calc : q0.length = E.length - 2 := by
            rw [hq0_len, Walk.length_copy, hq_len]
            rw [hE'_eq, Walk.length_cons] at hE'_len
            omega
          omega
  · cases v with
    | none => exact absurd E.start_mem_support hnone
    | some x =>
      let q := E.dropLast
      have hq_path : q.IsPath := hE.isPath_dropLast
      have hq_not_none : none ∉ q.support := fun h => hnone (by
        rw [← Walk.support_dropLast_concat hE.not_nil]
        exact List.mem_append_left _ h)
      cases hpen : E.penultimate with
      | none =>
        have hm : E.penultimate ∈ E.support := by
          rw [← Walk.support_dropLast_concat hE.not_nil]
          exact List.mem_append_left _ E.dropLast.end_mem_support
        exact absurd (hpen ▸ hm) hnone
      | some y =>
        let q' : (liftGraph G).Walk (some x) (some y) := q.copy rfl hpen
        have hq'_not_none : none ∉ q'.support := by rw [Walk.support_copy]; exact hq_not_none
        obtain ⟨q0, hq0_len, hq0_supp⟩ := unlift_path q' hq'_not_none
        have hq0_path : q0.IsPath := by
          rw [Walk.isPath_def]
          have hnod : (q0.support.map some).Nodup := by
            rw [hq0_supp, Walk.support_copy]; exact hq_path.support_nodup
          exact List.Nodup.of_map some hnod
        have hle := hp.2 x y q0 hq0_path
        have hlen_calc : q0.length = E.length - 1 := by
          rw [hq0_len, Walk.length_copy, Walk.length_dropLast]
        have h3 := hE.three_le_length
        omega

lemma path_meeting_self {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {a b c d : Fin n} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath G p) (hq : IsLongestPath G q) :
    ∃ v, v ∈ p.support ∧ v ∈ q.support := by
  classical
  by_contra hn
  have hsep (v) : v ∈ p.support → v ∈ q.support → False := fun hp' hq' => hn ⟨v, hp', hq'⟩
  let HasBridge (L : ℕ) := ∃ x ∈ p.support, ∃ y ∈ q.support, ∃ r : G.Walk x y,
    r.IsPath ∧ r.length = L
  have hBridge : ∃ L, HasBridge L := by
    obtain ⟨r, hr⟩ := hG.exists_isPath a c
    exact ⟨r.length, a, p.start_mem_support, c, q.start_mem_support, r, hr, rfl⟩
  obtain ⟨x, hx, y, hy, r, hr, hlen⟩ := Nat.find_spec hBridge
  have first (v) (hv : v ∈ r.support) (hv' : v ∈ p.support) : v = x := by
    by_contra hne
    have hMin := Nat.find_min' hBridge ⟨v, hv', y, hy, r.dropUntil v hv, hr.dropUntil hv, rfl⟩
    have := Walk.length_dropUntil_lt_length hv hne
    omega
  have last (v) (hv : v ∈ r.support) (hv' : v ∈ q.support) : v = y := by
    by_contra hne
    have hMin := Nat.find_min' hBridge ⟨x, hx, v, hv', r.takeUntil v hv, hr.takeUntil hv, rfl⟩
    have := Walk.length_takeUntil_lt_length hv hne
    omega
  have longHalf : ∀ {u v w : Fin n} (t : G.Walk u v), t.IsPath → w ∈ t.support →
      ∃ (s : Fin n) (h : G.Walk s w), h.IsPath ∧ h.support ⊆ t.support ∧ t.length ≤ 2 * h.length := by
    intro u v w t ht hw
    let l := t.takeUntil w hw
    let r' := t.dropUntil w hw
    have hlen' : l.length + r'.length = t.length := by
      rw [← Walk.length_append, t.take_spec hw]
    by_cases hcmp : r'.length ≤ l.length
    · exact ⟨u, l, ht.takeUntil hw, t.support_takeUntil_subset_support hw, by omega⟩
    · exact ⟨v, r'.reverse, (ht.dropUntil hw).reverse,
        fun z hz => t.support_dropUntil_subset_support hw (List.mem_reverse.mp (Walk.support_reverse r' ▸ hz)),
        by rw [Walk.length_reverse]; omega⟩
  have papp : ∀ {u v w : Fin n} {p1 : G.Walk u v} {p2 : G.Walk v w},
      p1.IsPath → p2.IsPath → (∀ z, z ∈ p1.support → z ∈ p2.support → z = v) → (p1.append p2).IsPath := by
    intro u v w p1 p2 hp1 hp2 hdis
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨hp1.support_nodup, hp2.support_nodup.tail, List.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
    have he := hdis z hz1 (List.mem_of_mem_tail hz2)
    have hnod := hp2.support_nodup
    rw [← p2.cons_tail_support, List.nodup_cons] at hnod
    exact hnod.1 (he ▸ hz2)
  obtain ⟨u, l, hl, hlsub, hlLen⟩ := longHalf p hp.1 hx
  obtain ⟨v, t, ht, htsub, htLen⟩ := longHalf q hq.1 hy
  have hlr : (l.append r).IsPath := papp hl hr (fun z hz hz' => first z hz' (hlsub hz))
  have hNew : ((l.append r).append t.reverse).IsPath := by
    refine papp hlr ht.reverse (fun z hz hz' => ?_)
    rw [Walk.support_reverse] at hz'
    have hzq := htsub (List.mem_reverse.mp hz')
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact (hsep z (hlsub hz) hzq).elim
    · exact last z hz hzq
  have hxy : x ≠ y := fun e => hsep y (e ▸ hx) hy
  have hrLen := Walk.not_nil_iff_lt_length.mp (r.not_nil_of_ne hxy)
  have hpq := hq.2 a b p hp.1
  have hMax := hp.2 u v _ hNew
  simp only [Walk.length_append, Walk.length_reverse] at hMax
  omega

/-! ## Section 6: Cycle Decomposition into `step1State` and `D_4` Canonicalization -/

lemma getVert_take_le {V : Type*} {G' : SimpleGraph V} {u v : V}
    (w : G'.Walk u v) {m k : ℕ} (hm : m ≤ w.length) (hk : k ≤ m) :
    (w.take m).getVert k = w.getVert k := by
  have hk1 : k ≤ (w.take m).length := by rw [Walk.take_length]; omega
  rw [Walk.getVert_eq_support_getElem _ hk1, Walk.getVert_eq_support_getElem _ (hk.trans hm)]
  simp [Walk.support_take]

lemma getVert_drop_eq {V : Type*} {G' : SimpleGraph V} {u v : V}
    (w : G'.Walk u v) : ∀ {i k : ℕ}, i ≤ w.length → (w.drop i).getVert k = w.getVert (i + k) := by
  induction w with
  | nil =>
    intro i k hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [Walk.drop_zero]
  | cons h p ih =>
    intro i k hi
    cases i with
    | zero => simp [Walk.drop_zero]
    | succ i' =>
      simp only [Walk.drop, Nat.succ_add, Walk.getVert_cons_succ]
      exact ih (by simp at hi; omega)

lemma getVert_drop_take {V : Type*} {G' : SimpleGraph V} {u v : V}
    (w : G'.Walk u v) {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) (hk : k ≤ j - i) :
    ((w.drop i).take (j - i)).getVert k = w.getVert (i + k) := by
  have hm : j - i ≤ (w.drop i).length := by rw [Walk.drop_length]; omega
  rw [getVert_take_le (w.drop i) hm hk, getVert_drop_eq w (hij.trans hj)]

lemma subwalk_of_cycle {V : Type*} {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) {i j : ℕ} (hij : i < j) (hj : j ≤ C.length)
    (hstrict : 0 < i ∨ j < C.length) :
    ∃ sw : G'.Walk (C.getVert i) (C.getVert j),
      sw.IsPath ∧ sw.length = j - i ∧
      (∀ z, z ∈ sw.support ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ C.getVert m = z) := by
  by_cases hi0 : i = 0
  · subst hi0
    have hjL : j < C.length := hstrict.resolve_left (by omega)
    let raw := C.take j
    have hraw_len : raw.length = j := by simp only [raw, Walk.take_length]; omega
    let sw : G'.Walk (C.getVert 0) (C.getVert j) := raw.copy C.getVert_zero.symm rfl
    refine ⟨sw, isPath_copy (hC.isPath_take hjL) _ _, by simp [sw, hraw_len], fun z => ?_⟩
    rw [Walk.support_copy, Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk_eq, hk_le⟩
      rw [hraw_len] at hk_le
      refine ⟨k, Nat.zero_le k, hk_le, ?_⟩
      rw [← getVert_take_le C hj hk_le]; exact hk_eq
    · rintro ⟨m, _, hmj, hm_eq⟩
      refine ⟨m, ?_, by rw [hraw_len]; omega⟩
      rw [getVert_take_le C hj hmj]; exact hm_eq
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    let raw := (C.drop i).take (j - i)
    have hraw_len : raw.length = j - i := by
      simp only [raw, Walk.take_length, Walk.drop_length]; omega
    have hraw_path : raw.IsPath := (hC.isPath_drop hi_pos).take (j - i)
    have hend : (C.drop i).getVert (j - i) = C.getVert j := by
      rw [getVert_drop_eq C (hij.le.trans hj), Nat.add_sub_of_le hij.le]
    let sw : G'.Walk (C.getVert i) (C.getVert j) := raw.copy rfl hend
    refine ⟨sw, isPath_copy hraw_path _ _, by simp [sw, hraw_len], fun z => ?_⟩
    rw [Walk.support_copy, Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk_eq, hk_le⟩
      rw [hraw_len] at hk_le
      refine ⟨i + k, by omega, by omega, ?_⟩
      rw [← getVert_drop_take C hij.le hj hk_le]
      exact hk_eq
    · rintro ⟨m, hmi, hmj, hm_eq⟩
      refine ⟨m - i, ?_, by rw [hraw_len]; omega⟩
      rw [getVert_drop_take C hij.le hj (by omega), Nat.add_sub_of_le hmi]
      exact hm_eq

lemma filter_range_sorted (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter P

lemma pairwise_lt_getElem {l : List ℕ} (hp : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
    l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hp a b ha hb hab

lemma cycle_getVert_inj_range {V : Type*} {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (heq : C.getVert i = C.getVert j) : i = j :=
  hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq

lemma cycle_mem_support_iff_lt {V : Type*} {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) (z : V) :
    z ∈ C.support ↔ ∃ m < C.length, C.getVert m = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨m, hm_eq, hm_le⟩
    by_cases hlt : m < C.length
    · exact ⟨m, hlt, hm_eq⟩
    · have hmeq : m = C.length := by omega
      subst hmeq
      refine ⟨0, by have := hC.three_le_length; omega, ?_⟩
      simpa using hm_eq
  · rintro ⟨m, hlt, hm_eq⟩
    exact ⟨m, hm_eq, hlt.le⟩

lemma cycle_X_indices {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) (X : Finset V)
    (hX_sub : ∀ x ∈ X, x ∈ C.support) (hu0 : u0 ∉ X) :
    let idx := (List.range C.length).filter (fun m => decide (C.getVert m ∈ X))
    idx.Pairwise (· < ·) ∧ idx.length = X.card ∧
    (∀ m ∈ idx, 0 < m ∧ m < C.length ∧ C.getVert m ∈ X) ∧
    (∀ x ∈ X, ∃ r < idx.length, C.getVert (idx.getD r 0) = x) := by
  intro idx
  have hpair : idx.Pairwise (· < ·) := filter_range_sorted C.length _
  have hnod : idx.Nodup := hpair.imp ne_of_lt
  have hmem : ∀ m, m ∈ idx ↔ m < C.length ∧ C.getVert m ∈ X := by
    intro m; simp [idx]
  have hprops : ∀ m ∈ idx, 0 < m ∧ m < C.length ∧ C.getVert m ∈ X := by
    intro m hm
    obtain ⟨hlt, hx⟩ := (hmem m).mp hm
    refine ⟨?_, hlt, hx⟩
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hx; exact hu0 hx
  have himg : idx.toFinset.image C.getVert = X := by
    ext z
    simp only [Finset.mem_image, List.mem_toFinset, hmem]
    constructor
    · rintro ⟨m, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hz
      obtain ⟨m, hm_lt, hm_eq⟩ := (cycle_mem_support_iff_lt C hC z).mp (hX_sub z hz)
      exact ⟨m, ⟨hm_lt, hm_eq.symm ▸ hz⟩, hm_eq⟩
  have hcard : idx.length = X.card := by
    rw [← himg, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnod]
    intro a ha b hb hab
    simp only [Finset.mem_coe, List.mem_toFinset, hmem] at ha hb
    exact cycle_getVert_inj_range C hC ha.1 hb.1 hab
  have hsurj : ∀ x ∈ X, ∃ r < idx.length, C.getVert (idx.getD r 0) = x := by
    intro x hx
    rw [← himg, Finset.mem_image] at hx
    obtain ⟨m, hm_mem, hm_eq⟩ := hx
    rw [List.mem_toFinset] at hm_mem
    obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hm_mem
    refine ⟨r, hr_lt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some, hr_eq, hm_eq]
  exact ⟨hpair, hcard, hprops, hsurj⟩

lemma cycle_pts_decomp {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) (X : Finset V)
    (hX_sub : ∀ x ∈ X, x ∈ C.support) (hu0 : u0 ∉ X) (hX2 : 2 ≤ X.card) :
    let t := X.card
    let idx := (List.range C.length).filter (fun m => decide (C.getVert m ∈ X))
    let pts := 0 :: idx ++ [C.length]
    pts.length = t + 2 ∧
    pts.getD 0 0 = 0 ∧
    pts.getD (t + 1) 0 = C.length ∧
    (∀ r < t, pts.getD (r + 1) 0 = idx.getD r 0) ∧
    (∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0 ∧ pts.getD (i + 1) 0 ≤ C.length ∧
      (0 < pts.getD i 0 ∨ pts.getD (i + 1) 0 < C.length)) ∧
    (∑ i ∈ Finset.range (t + 1), (pts.getD (i + 1) 0 - pts.getD i 0) = C.length) := by
  intro t idx pts
  obtain ⟨hpair, hcard, hprops, _⟩ := cycle_X_indices C hC X hX_sub hu0
  change idx.Pairwise (· < ·) at hpair
  change idx.length = t at hcard
  change ∀ m ∈ idx, 0 < m ∧ m < C.length ∧ C.getVert m ∈ X at hprops
  have hplen : pts.length = t + 2 := by simp [pts, hcard]
  have hp0 : pts.getD 0 0 = 0 := by simp [pts]
  have hplast : pts.getD (t + 1) 0 = C.length := by
    have h1 : pts[t + 1]'(by omega) = C.length := by
      simp only [pts, List.cons_append]
      rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
      simp [hcard]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, h1]
  have hpmid : ∀ r < t, pts.getD (r + 1) 0 = idx.getD r 0 := by
    intro r hr
    have h1 : pts[r + 1]'(by omega) = idx[r]'(by omega) := by
      simp only [pts, List.cons_append]
      rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, h1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hstep : ∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0 ∧ pts.getD (i + 1) 0 ≤ C.length ∧
      (0 < pts.getD i 0 ∨ pts.getD (i + 1) 0 < C.length) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [hp0, hpmid 0 (by omega)]
      have hm := hprops (idx.getD 0 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _)
      exact ⟨hm.1, hm.2.1.le, Or.inr hm.2.1⟩
    · by_cases hit : i = t
      · subst hit
        rw [hplast]
        have hidx_eq : t - 1 + 1 = t := by omega
        have hm := hprops (idx.getD (t - 1) 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _)
        have hpt_t : pts.getD t 0 = idx.getD (t - 1) 0 := by
          have := hpmid (t - 1) (by omega)
          rwa [hidx_eq] at this
        rw [hpt_t]
        exact ⟨hm.2.1, le_rfl, Or.inl hm.1⟩
      · have h1 : i - 1 < t := by omega
        have h2 : i < t := by omega
        have hp_i : pts.getD i 0 = idx.getD (i - 1) 0 := by
          have := hpmid (i - 1) h1
          rwa [show i - 1 + 1 = i by omega] at this
        have hp_i1 : pts.getD (i + 1) 0 = idx.getD i 0 := hpmid i h2
        rw [hp_i, hp_i1]
        have hlt : idx.getD (i - 1) 0 < idx.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact pairwise_lt_getElem hpair (by omega) (by omega) (by omega)
        have hm2 := hprops (idx.getD i 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _)
        exact ⟨hlt, hm2.2.1.le, Or.inr hm2.2.1⟩
  have htele : ∑ i ∈ Finset.range (t + 1), (pts.getD (i + 1) 0 - pts.getD i 0) = C.length := by
    have haux : ∀ m ≤ t + 1, ∑ i ∈ Finset.range m, (pts.getD (i + 1) 0 - pts.getD i 0) = pts.getD m 0 := by
      intro m hm
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact hp0.symm
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hk := (hstep k (by omega)).1
        omega
    rw [haux (t + 1) le_rfl, hplast]
  exact ⟨hplen, hp0, hplast, hpmid, hstep, htele⟩

lemma find_shortest_bridge_step1 {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ}
    {x0 : V} (C D : G'.Walk x0 x0) (hC : C.IsCycle) (hD : D.IsCycle)
    (hCL : C.length = L) (hDL : D.length = L)
    (X : Finset V) (hX_eq : X = C.support.toFinset ∩ D.support.toFinset)
    (hXL : X.card < L) (hconn : (G'.induce (X : Set V)ᶜ).Connected) :
    ∃ (u0 v0 : V) (_ : u0 ∈ C.support) (_ : u0 ∉ X) (_ : v0 ∈ D.support) (_ : v0 ∉ X)
      (R0 : G'.Walk u0 v0),
      R0.IsPath ∧ 1 ≤ R0.length ∧ u0 ≠ v0 ∧
      (∀ w ∈ R0.support, w ∉ X) ∧
      (∀ w ∈ R0.support, w ≠ u0 → w ∉ C.support) ∧
      (∀ w ∈ R0.support, w ≠ v0 → w ∉ D.support) := by
  classical
  have hC_card : C.support.toFinset.card = L := by
    rw [← hCL]
    have hnod : C.dropLast.support.Nodup := hC.isPath_dropLast.support_nodup
    have hset : C.support.toFinset = C.dropLast.support.toFinset := by
      ext z; simp only [List.mem_toFinset]
      rw [← Walk.support_dropLast_concat hC.not_nil, List.mem_append, List.mem_singleton]
      exact ⟨fun h => by rcases h with h | rfl; exact h; exact C.dropLast.start_mem_support, fun h => Or.inl h⟩
    rw [hset, List.toFinset_card_of_nodup hnod, Walk.length_support, Walk.length_dropLast]
    have := hC.three_le_length; omega
  have hD_card : D.support.toFinset.card = L := by
    rw [← hDL]
    have hnod : D.dropLast.support.Nodup := hD.isPath_dropLast.support_nodup
    have hset : D.support.toFinset = D.dropLast.support.toFinset := by
      ext z; simp only [List.mem_toFinset]
      rw [← Walk.support_dropLast_concat hD.not_nil, List.mem_append, List.mem_singleton]
      exact ⟨fun h => by rcases h with h | rfl; exact h; exact D.dropLast.start_mem_support, fun h => Or.inl h⟩
    rw [hset, List.toFinset_card_of_nodup hnod, Walk.length_support, Walk.length_dropLast]
    have := hD.three_le_length; omega
  have hC_out : ∃ u ∈ C.support, u ∉ X := by
    obtain ⟨u, huC, huX⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : X.card < C.support.toFinset.card)
    exact ⟨u, List.mem_toFinset.mp huC, huX⟩
  have hD_out : ∃ v ∈ D.support, v ∉ X := by
    obtain ⟨v, hvD, hvX⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : X.card < D.support.toFinset.card)
    exact ⟨v, List.mem_toFinset.mp hvD, hvX⟩
  let HasB (len : ℕ) : Prop :=
    ∃ u ∈ C.support, u ∉ X ∧ ∃ v ∈ D.support, v ∉ X ∧
      ∃ R : G'.Walk u v, R.IsPath ∧ R.length = len ∧ ∀ w ∈ R.support, w ∉ X
  have hB : ∃ len, HasB len := by
    obtain ⟨u, huC, huX⟩ := hC_out
    obtain ⟨v, hvD, hvX⟩ := hD_out
    obtain ⟨r, hr⟩ := hconn.exists_isPath ⟨u, huX⟩ ⟨v, hvX⟩
    let R := r.map (Embedding.induce (X : Set V)ᶜ).toHom
    refine ⟨R.length, u, huC, huX, v, hvD, hvX, R,
      (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hr, rfl, fun w hw => ?_⟩
    have hw' : w ∈ (r.map (Embedding.induce (X : Set V)ᶜ).toHom).support := hw
    rw [Walk.support_map, List.mem_map] at hw'
    obtain ⟨⟨w', hw''⟩, _, rfl⟩ := hw'; exact hw''
  obtain ⟨u0, hu0C, hu0X, v0, hv0D, hv0X, R0, hR0_path, hR0_len, hR0_notX⟩ := Nat.find_spec hB
  have hu0_ne_v0 : u0 ≠ v0 := by
    intro h; subst h
    exact hu0X (by rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨hu0C, hv0D⟩)
  have hR0_pos : 1 ≤ R0.length := Walk.not_nil_iff_lt_length.mp (R0.not_nil_of_ne hu0_ne_v0)
  have hR0_int_notC : ∀ w ∈ R0.support, w ≠ u0 → w ∉ C.support := by
    intro w hw hwu hwC
    have hshort : HasB (R0.dropUntil w hw).length :=
      ⟨w, hwC, hR0_notX w hw, v0, hv0D, hv0X, R0.dropUntil w hw, hR0_path.dropUntil hw, rfl,
        fun t ht => hR0_notX t (R0.support_dropUntil_subset_support hw ht)⟩
    have := Nat.find_min' hB hshort
    have := Walk.length_dropUntil_lt_length hw hwu
    omega
  have hR0_int_notD : ∀ w ∈ R0.support, w ≠ v0 → w ∉ D.support := by
    intro w hw hwv hwD
    have hshort : HasB (R0.takeUntil w hw).length :=
      ⟨u0, hu0C, hu0X, w, hwD, hR0_notX w hw, R0.takeUntil w hw, hR0_path.takeUntil hw, rfl,
        fun t ht => hR0_notX t (R0.support_takeUntil_subset_support hw ht)⟩
    have := Nat.find_min' hB hshort
    have := Walk.length_takeUntil_lt_length hw hwv
    omega
  exact ⟨u0, v0, hu0C, hu0X, hv0D, hv0X, R0, hR0_path, hR0_pos, hu0_ne_v0, hR0_notX, hR0_int_notC, hR0_int_notD⟩

lemma open_arc_notX {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u0 : V}
    (C' : G'.Walk u0 u0) (hC' : C'.IsCycle) (X : Finset V)
    (hX_sub : ∀ x ∈ X, x ∈ C'.support) (hu0X : u0 ∉ X) (hX2 : 2 ≤ X.card)
    (i : ℕ) (hi : i < X.card + 1) (m : ℕ)
    (hm1 : (0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]).getD i 0 < m)
    (hm2 : m < (0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]).getD (i + 1) 0) :
    C'.getVert m ∉ X := by
  set t := X.card
  set idx := (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X))
  set pts := 0 :: idx ++ [C'.length]
  obtain ⟨hpair, hidxlen, _, _⟩ := cycle_X_indices C' hC' X hX_sub hu0X
  change idx.Pairwise (· < ·) at hpair
  change idx.length = t at hidxlen
  obtain ⟨_, _, _, hpts_mid, hpts_step, _⟩ := cycle_pts_decomp C' hC' X hX_sub hu0X hX2
  change ∀ r < t, pts.getD (r + 1) 0 = idx.getD r 0 at hpts_mid
  change ∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0 ∧ pts.getD (i + 1) 0 ≤ C'.length ∧
    (0 < pts.getD i 0 ∨ pts.getD (i + 1) 0 < C'.length) at hpts_step
  intro hX
  have hlt : m < C'.length := lt_of_lt_of_le hm2 (hpts_step i (by omega)).2.1
  have hm_in : m ∈ idx := by simp [idx, hlt, hX]
  obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hm_in
  have hr_pts : pts.getD (r + 1) 0 = m := by
    rw [hpts_mid r (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt,
      Option.getD_some, hr_eq]
  by_cases hri : r + 1 ≤ i
  · have hle : pts.getD (r + 1) 0 ≤ pts.getD i 0 := by
      by_cases heq : r + 1 = i
      · rw [heq]
      · have hi1 : i - 1 < t := by omega
        have hpi : pts.getD i 0 = idx.getD (i - 1) 0 := by
          have := hpts_mid (i - 1) hi1; rwa [show i - 1 + 1 = i by omega] at this
        rw [hr_pts, hpi, ← hr_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (pairwise_lt_getElem hpair hr_lt (by omega) (by omega)).le
    omega
  · have hge : pts.getD (i + 1) 0 ≤ pts.getD (r + 1) 0 := by
      by_cases heq : i + 1 = r + 1
      · rw [heq]
      · rw [hr_pts, hpts_mid i (by omega), ← hr_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (pairwise_lt_getElem hpair (by omega) hr_lt (by omega)).le
    omega

lemma pts_mono_of_step (pts : List ℕ) (t : ℕ)
    (hstep : ∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0) :
    ∀ a b, a ≤ b → b ≤ t + 1 → pts.getD a 0 ≤ pts.getD b 0 := by
  intro a b hab hb
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact (ih hak (by omega)).trans (hstep k (by omega)).le
    · have hak1 : a = k + 1 := by omega
      subst hak1
      exact le_rfl

lemma step1State_edges_len (t : ℕ) (perm : List ℕ) :
    (step1State t perm).edges.length = 2 * (t + 1) + 1 := by
  simp [step1State]; omega

lemma step1State_edges_spec (t : ℕ) (perm : List ℕ) :
    let K := t + 1
    let dVert (j : ℕ) : ℕ :=
      if j == 0 then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1
    ∀ e (he : e < (step1State t perm).edges.length),
      (e < K ∧ (step1State t perm).edges[e] = (e, (e + 1) % K, 0)) ∨
      (K ≤ e ∧ e < 2 * K ∧ (step1State t perm).edges[e] = (dVert (e - K), dVert ((e - K + 1) % K), 1)) ∨
      (e = 2 * K ∧ (step1State t perm).edges[e] = (0, K, 2)) := by
  intro K dVert e he
  have hlen := step1State_edges_len t perm
  by_cases h1 : e < K
  · left; refine ⟨h1, ?_⟩
    simp only [step1State, K]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases h2 : e < 2 * K
    · right; left; refine ⟨by omega, h2, ?_⟩
      simp only [step1State, K]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [dVert, K]
    · have h3 : e = 2 * K := by omega
      right; right; refine ⟨h3, ?_⟩
      subst h3
      simp only [step1State, K]
      rw [List.getElem_append_right (by simp; omega)]
      simp

lemma step1State_filter_C (t : ℕ) (perm : List ℕ) :
    (Finset.range (step1State t perm).edges.length).filter
      (fun e => ((step1State t perm).edges.getD e (0,0,2)).2.2 == 0) = Finset.range (t + 1) := by
  have hlen := step1State_edges_len t perm
  have hspec := step1State_edges_spec t perm
  ext e
  simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨he, htag⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some] at htag
    rcases hspec e he with ⟨h1, _⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩
    · exact h1
    · rw [hv] at htag; simp at htag
    · rw [hv] at htag; simp at htag
  · intro he
    have he' : e < (step1State t perm).edges.length := by rw [hlen]; omega
    refine ⟨he', ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
    rcases hspec e he' with ⟨_, hv⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
    · rw [hv]
    · omega
    · omega

lemma step1State_filter_D (t : ℕ) (perm : List ℕ) :
    (Finset.range (step1State t perm).edges.length).filter
      (fun e => ((step1State t perm).edges.getD e (0,0,2)).2.2 == 1) =
    (Finset.range (t + 1)).image (· + (t + 1)) := by
  have hlen := step1State_edges_len t perm
  have hspec := step1State_edges_spec t perm
  ext e
  simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq, Finset.mem_image]
  constructor
  · rintro ⟨he, htag⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some] at htag
    rcases hspec e he with ⟨_, hv⟩ | ⟨h1, h2, _⟩ | ⟨_, hv⟩
    · rw [hv] at htag; simp at htag
    · exact ⟨e - (t + 1), by omega, by omega⟩
    · rw [hv] at htag; simp at htag
  · rintro ⟨j, hj, rfl⟩
    have he' : j + (t + 1) < (step1State t perm).edges.length := by rw [hlen]; omega
    refine ⟨he', ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
    rcases hspec (j + (t + 1)) he' with ⟨h, _⟩ | ⟨_, _, hv⟩ | ⟨h, _⟩
    · omega
    · rw [hv]
    · omega

lemma step1State_edge_part (t : ℕ) (perm : List ℕ) :
    (∀ e ∈ (step1State t perm).untouched, e < (step1State t perm).edges.length) ∧
    (∀ e ∈ (step1State t perm).redges, e < (step1State t perm).edges.length) ∧
    (∀ e ∈ (step1State t perm).untouched, e ∉ (step1State t perm).redges) ∧
    (∀ e < (step1State t perm).edges.length, e ∈ (step1State t perm).untouched ∨ e ∈ (step1State t perm).redges) := by
  have hlen := step1State_edges_len t perm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at he
    rw [hlen]; rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  · intro e he
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [hlen]; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro e he hre
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at he
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hre
    rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hre with h | h | h | h | h <;> omega
  · intro e he
    rw [hlen] at he
    by_cases h0 : e = 0 ∨ e = t ∨ e = t + 1 ∨ e = (t + 1) + t ∨ e = 2 * (t + 1)
    · right; rcases h0 with h | h | h | h | h <;> (rw [h]; simp [step1State])
    · left
      simp only [step1State, List.mem_append, List.mem_map, List.mem_range]
      by_cases hlt : e < t + 1
      · left; exact ⟨e - 1, by omega, by omega⟩
      · right; exact ⟨e - (t + 2), by omega, by omega⟩

lemma step1_perm_and_phi {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {u0 v0 : V} (C' : G'.Walk u0 u0) (D' : G'.Walk v0 v0)
    (hC'_cyc : C'.IsCycle) (hD'_cyc : D'.IsCycle)
    (X : Finset V) (hX_sub_C' : ∀ x ∈ X, x ∈ C'.support) (hX_sub_D' : ∀ x ∈ X, x ∈ D'.support)
    (hX2 : 2 ≤ X.card) (hu0X : u0 ∉ X) (hv0X : v0 ∉ X) (hu0_ne_v0 : u0 ≠ v0) :
    let t := X.card
    let K := t + 1
    let ptsC := 0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]
    let ptsD := 0 :: (List.range D'.length).filter (fun m => decide (D'.getVert m ∈ X)) ++ [D'.length]
    ∃ (perm : List ℕ) (phi : ℕ → V),
      perm.length = t ∧
      (∀ j, 1 ≤ j → j ≤ t → j ∈ perm) ∧
      phi 0 = u0 ∧ phi K = v0 ∧
      (∀ i, 1 ≤ i → i ≤ t → phi i ∈ X) ∧
      (∀ i ≤ t + 1, phi (i % K) = C'.getVert (ptsC.getD i 0)) ∧
      (∀ j ≤ t + 1,
        phi (if (j % K == 0) then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j % K) + 1) =
          D'.getVert (ptsD.getD j 0)) ∧
      (∀ j < K,
        (if (j == 0) then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1) < K + 1) ∧
      (∀ i < K + 1, ∀ j < K + 1, phi i = phi j → i = j) := by
  intro t K ptsC ptsD
  set idxC := (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X))
  set idxD := (List.range D'.length).filter (fun m => decide (D'.getVert m ∈ X))
  obtain ⟨hC_pair, hC_idxlen, hC_props, hC_surj⟩ := cycle_X_indices C' hC'_cyc X hX_sub_C' hu0X
  obtain ⟨hD_pair, hD_idxlen, hD_props, hD_surj⟩ := cycle_X_indices D' hD'_cyc X hX_sub_D' hv0X
  change idxC.Pairwise (· < ·) at hC_pair
  change idxC.length = t at hC_idxlen
  change ∀ m ∈ idxC, 0 < m ∧ m < C'.length ∧ C'.getVert m ∈ X at hC_props
  change ∀ x ∈ X, ∃ r < idxC.length, C'.getVert (idxC.getD r 0) = x at hC_surj
  change idxD.Pairwise (· < ·) at hD_pair
  change idxD.length = t at hD_idxlen
  change ∀ m ∈ idxD, 0 < m ∧ m < D'.length ∧ D'.getVert m ∈ X at hD_props
  change ∀ x ∈ X, ∃ r < idxD.length, D'.getVert (idxD.getD r 0) = x at hD_surj
  obtain ⟨_, hptsC_0, hptsC_last, hptsC_mid, _, _⟩ :=
    cycle_pts_decomp C' hC'_cyc X hX_sub_C' hu0X hX2
  obtain ⟨_, hptsD_0, hptsD_last, hptsD_mid, _, _⟩ :=
    cycle_pts_decomp D' hD'_cyc X hX_sub_D' hv0X hX2
  change ptsC.getD 0 0 = 0 at hptsC_0
  change ptsC.getD (t + 1) 0 = C'.length at hptsC_last
  change ∀ r < t, ptsC.getD (r + 1) 0 = idxC.getD r 0 at hptsC_mid
  change ptsD.getD 0 0 = 0 at hptsD_0
  change ptsD.getD (t + 1) 0 = D'.length at hptsD_last
  change ∀ r < t, ptsD.getD (r + 1) 0 = idxD.getD r 0 at hptsD_mid
  let idxC_at (i : ℕ) : ℕ := idxC.getD i 0
  let idxD_at (j : ℕ) : ℕ := idxD.getD j 0
  have hidxC_mem : ∀ i < t, idxC_at i ∈ idxC := fun i hi => by
    dsimp only [idxC_at]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hidxD_mem : ∀ j < t, idxD_at j ∈ idxD := fun j hj => by
    dsimp only [idxD_at]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hC_inX : ∀ i < t, C'.getVert (idxC_at i) ∈ X := fun i hi => (hC_props _ (hidxC_mem i hi)).2.2
  have hD_inX : ∀ j < t, D'.getVert (idxD_at j) ∈ X := fun j hj => (hD_props _ (hidxD_mem j hj)).2.2
  have hC_inj : ∀ i₁ < t, ∀ i₂ < t, C'.getVert (idxC_at i₁) = C'.getVert (idxC_at i₂) → i₁ = i₂ := by
    intro i₁ h₁ i₂ h₂ heq
    have hi_eq : idxC_at i₁ = idxC_at i₂ :=
      cycle_getVert_inj_range C' hC'_cyc (hC_props _ (hidxC_mem i₁ h₁)).2.1
        (hC_props _ (hidxC_mem i₂ h₂)).2.1 heq
    have hnod : idxC.Nodup := hC_pair.imp ne_of_lt
    dsimp only [idxC_at] at hi_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hi_eq
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) hi_eq)
  have hD_inj : ∀ j₁ < t, ∀ j₂ < t, D'.getVert (idxD_at j₁) = D'.getVert (idxD_at j₂) → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    have hj_eq : idxD_at j₁ = idxD_at j₂ :=
      cycle_getVert_inj_range D' hD'_cyc (hD_props _ (hidxD_mem j₁ h₁)).2.1
        (hD_props _ (hidxD_mem j₂ h₂)).2.1 heq
    have hnod : idxD.Nodup := hD_pair.imp ne_of_lt
    dsimp only [idxD_at] at hj_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hj_eq
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨j₁, by omega⟩) (a₂ := ⟨j₂, by omega⟩) hj_eq)
  let perm : List ℕ := (List.range t).map fun i =>
    (List.range t).findIdx (fun j => decide (D'.getVert (idxD_at j) = C'.getVert (idxC_at i))) + 1
  have hperm_len : perm.length = t := by simp [perm]
  have hperm_val : ∀ i < t, ∃ j < t, perm.getD i 0 = j + 1 ∧ D'.getVert (idxD_at j) = C'.getVert (idxC_at i) := by
    intro i hi
    obtain ⟨j, hj_lt, hj_eq⟩ := hD_surj _ (hC_inX i hi)
    have hj_lt' : j < t := by omega
    have hex : ∃ x ∈ List.range t, decide (D'.getVert (idxD_at x) = C'.getVert (idxC_at i)) = true :=
      ⟨j, List.mem_range.mpr hj_lt', decide_eq_true hj_eq⟩
    set r := (List.range t).findIdx (fun j => decide (D'.getVert (idxD_at j) = C'.getVert (idxC_at i)))
    have hr_lt : r < (List.range t).length := List.findIdx_lt_length.mpr hex
    have hr_pred := List.findIdx_getElem (w := hr_lt)
    simp only [List.length_range, List.getElem_range, decide_eq_true_eq] at hr_lt hr_pred
    refine ⟨r, hr_lt, ?_, hr_pred⟩
    simp only [perm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, r]
  have hperm_surj : ∀ j, 1 ≤ j → j ≤ t → j ∈ perm := by
    intro j hj1 hjt
    obtain ⟨i, hi_lt, hi_eq⟩ := hC_surj (D'.getVert (idxD_at (j - 1))) (hD_inX (j - 1) (by omega))
    have hi_lt' : i < t := by omega
    obtain ⟨r, hr_lt, hr_perm, hr_eq⟩ := hperm_val i hi_lt'
    have hreq : r = j - 1 := hD_inj r hr_lt (j - 1) (by omega) (hr_eq.trans hi_eq)
    have hpe : perm[i]'(by omega) = j := by
      have h1 : perm.getD i 0 = perm[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      omega
    rw [← hpe]
    exact List.getElem_mem _
  let phi : ℕ → V := fun i =>
    if i = 0 then u0
    else if i ≤ t then C'.getVert (idxC_at (i - 1))
    else v0
  have hphi_0 : phi 0 = u0 := by simp [phi]
  have hphi_K : phi K = v0 := by simp [phi, K]
  have hphi_mid : ∀ i, 1 ≤ i → i ≤ t → phi i = C'.getVert (idxC_at (i - 1)) := fun i h1 h2 => by
    simp [phi, show i ≠ 0 by omega, h2]
  have hphi_inX : ∀ i, 1 ≤ i → i ≤ t → phi i ∈ X := fun i h1 h2 => by
    rw [hphi_mid i h1 h2]; exact hC_inX (i - 1) (by omega)
  have hphi_Cpts : ∀ i ≤ t + 1, phi (i % K) = C'.getVert (ptsC.getD i 0) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [Nat.zero_mod, hphi_0, hptsC_0, Walk.getVert_zero]
    · by_cases hiK : i = K
      · subst hiK; rw [Nat.mod_self, hphi_0, hptsC_last, Walk.getVert_length]
      · have hmod : i % K = i := Nat.mod_eq_of_lt (by omega)
        rw [hmod, hphi_mid i (by omega) (by omega)]
        have := hptsC_mid (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        rw [this]
  let dVert (j : ℕ) : ℕ :=
    if j == 0 then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1
  have hdVert_pos : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ dVert j ∧ dVert j ≤ t := by
    intro j hj1 hjt
    have h0 : (j == 0) = false := beq_false_of_ne (by omega)
    have hmem := hperm_surj j hj1 hjt
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    have hex : ∃ x ∈ List.range t, (perm.getD x 0 == j) = true := by
      refine ⟨idx, List.mem_range.mpr (by omega), ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq, beq_self_eq_true]
    have hlt := List.findIdx_lt_length.mpr hex
    simp only [List.length_range] at hlt
    simp only [dVert, h0, Bool.false_eq_true, ↓reduceIte]
    omega
  have hdVert_lt : ∀ j < K, dVert j < K + 1 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [dVert]
    · have hp := hdVert_pos j (by omega) (by omega)
      omega
  have hphi_Dpts : ∀ j ≤ t + 1, phi (dVert (j % K)) = D'.getVert (ptsD.getD j 0) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [Nat.zero_mod]; simp only [dVert, beq_self_eq_true, ↓reduceIte]; rw [hphi_K, hptsD_0, Walk.getVert_zero]
    · by_cases hjK : j = K
      · subst hjK; rw [Nat.mod_self]; simp only [dVert, beq_self_eq_true, ↓reduceIte]; rw [hphi_K, hptsD_last, Walk.getVert_length]
      · have hmod : j % K = j := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hpos := hdVert_pos j (by omega) (by omega)
        rw [hphi_mid (dVert j) hpos.1 hpos.2]
        have h0 : (j == 0) = false := beq_false_of_ne (by omega)
        set r := (List.range t).findIdx (fun idx => perm.getD idx 0 == j)
        have hdr : dVert j = r + 1 := by dsimp only [dVert, r]; rw [h0]; rfl
        rw [hdr, Nat.add_sub_cancel]
        have hr_lt : r < t := by omega
        have hr_pred : (perm.getD r 0 == j) = true := by
          have hr_len : r < (List.range t).length := by simp [hr_lt]
          have hp := List.findIdx_getElem (xs := List.range t)
            (p := fun idx => perm.getD idx 0 == j) (w := hr_len)
          rw [List.getElem_range] at hp
          exact hp
        simp only [beq_iff_eq] at hr_pred
        obtain ⟨j', hj'_lt, hj'_perm, hj'_eq⟩ := hperm_val r hr_lt
        have hj'_eq_j : j' = j - 1 := by omega
        rw [hj'_eq_j] at hj'_eq
        have hpt := hptsD_mid (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hpt
        rw [hpt, ← hj'_eq]
  have hphi_inj : ∀ i < K + 1, ∀ j < K + 1, phi i = phi j → i = j := by
    intro i hi j hj hij
    by_cases hi0 : i = 0 <;> by_cases hiK : i = K <;> by_cases hj0 : j = 0 <;> by_cases hjK : j = K
    all_goals try omega
    · rw [hi0, hjK, hphi_0, hphi_K] at hij; exact absurd hij hu0_ne_v0
    · rw [hi0, hphi_0, hphi_mid j (by omega) (by omega)] at hij
      exact absurd (hij ▸ hC_inX (j - 1) (by omega)) hu0X
    · rw [hiK, hj0, hphi_K, hphi_0] at hij; exact absurd hij.symm hu0_ne_v0
    · rw [hiK, hphi_K, hphi_mid j (by omega) (by omega)] at hij
      exact absurd (hij ▸ hC_inX (j - 1) (by omega)) hv0X
    · rw [hj0, hphi_0, hphi_mid i (by omega) (by omega)] at hij
      exact absurd (hij.symm ▸ hC_inX (i - 1) (by omega)) hu0X
    · rw [hjK, hphi_K, hphi_mid i (by omega) (by omega)] at hij
      exact absurd (hij.symm ▸ hC_inX (i - 1) (by omega)) hv0X
    · rw [hphi_mid i (by omega) (by omega), hphi_mid j (by omega) (by omega)] at hij
      have := hC_inj (i - 1) (by omega) (j - 1) (by omega) hij
      omega
  exact ⟨perm, phi, hperm_len, hperm_surj, hphi_0, hphi_K, hphi_inX, hphi_Cpts, hphi_Dpts, hdVert_lt, hphi_inj⟩

lemma build_step1_from_rotated {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ}
    {u0 v0 : V} (C' : G'.Walk u0 u0) (D' : G'.Walk v0 v0)
    (hC'_cyc : C'.IsCycle) (hD'_cyc : D'.IsCycle)
    (hC'_len : C'.length = L) (hD'_len : D'.length = L)
    (X : Finset V) (hX_eq : X = C'.support.toFinset ∩ D'.support.toFinset)
    (hX2 : 2 ≤ X.card) (hu0X : u0 ∉ X) (hv0X : v0 ∉ X) (hu0_ne_v0 : u0 ≠ v0)
    (R0 : G'.Walk u0 v0) (hR0_path : R0.IsPath) (hR0_pos : 1 ≤ R0.length)
    (hR0_notX : ∀ w ∈ R0.support, w ∉ X)
    (hR0_int_notC : ∀ w ∈ R0.support, w ≠ u0 → w ∉ C'.support)
    (hR0_int_notD : ∀ w ∈ R0.support, w ≠ v0 → w ∉ D'.support) :
    ∃ perm : List ℕ, perm.length = X.card ∧
      (∀ j, 1 ≤ j → j ≤ X.card → j ∈ perm) ∧
      Nonempty (Realization G' L X (step1State X.card perm)) := by
  have hX_sub_C' : ∀ x ∈ X, x ∈ C'.support := fun x hx => by
    rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx; exact hx.1
  have hX_sub_D' : ∀ x ∈ X, x ∈ D'.support := fun x hx => by
    rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx; exact hx.2
  let t := X.card
  let K := t + 1
  let ptsC := 0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]
  let ptsD := 0 :: (List.range D'.length).filter (fun m => decide (D'.getVert m ∈ X)) ++ [D'.length]
  obtain ⟨_, _, _, _, hptsC_step, hptsC_sum⟩ :=
    cycle_pts_decomp C' hC'_cyc X hX_sub_C' hu0X hX2
  obtain ⟨_, _, _, _, hptsD_step, hptsD_sum⟩ :=
    cycle_pts_decomp D' hD'_cyc X hX_sub_D' hv0X hX2
  obtain ⟨perm, phi, hperm_len, hperm_surj, hphi_0, hphi_K, hphi_inX, hphi_Cpts, hphi_Dpts, hdVert_lt, hphi_inj⟩ :=
    step1_perm_and_phi C' D' hC'_cyc hD'_cyc X hX_sub_C' hX_sub_D' hX2 hu0X hv0X hu0_ne_v0
  let dVert (j : ℕ) : ℕ :=
    if j == 0 then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1
  change ∀ i ≤ t, ptsC.getD i 0 < ptsC.getD (i + 1) 0 ∧ ptsC.getD (i + 1) 0 ≤ C'.length ∧
    (0 < ptsC.getD i 0 ∨ ptsC.getD (i + 1) 0 < C'.length) at hptsC_step
  change ∑ i ∈ Finset.range (t + 1), (ptsC.getD (i + 1) 0 - ptsC.getD i 0) = C'.length at hptsC_sum
  change ∀ i ≤ t, ptsD.getD i 0 < ptsD.getD (i + 1) 0 ∧ ptsD.getD (i + 1) 0 ≤ D'.length ∧
    (0 < ptsD.getD i 0 ∨ ptsD.getD (i + 1) 0 < D'.length) at hptsD_step
  change ∑ i ∈ Finset.range (t + 1), (ptsD.getD (i + 1) 0 - ptsD.getD i 0) = D'.length at hptsD_sum
  change ∀ i ≤ t + 1, phi (i % K) = C'.getVert (ptsC.getD i 0) at hphi_Cpts
  change ∀ j ≤ t + 1, phi (dVert (j % K)) = D'.getVert (ptsD.getD j 0) at hphi_Dpts
  change ∀ j < K, dVert j < K + 1 at hdVert_lt
  -- Build the realized paths for step1State t perm
  let st := step1State t perm
  have hst_nv : st.nv = K + 1 := rfl
  have hst_len : st.edges.length = 2 * K + 1 := step1State_edges_len t perm
  have hst_edge : ∀ e (he : e < st.edges.length),
      (e < K ∧ st.edges[e] = (e, (e + 1) % K, 0)) ∨
      (K ≤ e ∧ e < 2 * K ∧ st.edges[e] = (dVert (e - K), dVert ((e - K + 1) % K), 1)) ∨
      (e = 2 * K ∧ st.edges[e] = (0, K, 2)) :=
    step1State_edges_spec t perm
  have hedges_wf : ∀ e (he : e < st.edges.length),
      (st.edges[e]).1 < st.nv ∧ (st.edges[e]).2.1 < st.nv ∧ (st.edges[e]).1 ≠ (st.edges[e]).2.1 := by
    intro e he
    rcases hst_edge e he with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨_, hv⟩
    · rw [hv, hst_nv]; dsimp
      refine ⟨by omega, (Nat.mod_lt _ (by omega)).trans (by omega), ?_⟩
      by_cases hlast : e + 1 = K
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hv, hst_nv]; dsimp
      have hlt1 := hdVert_lt (e - K) (by omega)
      have hlt2 := hdVert_lt ((e - K + 1) % K) (Nat.mod_lt _ (by omega))
      refine ⟨hlt1, hlt2, fun heq => ?_⟩
      have hphi_eq : phi (dVert (e - K)) = phi (dVert ((e - K + 1) % K)) := congrArg phi heq
      have ha1 := hphi_Dpts (e - K) (by omega)
      have ha2 := hphi_Dpts (e - K + 1) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at ha1
      rw [ha1, ha2] at hphi_eq
      have hst_d := hptsD_step (e - K) (by omega)
      rcases hst_d.2.2 with hpos_i | hlt2'
      · by_cases hlt2'' : ptsD.getD (e - K + 1) 0 < D'.length
        · have := cycle_getVert_inj_range D' hD'_cyc (by omega) hlt2'' hphi_eq; omega
        · have heqL : ptsD.getD (e - K + 1) 0 = D'.length := by omega
          rw [heqL] at hphi_eq
          have h0 : D'.getVert (ptsD.getD (e - K) 0) = D'.getVert 0 := by
            rw [Walk.getVert_length] at hphi_eq; rw [Walk.getVert_zero]; exact hphi_eq
          have := cycle_getVert_inj_range D' hD'_cyc (by omega) (by have := hD'_cyc.three_le_length; omega) h0
          omega
      · have := cycle_getVert_inj_range D' hD'_cyc (by omega) hlt2' hphi_eq
        omega
    · rw [hv, hst_nv]; dsimp; omega
  -- Choose subwalks for C and D edges
  have hswC : ∀ i (hi : i < K),
      ∃ sw : G'.Walk (phi i) (phi ((i + 1) % K)),
        sw.IsPath ∧ sw.length = ptsC.getD (i + 1) 0 - ptsC.getD i 0 ∧
        (∀ z, z ∈ sw.support ↔ ∃ m, ptsC.getD i 0 ≤ m ∧ m ≤ ptsC.getD (i + 1) 0 ∧ C'.getVert m = z) := by
    intro i hi
    have hs := hptsC_step i (by omega)
    obtain ⟨sw, hsw_p, hsw_l, hsw_s⟩ := subwalk_of_cycle C' hC'_cyc hs.1 hs.2.1 hs.2.2
    have h1 := hphi_Cpts i (by omega); rw [Nat.mod_eq_of_lt hi] at h1
    have h2 := hphi_Cpts (i + 1) (by omega)
    exact ⟨sw.copy h1.symm h2.symm, isPath_copy hsw_p _ _, by simp [hsw_l], fun z => by simp [hsw_s]⟩
  have hswD : ∀ j (hj : j < K),
      ∃ sw : G'.Walk (phi (dVert j)) (phi (dVert ((j + 1) % K))),
        sw.IsPath ∧ sw.length = ptsD.getD (j + 1) 0 - ptsD.getD j 0 ∧
        (∀ z, z ∈ sw.support ↔ ∃ m, ptsD.getD j 0 ≤ m ∧ m ≤ ptsD.getD (j + 1) 0 ∧ D'.getVert m = z) := by
    intro j hj
    have hs := hptsD_step j (by omega)
    obtain ⟨sw, hsw_p, hsw_l, hsw_s⟩ := subwalk_of_cycle D' hD'_cyc hs.1 hs.2.1 hs.2.2
    have h1 := hphi_Dpts j (by omega); rw [Nat.mod_eq_of_lt hj] at h1
    have h2 := hphi_Dpts (j + 1) (by omega)
    exact ⟨sw.copy h1.symm h2.symm, isPath_copy hsw_p _ _, by simp [hsw_l], fun z => by simp [hsw_s]⟩
  have hst_edge_C : ∀ e (he : e < st.edges.length), e < K → st.edges[e] = (e, (e + 1) % K, 0) := by
    intro e he h1
    rcases hst_edge e he with ⟨_, hv⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
    · exact hv
    · omega
    · omega
  have hst_edge_D : ∀ e (he : e < st.edges.length), ¬ e < K → e < 2 * K →
      st.edges[e] = (dVert (e - K), dVert ((e - K + 1) % K), 1) := by
    intro e he h1 h2
    rcases hst_edge e he with ⟨h, _⟩ | ⟨_, _, hv⟩ | ⟨h, _⟩
    · omega
    · exact hv
    · omega
  have hst_edge_R : ∀ e (he : e < st.edges.length), ¬ e < K → ¬ e < 2 * K →
      st.edges[e] = (0, K, 2) := by
    intro e he h1 h2
    rcases hst_edge e he with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, hv⟩
    · omega
    · omega
    · exact hv
  let ep : (e : ℕ) → (he : e < st.edges.length) →
      G'.Walk (phi (st.edges[e]).1) (phi (st.edges[e]).2.1) := fun e he =>
    if h1 : e < K then
      (hswC e h1).choose.copy (by rw [hst_edge_C e he h1]) (by rw [hst_edge_C e he h1])
    else if h2 : e < 2 * K then
      (hswD (e - K) (by omega)).choose.copy (by rw [hst_edge_D e he h1 h2]) (by rw [hst_edge_D e he h1 h2])
    else
      R0.copy (by rw [hst_edge_R e he h1 h2, hphi_0]) (by rw [hst_edge_R e he h1 h2, hphi_K])
  have hep_C_int : ∀ i (hi : i < K) z,
      z ∈ (hswC i hi).choose.support → z ≠ phi i → z ≠ phi ((i + 1) % K) →
      (∃ m, ptsC.getD i 0 < m ∧ m < ptsC.getD (i + 1) 0 ∧ C'.getVert m = z) := by
    intro i hi z hzs hz1 hz2
    obtain ⟨m, hm1, hm2, hmz⟩ := ((hswC i hi).choose_spec.2.2 z).mp hzs
    have h1 := hphi_Cpts i (by omega); rw [Nat.mod_eq_of_lt hi] at h1
    have h2 := hphi_Cpts (i + 1) (by omega)
    refine ⟨m, ?_, ?_, hmz⟩
    · by_contra hle; have hme : m = ptsC.getD i 0 := by omega
      subst hme; exact hz1 (hmz.symm.trans h1.symm)
    · by_contra hge; have hme : m = ptsC.getD (i + 1) 0 := by omega
      subst hme; exact hz2 (hmz.symm.trans h2.symm)
  have hep_D_int : ∀ j (hj : j < K) z,
      z ∈ (hswD j hj).choose.support → z ≠ phi (dVert j) → z ≠ phi (dVert ((j + 1) % K)) →
      (∃ m, ptsD.getD j 0 < m ∧ m < ptsD.getD (j + 1) 0 ∧ D'.getVert m = z) := by
    intro j hj z hzs hz1 hz2
    obtain ⟨m, hm1, hm2, hmz⟩ := ((hswD j hj).choose_spec.2.2 z).mp hzs
    have h1 := hphi_Dpts j (by omega); rw [Nat.mod_eq_of_lt hj] at h1
    have h2 := hphi_Dpts (j + 1) (by omega)
    refine ⟨m, ?_, ?_, hmz⟩
    · by_contra hle; have hme : m = ptsD.getD j 0 := by omega
      subst hme; exact hz1 (hmz.symm.trans h1.symm)
    · by_contra hge; have hme : m = ptsD.getD (j + 1) 0 := by omega
      subst hme; exact hz2 (hmz.symm.trans h2.symm)
  have hC_open_notX : ∀ i (hi : i < K) m,
      ptsC.getD i 0 < m → m < ptsC.getD (i + 1) 0 → C'.getVert m ∉ X :=
    fun i hi m hm1 hm2 => open_arc_notX C' hC'_cyc X hX_sub_C' hu0X hX2 i hi m hm1 hm2
  have hD_open_notX : ∀ j (hj : j < K) m,
      ptsD.getD j 0 < m → m < ptsD.getD (j + 1) 0 → D'.getVert m ∉ X :=
    fun j hj m hm1 hm2 => open_arc_notX D' hD'_cyc X hX_sub_D' hv0X hX2 j hj m hm1 hm2
  have hC_int_not_D : ∀ i (hi : i < K) m,
      ptsC.getD i 0 < m → m < ptsC.getD (i + 1) 0 → C'.getVert m ∉ D'.support := by
    intro i hi m hm1 hm2 hDmem
    exact hC_open_notX i hi m hm1 hm2 (by rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨C'.getVert_mem_support m, hDmem⟩)
  have hD_int_not_C : ∀ j (hj : j < K) m,
      ptsD.getD j 0 < m → m < ptsD.getD (j + 1) 0 → D'.getVert m ∉ C'.support := by
    intro j hj m hm1 hm2 hCmem
    exact hD_open_notX j hj m hm1 hm2 (by rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨hCmem, D'.getVert_mem_support m⟩)
  have hptsC_mono : ∀ a b, a ≤ b → b ≤ t + 1 → ptsC.getD a 0 ≤ ptsC.getD b 0 :=
    pts_mono_of_step ptsC t (fun i hi => (hptsC_step i hi).1)
  have hptsD_mono : ∀ a b, a ≤ b → b ≤ t + 1 → ptsD.getD a 0 ≤ ptsD.getD b 0 :=
    pts_mono_of_step ptsD t (fun i hi => (hptsD_step i hi).1)
  refine ⟨perm, hperm_len, hperm_surj, ⟨{
    phi := phi
    phi_inj := hphi_inj
    edges_wf := hedges_wf
    epath := ep
    epath_isPath := fun e he => by
      dsimp only [ep]; split_ifs with h1 h2
      · exact isPath_copy (hswC e h1).choose_spec.1 _ _
      · exact isPath_copy (hswD (e - K) (by omega)).choose_spec.1 _ _
      · exact isPath_copy hR0_path _ _
    epath_pos := fun e he => by
      dsimp only [ep]; split_ifs with h1 h2
      · rw [Walk.length_copy, (hswC e h1).choose_spec.2.1]; have := (hptsC_step e (by omega)).1; omega
      · rw [Walk.length_copy, (hswD (e - K) (by omega)).choose_spec.2.1]; have := (hptsD_step (e - K) (by omega)).1; omega
      · rw [Walk.length_copy]; exact hR0_pos
    epath_int := fun e he z hzs hz1 hz2 => by
      rcases hst_edge e he with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨rfl, hv⟩
      · simp only [ep, h1, ↓reduceDIte, Walk.support_copy] at hzs
        rw [hv] at hz1 hz2
        obtain ⟨m, hm1, hm2, rfl⟩ := hep_C_int e h1 z hzs hz1 hz2
        have hlt : m < C'.length := lt_of_lt_of_le hm2 (hptsC_step e (by omega)).2.1
        have hnotX := hC_open_notX e h1 m hm1 hm2
        refine ⟨fun i hi heq => ?_, hnotX⟩
        rw [hst_nv] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hphi_0] at heq
          have : m = 0 := cycle_getVert_inj_range C' hC'_cyc hlt (by have := hC'_cyc.three_le_length; omega) (by rw [Walk.getVert_zero]; exact heq)
          omega
        · by_cases hiK : i = K
          · rw [hiK, hphi_K] at heq
            exact hC_int_not_D e h1 m hm1 hm2 (heq.symm ▸ D'.start_mem_support)
          · exact hnotX (heq.symm ▸ hphi_inX i (by omega) (by omega))
      · have hnot1 : ¬ e < K := by omega
        simp only [ep, hnot1, h2, ↓reduceDIte, Walk.support_copy] at hzs
        rw [hv] at hz1 hz2
        obtain ⟨m, hm1, hm2, rfl⟩ := hep_D_int (e - K) (by omega) z hzs hz1 hz2
        have hlt : m < D'.length := lt_of_lt_of_le hm2 (hptsD_step (e - K) (by omega)).2.1
        have hnotX := hD_open_notX (e - K) (by omega) m hm1 hm2
        refine ⟨fun i hi heq => ?_, hnotX⟩
        rw [hst_nv] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hphi_0] at heq
          exact hD_int_not_C (e - K) (by omega) m hm1 hm2 (heq.symm ▸ C'.start_mem_support)
        · by_cases hiK : i = K
          · rw [hiK, hphi_K] at heq
            have : m = 0 := cycle_getVert_inj_range D' hD'_cyc hlt (by have := hD'_cyc.three_le_length; omega) (by rw [Walk.getVert_zero]; exact heq)
            omega
          · exact hnotX (heq.symm ▸ hphi_inX i (by omega) (by omega))
      · have hnot1 : ¬ 2 * K < K := by omega
        have hnot2 : ¬ 2 * K < 2 * K := by omega
        simp only [ep, hnot1, hnot2, ↓reduceDIte, Walk.support_copy] at hzs
        rw [hv, hphi_0] at hz1; rw [hv, hphi_K] at hz2
        refine ⟨fun i hi heq => ?_, hR0_notX z hzs⟩
        rw [hst_nv] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hphi_0] at heq; exact hz1 heq
        · by_cases hiK : i = K
          · rw [hiK, hphi_K] at heq; exact hz2 heq
          · exact hR0_notX z hzs (heq.symm ▸ hphi_inX i (by omega) (by omega))
    epath_disj := fun e₁ h₁ e₂ h₂ hne z hzs1 hz1a hz1b hzs2 => by
      rcases hst_edge e₁ h₁ with ⟨h1, hv1⟩ | ⟨h1a, h1b, hv1⟩ | ⟨rfl, hv1⟩
      · simp only [ep, h1, ↓reduceDIte, Walk.support_copy] at hzs1
        rw [hv1] at hz1a hz1b
        obtain ⟨m1, hm1a, hm1b, rfl⟩ := hep_C_int e₁ h1 z hzs1 hz1a hz1b
        have hlt1 : m1 < C'.length := lt_of_lt_of_le hm1b (hptsC_step e₁ (by omega)).2.1
        rcases hst_edge e₂ h₂ with ⟨h2, _⟩ | ⟨h2a, h2b, _⟩ | ⟨rfl, _⟩
        · simp only [ep, h2, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, hm2a, hm2b, hmeq⟩ := ((hswC e₂ h2).choose_spec.2.2 _).mp hzs2
          have hlt2 : m2 ≤ C'.length := hm2b.trans (hptsC_step e₂ (by omega)).2.1
          by_cases hm2L : m2 = C'.length
          · subst hm2L
            have h0 : C'.getVert 0 = C'.getVert m1 := by simpa using hmeq
            have := cycle_getVert_inj_range C' hC'_cyc (by have := hC'_cyc.three_le_length; omega) hlt1 h0
            omega
          · have hme : m1 = m2 := cycle_getVert_inj_range C' hC'_cyc hlt1 (by omega) hmeq.symm
            subst hme
            rcases lt_or_gt_of_ne hne with hlt_e | hgt_e
            · have := hptsC_mono (e₁ + 1) e₂ (by omega) (by omega); omega
            · have := hptsC_mono (e₂ + 1) e₁ (by omega) (by omega); omega
        · simp only [ep, show ¬ e₂ < K by omega, h2b, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, hmeq⟩ := ((hswD (e₂ - K) (by omega)).choose_spec.2.2 _).mp hzs2
          exact hC_int_not_D e₁ h1 m1 hm1a hm1b (hmeq ▸ D'.getVert_mem_support m2)
        · simp only [ep, show ¬ 2 * K < K by omega, show ¬ 2 * K < 2 * K by omega, ↓reduceDIte, Walk.support_copy] at hzs2
          have hne_u0 : C'.getVert m1 ≠ u0 := fun heq => by
            have := cycle_getVert_inj_range C' hC'_cyc hlt1 (by have := hC'_cyc.three_le_length; omega) (heq.trans C'.getVert_zero.symm)
            omega
          exact hR0_int_notC _ hzs2 hne_u0 (C'.getVert_mem_support m1)
      · simp only [ep, show ¬ e₁ < K by omega, h1b, ↓reduceDIte, Walk.support_copy] at hzs1
        rw [hv1] at hz1a hz1b
        obtain ⟨m1, hm1a, hm1b, rfl⟩ := hep_D_int (e₁ - K) (by omega) z hzs1 hz1a hz1b
        have hlt1 : m1 < D'.length := lt_of_lt_of_le hm1b (hptsD_step (e₁ - K) (by omega)).2.1
        rcases hst_edge e₂ h₂ with ⟨h2, _⟩ | ⟨h2a, h2b, _⟩ | ⟨rfl, _⟩
        · simp only [ep, h2, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, hmeq⟩ := ((hswC e₂ h2).choose_spec.2.2 _).mp hzs2
          exact hD_int_not_C (e₁ - K) (by omega) m1 hm1a hm1b (hmeq ▸ C'.getVert_mem_support m2)
        · simp only [ep, show ¬ e₂ < K by omega, h2b, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, hm2a, hm2b, hmeq⟩ := ((hswD (e₂ - K) (by omega)).choose_spec.2.2 _).mp hzs2
          have hlt2 : m2 ≤ D'.length := hm2b.trans (hptsD_step (e₂ - K) (by omega)).2.1
          by_cases hm2L : m2 = D'.length
          · subst hm2L
            have h0 : D'.getVert 0 = D'.getVert m1 := by simpa using hmeq
            have := cycle_getVert_inj_range D' hD'_cyc (by have := hD'_cyc.three_le_length; omega) hlt1 h0
            omega
          · have hme : m1 = m2 := cycle_getVert_inj_range D' hD'_cyc hlt1 (by omega) hmeq.symm
            subst hme
            rcases lt_or_gt_of_ne hne with hlt_e | hgt_e
            · have := hptsD_mono (e₁ - K + 1) (e₂ - K) (by omega) (by omega); omega
            · have := hptsD_mono (e₂ - K + 1) (e₁ - K) (by omega) (by omega); omega
        · simp only [ep, show ¬ 2 * K < K by omega, show ¬ 2 * K < 2 * K by omega, ↓reduceDIte, Walk.support_copy] at hzs2
          have hne_v0 : D'.getVert m1 ≠ v0 := fun heq => by
            have := cycle_getVert_inj_range D' hD'_cyc hlt1 (by have := hD'_cyc.three_le_length; omega) (heq.trans D'.getVert_zero.symm)
            omega
          exact hR0_int_notD _ hzs2 hne_v0 (D'.getVert_mem_support m1)
      · simp only [ep, show ¬ 2 * K < K by omega, show ¬ 2 * K < 2 * K by omega, ↓reduceDIte, Walk.support_copy] at hzs1
        rw [hv1, hphi_0] at hz1a; rw [hv1, hphi_K] at hz1b
        rcases hst_edge e₂ h₂ with ⟨h2, _⟩ | ⟨h2a, h2b, _⟩ | ⟨h2, _⟩
        · simp only [ep, h2, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, rfl⟩ := ((hswC e₂ h2).choose_spec.2.2 z).mp hzs2
          exact hR0_int_notC _ hzs1 hz1a (C'.getVert_mem_support m2)
        · simp only [ep, show ¬ e₂ < K by omega, h2b, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, rfl⟩ := ((hswD (e₂ - K) (by omega)).choose_spec.2.2 z).mp hzs2
          exact hR0_int_notD _ hzs1 hz1b (D'.getVert_mem_support m2)
        · exact hne h2.symm
    sum_C := by
      rw [step1State_filter_C t perm, ← hC'_len, ← hptsC_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiK : i < K := Finset.mem_range.mp hi
      have hil : i < st.edges.length := by rw [hst_len]; omega
      rw [dif_pos hil]
      simp only [ep, hiK, ↓reduceDIte, Walk.length_copy]
      exact (hswC i hiK).choose_spec.2.1
    sum_D := by
      rw [step1State_filter_D t perm, Finset.sum_image (fun _ _ _ _ h => by omega), ← hD'_len, ← hptsD_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjK : j < K := Finset.mem_range.mp hj
      have hjl : j + (t + 1) < st.edges.length := by rw [hst_len]; omega
      rw [dif_pos hjl]
      simp only [ep, show ¬ j + (t + 1) < K by omega, show j + (t + 1) < 2 * K by omega, ↓reduceDIte,
        Walk.length_copy]
      rw [(hswD (j + (t + 1) - K) (by omega)).choose_spec.2.1, show j + (t + 1) - K = j by omega]
    rverts_wf := by
      intro v hv
      simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by rw [hst_nv]; omega, by rw [hphi_0]; exact hu0X⟩
      · exact ⟨by rw [hst_nv]; omega, by rw [hphi_K]; exact hv0X⟩
    rverts_nonempty := by simp [step1State]
    phi_X_or_rv := by
      intro i hi
      rw [hst_nv] at hi
      by_cases h0 : i = 0
      · right; subst h0; simp [step1State]
      · by_cases hK : i = K
        · right; subst hK; simp [step1State, K, t]
        · left; exact hphi_inX i (by omega) (by omega)
  }⟩⟩

/-- Construct a Step-1 realization from two longest cycles `C`, `D` of length `L` with
    `X = V(C) ∩ V(D)`, `2 ≤ |X| < L`, and `G' - X` connected. -/
lemma build_raw_step1 {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ}
    {x0 : V} (C D : G'.Walk x0 x0) (hC : C.IsCycle) (hD : D.IsCycle)
    (hCL : C.length = L) (hDL : D.length = L)
    (X : Finset V) (hX_eq : X = C.support.toFinset ∩ D.support.toFinset)
    (hX2 : 2 ≤ X.card) (hXL : X.card < L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected) :
    ∃ perm : List ℕ, perm.length = X.card ∧
      (∀ j, 1 ≤ j → j ≤ X.card → j ∈ perm) ∧
      Nonempty (Realization G' L X (step1State X.card perm)) := by
  obtain ⟨u0, v0, hu0C, hu0X, hv0D, hv0X, R0, hR0_path, hR0_pos, hu0_ne_v0, hR0_notX, hR0_int_notC, hR0_int_notD⟩ :=
    find_shortest_bridge_step1 C D hC hD hCL hDL X hX_eq hXL hconn
  let C' := C.rotate u0 hu0C
  let D' := D.rotate v0 hv0D
  have hC'_supp : ∀ z, z ∈ C'.support ↔ z ∈ C.support := fun z => Walk.mem_support_rotate_iff C u0 hu0C
  have hD'_supp : ∀ z, z ∈ D'.support ↔ z ∈ D.support := fun z => Walk.mem_support_rotate_iff D v0 hv0D
  have hX_eq' : X = C'.support.toFinset ∩ D'.support.toFinset := by
    rw [hX_eq]; ext z; simp [hC'_supp, hD'_supp]
  exact build_step1_from_rotated C' D' (hC.rotate hu0C) (hD.rotate hv0D)
    ((Walk.length_rotate C u0 hu0C).trans hCL) ((Walk.length_rotate D v0 hv0D).trans hDL)
    X hX_eq' hX2 hu0X hv0X hu0_ne_v0 R0 hR0_path hR0_pos hR0_notX
    (fun w hw hwu hmem => hR0_int_notC w hw hwu ((hC'_supp w).mp hmem))
    (fun w hw hwv hmem => hR0_int_notD w hw hwv ((hD'_supp w).mp hmem))

/-! ## Section 7: `D_4` Orbit Canonicalization for `t ∈ {2, 3, 4, 5, 6}` -/

def invPerm (t : Nat) (p : List Nat) : List Nat :=
  (List.range t).map fun j => (List.range t).findIdx (fun i => p.getD i 0 == j + 1) + 1

def revCPerm (p : List Nat) : List Nat := p.reverse

def revDPerm (t : Nat) (p : List Nat) : List Nat := p.map (fun j => t + 1 - j)

def d4Image (t : Nat) (p : List Nat) (sw rC rD : Bool) : List Nat :=
  let p1 := if sw then invPerm t p else p
  let p2 := if rC then revCPerm p1 else p1
  if rD then revDPerm t p2 else p2

def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | a :: ta, b :: tb => if a == b then lexLe ta tb else decide (a < b)

def canonD4 (t : Nat) (p : List Nat) : Bool × Bool × Bool × List Nat :=
  let ops : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  ops.foldl (fun best (sw, rC, rD) =>
    let img := d4Image t p sw rC rD
    if lexLe img best.2.2.2 then (sw, rC, rD, img) else best)
    (false, false, false, p)

def isoRevC (t : Nat) : List Nat × List Nat :=
  let K := t + 1
  let vmap := (List.range (K + 1)).map fun w => if w == 0 then 0 else if w == K then K else t + 1 - w
  let emap := (List.range K).map (fun j => t - j) ++ (List.range K).map (fun j => K + j) ++ [2 * K]
  (vmap, emap)

def isoRevD (t : Nat) : List Nat × List Nat :=
  let K := t + 1
  let vmap := List.range (K + 1)
  let emap := List.range K ++ (List.range K).map (fun j => K + (t - j)) ++ [2 * K]
  (vmap, emap)

def isoSwapCD (t : Nat) (p : List Nat) : List Nat × List Nat :=
  let K := t + 1
  -- p2 = invPerm t p; we map vertices/edges of step1State t p2 back to step1State t p
  -- On step1State t p2, vertex i in 1..t is the i-th vertex of D (which was vertex dVert_p(i) in step1State t p!)
  -- Wait: p2[j-1] = i means vertex j of p2 corresponds to vertex i = p2[j-1] of p!
  let p2 := invPerm t p
  let vmap := (List.range (K + 1)).map fun w =>
    if w == 0 then K else if w == K then 0 else p2.getD (w - 1) 0
  let emap := (List.range K).map (fun j => K + j) ++ List.range K ++ [2 * K]
  (vmap, emap)

def listPermsAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, xs => xs.flatMap fun x => (listPermsAux k (xs.filter (· != x))).map (x :: ·)

def allPerms (t : Nat) : List (List Nat) :=
  listPermsAux t ((List.range t).map (· + 1))

lemma mem_listPerms_aux : ∀ (n : ℕ) (xs p : List ℕ),
    xs.length = n → xs.Nodup → p.length = xs.length → (∀ x ∈ xs, x ∈ p) → p ∈ listPermsAux n xs := by
  intro n
  induction n with
  | zero =>
    intro xs p hlen _ hplen _
    cases xs with
    | nil =>
      cases p with
      | nil => simp [listPermsAux]
      | cons _ _ => simp at hplen
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs p hlen hnod hplen hcov
    cases p with
    | nil => simp at hplen; omega
    | cons a tp =>
      have ha_in_xs : a ∈ xs := by
        by_contra hnot
        have hsub : xs.toFinset ⊆ tp.toFinset := by
          intro y hy
          have hmem := hcov y (List.mem_toFinset.mp hy)
          rcases List.mem_cons.mp hmem with rfl | hyt
          · exact absurd (List.mem_toFinset.mp hy) hnot
          · exact List.mem_toFinset.mpr hyt
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnod] at h1
        have h2 := List.toFinset_card_le tp
        simp at hplen
        omega
      let xs' := xs.filter (· != a)
      have hxs'_nod : xs'.Nodup := hnod.filter _
      have hxs'_len : xs'.length = k := by
        have hset : xs'.toFinset = xs.toFinset.erase a := by
          ext y; simp [xs', Finset.mem_erase, bne_iff_ne, and_comm]
        have h1 := List.toFinset_card_of_nodup hxs'_nod
        rw [hset, Finset.card_erase_of_mem (List.mem_toFinset.mpr ha_in_xs),
          List.toFinset_card_of_nodup hnod] at h1
        omega
      have hcov' : ∀ y ∈ xs', y ∈ tp := by
        intro y hy
        simp only [xs', List.mem_filter, bne_iff_ne] at hy
        rcases List.mem_cons.mp (hcov y hy.1) with rfl | hyt
        · exact absurd rfl hy.2
        · exact hyt
      have htp_mem : tp ∈ listPermsAux k xs' :=
        ih xs' tp hxs'_len hxs'_nod (by simp at hplen; omega) hcov'
      dsimp only [listPermsAux]
      rw [List.mem_flatMap]
      exact ⟨a, ha_in_xs, List.mem_map.mpr ⟨tp, htp_mem, rfl⟩⟩

lemma mem_allPerms (t : ℕ) (p : List ℕ) (hlen : p.length = t)
    (hcov : ∀ j, 1 ≤ j → j ≤ t → j ∈ p) : p ∈ allPerms t := by
  apply mem_listPerms_aux t ((List.range t).map (· + 1)) p (by simp)
  · exact List.nodup_range.map (fun _ _ h => by omega)
  · simp [hlen]
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    exact hcov (i + 1) (by omega) (by omega)

def IsPerm (t : ℕ) (p : List ℕ) : Prop :=
  p.length = t ∧ ∀ j, 1 ≤ j → j ≤ t → j ∈ p

def step1DVert (t : ℕ) (p : List ℕ) (j : ℕ) : ℕ :=
  if j == 0 then t + 1 else (List.range t).findIdx (fun idx => p.getD idx 0 == j) + 1

lemma isPerm_props {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    p.Nodup ∧ (∀ i < t, 1 ≤ p.getD i 0 ∧ p.getD i 0 ≤ t) ∧
    (∀ i < t, ∀ j < t, p.getD i 0 = p.getD j 0 → i = j) := by
  have hplen : p.length = t := hp.1
  let S : Finset ℕ := (Finset.range t).image (· + 1)
  have hS_card : S.card = t := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hsub : S ⊆ p.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact List.mem_toFinset.mpr (hp.2 (i + 1) (by omega) (by omega))
  have hcard_ge : t ≤ p.toFinset.card := hS_card ▸ Finset.card_le_card hsub
  have hcard_le : p.toFinset.card ≤ p.length := List.toFinset_card_le p
  have hcard_eq : p.toFinset.card = p.length := by omega
  have hnod : p.Nodup := nodup_of_toFinset_card_eq p hcard_eq
  have heq : p.toFinset = S := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨hnod, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · have hm : p.getD i 0 ∈ p.toFinset := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    rw [heq] at hm
    simp only [S, Finset.mem_image, Finset.mem_range] at hm
    obtain ⟨r, hr, hr_eq⟩ := hm; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hij
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij)

lemma step1DVert_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    (∀ j, 1 ≤ j → j ≤ t → 1 ≤ step1DVert t p j ∧ step1DVert t p j ≤ t ∧
      p.getD (step1DVert t p j - 1) 0 = j) ∧
    (∀ i < t, step1DVert t p (p.getD i 0) = i + 1) ∧
    (∀ j < t + 1, step1DVert t p j < t + 2) ∧
    (∀ a < t + 1, ∀ b < t + 1, step1DVert t p a = step1DVert t p b → a = b) := by
  have hplen : p.length = t := hp.1
  obtain ⟨_, hbounds, hinj⟩ := isPerm_props hp
  have hpos : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ step1DVert t p j ∧ step1DVert t p j ≤ t ∧
      p.getD (step1DVert t p j - 1) 0 = j := by
    intro j hj1 hjt
    have h0 : (j == 0) = false := beq_false_of_ne (by omega)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hp.2 j hj1 hjt)
    have hex : ∃ x ∈ List.range t, (p.getD x 0 == j) = true := by
      refine ⟨idx, List.mem_range.mpr (by omega), ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq, beq_self_eq_true]
    set r := (List.range t).findIdx (fun idx => p.getD idx 0 == j)
    have hr_lt : r < t := by simpa [r] using List.findIdx_lt_length.mpr hex
    have hr_pred : p.getD r 0 = j := by
      have hr_len : r < (List.range t).length := by simp [hr_lt]
      have hpr := List.findIdx_getElem (xs := List.range t) (p := fun idx => p.getD idx 0 == j) (w := hr_len)
      rw [List.getElem_range] at hpr
      exact beq_iff_eq.mp hpr
    have hd : step1DVert t p j = r + 1 := by dsimp only [step1DVert, r]; rw [h0]; rfl
    rw [hd, Nat.add_sub_cancel]
    exact ⟨by omega, by omega, hr_pred⟩
  have hinv : ∀ i < t, step1DVert t p (p.getD i 0) = i + 1 := by
    intro i hi
    have hb := hbounds i hi
    have hsp := hpos (p.getD i 0) hb.1 hb.2
    have heq := hinj (step1DVert t p (p.getD i 0) - 1) (by omega) i hi hsp.2.2
    omega
  have hlt : ∀ j < t + 1, step1DVert t p j < t + 2 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [step1DVert]
    · have := hpos j (by omega) (by omega); omega
  have hdinj : ∀ a < t + 1, ∀ b < t + 1, step1DVert t p a = step1DVert t p b → a = b := by
    intro a ha b hb hab
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · omega
    · subst ha0; have h0 : step1DVert t p 0 = t + 1 := rfl; rw [h0] at hab
      have hbp := hpos b (by omega) (by omega); omega
    · subst hb0; have h0 : step1DVert t p 0 = t + 1 := rfl; rw [h0] at hab
      have hap := hpos a (by omega) (by omega); omega
    · have h1 := hpos a (by omega) (by omega)
      have h2 := hpos b (by omega) (by omega)
      rw [← h1.2.2, ← h2.2.2, hab]
  exact ⟨hpos, hinv, hlt, hdinj⟩

lemma invPerm_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    IsPerm t (invPerm t p) ∧
    (∀ j, 1 ≤ j → j ≤ t → (invPerm t p).getD (j - 1) 0 = step1DVert t p j) ∧
    (∀ i, 1 ≤ i → i ≤ t → step1DVert t (invPerm t p) i = p.getD (i - 1) 0) := by
  obtain ⟨hpos, hinv, _, _⟩ := step1DVert_spec hp
  obtain ⟨_, hbounds, _⟩ := isPerm_props hp
  have hlen : (invPerm t p).length = t := by simp [invPerm]
  have hget : ∀ j, 1 ≤ j → j ≤ t → (invPerm t p).getD (j - 1) 0 = step1DVert t p j := by
    intro j hj1 hjt
    have h0 : (j == 0) = false := beq_false_of_ne (by omega)
    have hlt : j - 1 < t := by omega
    rw [invPerm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some, show j - 1 + 1 = j by omega]
    dsimp only [step1DVert]; rw [h0]; rfl
  have hcov : ∀ i, 1 ≤ i → i ≤ t → i ∈ invPerm t p := by
    intro i hi1 hit
    have hb := hbounds (i - 1) (by omega)
    have hg := hget (p.getD (i - 1) 0) hb.1 hb.2
    rw [hinv (i - 1) (by omega), show i - 1 + 1 = i by omega] at hg
    have hidx : p.getD (i - 1) 0 - 1 < (invPerm t p).length := by omega
    have hmem : (invPerm t p).getD (p.getD (i - 1) 0 - 1) 0 ∈ invPerm t p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem _
    exact hg ▸ hmem
  have hp2 : IsPerm t (invPerm t p) := ⟨hlen, hcov⟩
  refine ⟨hp2, hget, fun i hi1 hit => ?_⟩
  have hb := hbounds (i - 1) (by omega)
  have hsp := (step1DVert_spec hp2).2.1 (p.getD (i - 1) 0 - 1) (by omega)
  rw [hget (p.getD (i - 1) 0) hb.1 hb.2, hinv (i - 1) (by omega), show i - 1 + 1 = i by omega] at hsp
  omega

lemma revCPerm_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    IsPerm t (revCPerm p) ∧
    (∀ j, 1 ≤ j → j ≤ t → step1DVert t (revCPerm p) j = t + 1 - step1DVert t p j) := by
  have hp2 : IsPerm t (revCPerm p) := ⟨by simp [revCPerm, hp.1], fun j h1 h2 => List.mem_reverse.mpr (hp.2 j h1 h2)⟩
  refine ⟨hp2, fun j hj1 hjt => ?_⟩
  have hsp := (step1DVert_spec hp).1 j hj1 hjt
  have hidx : t - step1DVert t p j < t := by omega
  have hget : (revCPerm p).getD (t - step1DVert t p j) 0 = j := by
    have hlt1 : t - step1DVert t p j < (revCPerm p).length := by rw [hp2.1]; exact hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
    simp only [revCPerm, List.getElem_reverse]
    have hlt2 : step1DVert t p j - 1 < p.length := by rw [hp.1]; omega
    have hidx_eq : p.length - 1 - (t - step1DVert t p j) = step1DVert t p j - 1 := by rw [hp.1]; omega
    have hg : p[p.length - 1 - (t - step1DVert t p j)]'(by omega) = p[step1DVert t p j - 1]'hlt2 := by congr 1
    rw [hg]
    have h2 := hsp.2.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at h2
    exact h2
  have hinv := (step1DVert_spec hp2).2.1 (t - step1DVert t p j) hidx
  rw [hget] at hinv
  omega

lemma revDPerm_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    IsPerm t (revDPerm t p) ∧
    (∀ j, 1 ≤ j → j ≤ t → step1DVert t (revDPerm t p) j = step1DVert t p (t + 1 - j)) := by
  obtain ⟨_, hbounds, _⟩ := isPerm_props hp
  have hp2 : IsPerm t (revDPerm t p) := by
    refine ⟨by simp [revDPerm, hp.1], fun j hj1 hjt => ?_⟩
    rw [revDPerm, List.mem_map]
    exact ⟨t + 1 - j, hp.2 (t + 1 - j) (by omega) (by omega), by omega⟩
  refine ⟨hp2, fun j hj1 hjt => ?_⟩
  have hsp := (step1DVert_spec hp).1 (t + 1 - j) (by omega) (by omega)
  have hidx : step1DVert t p (t + 1 - j) - 1 < t := by omega
  have hget : (revDPerm t p).getD (step1DVert t p (t + 1 - j) - 1) 0 = j := by
    have hlt : step1DVert t p (t + 1 - j) - 1 < p.length := by rw [hp.1]; exact hidx
    rw [revDPerm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      Option.map_some, Option.getD_some]
    have h2 := hsp.2.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h2
    omega
  have hinv := (step1DVert_spec hp2).2.1 (step1DVert t p (t + 1 - j) - 1) hidx
  rw [hget] at hinv
  omega

lemma checkIso_step1_of_maps {t : ℕ} (ht : 2 ≤ t) {p1 p2 : List ℕ}
    (hp1 : IsPerm t p1) (hp2 : IsPerm t p2) (swapCD : Bool) (vmapInv emapInv : List ℕ)
    (hvlen : vmapInv.length = t + 2) (helen : emapInv.length = 2 * (t + 1) + 1)
    (hvcov : ∀ v < t + 2, v ∈ vmapInv) (hecov : ∀ i < 2 * (t + 1) + 1, i ∈ emapInv)
    (hrv_in : vmapInv.getD 0 (t + 2) ∈ ([0, t + 1] : List ℕ) ∧ vmapInv.getD (t + 1) (t + 2) ∈ ([0, t + 1] : List ℕ))
    (hrv_rev : ∀ w < t + 2, w ≠ 0 → w ≠ t + 1 → vmapInv.getD w (t + 2) ≠ 0 ∧ vmapInv.getD w (t + 2) ≠ t + 1)
    (hun : ∀ j ∈ (step1State t p2).untouched, emapInv.getD j (2 * (t + 1) + 1) ∈ (step1State t p1).untouched)
    (hre : ∀ j ∈ (step1State t p2).redges, emapInv.getD j (2 * (t + 1) + 1) ∈ (step1State t p1).redges)
    (hedges : ∀ j, j < 2 * (t + 1) + 1 →
      let st1 := step1State t p1
      let st2 := step1State t p2
      let e2 := st2.edges.getD j (0, 0, 2)
      let i := emapInv.getD j 0
      let e1 := st1.edges.getD i (0, 0, 2)
      let va := vmapInv.getD e2.1 (t + 2)
      let vb := vmapInv.getD e2.2.1 (t + 2)
      let mtag := if swapCD && e2.2.2 < 2 then 1 - e2.2.2 else e2.2.2
      e1.2.2 = mtag ∧ ((va = e1.1 ∧ vb = e1.2.1) ∨ (va = e1.2.1 ∧ vb = e1.1))) :
    checkIso (step1State t p1) (step1State t p2) swapCD vmapInv emapInv = true := by
  let K := t + 1
  have hlen1 : (step1State t p1).edges.length = 2 * K + 1 := step1State_edges_len t p1
  have hlen2 : (step1State t p2).edges.length = 2 * K + 1 := step1State_edges_len t p2
  have hspec2 := step1State_edges_spec t p2
  have hdv2 := step1DVert_spec hp2
  unfold checkIso
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, by omega⟩, hvlen⟩, by omega⟩, hvcov⟩, fun i hi => hecov i (by omega)⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < 2 * K + 1 := by omega
    have hmatch := hedges j hj'
    dsimp only at hmatch
    have hwf2 : ((step1State t p2).edges.getD j (0, 0, 2)).1 < K + 1 ∧
        ((step1State t p2).edges.getD j (0, 0, 2)).2.1 < K + 1 ∧
        ((step1State t p2).edges.getD j (0, 0, 2)).1 ≠ ((step1State t p2).edges.getD j (0, 0, 2)).2.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rcases hspec2 j hj with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨_, hv⟩
      · rw [hv]; dsimp
        refine ⟨by omega, (Nat.mod_lt _ (by omega)).trans (by omega), ?_⟩
        by_cases hlast : j + 1 = K
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hv]; dsimp
        have hd1 : step1DVert t p2 (j - K) < K + 1 := hdv2.2.2.1 (j - K) (by omega)
        have hd2 : step1DVert t p2 ((j - K + 1) % K) < K + 1 := hdv2.2.2.1 _ (Nat.mod_lt _ (by omega))
        refine ⟨hd1, hd2, fun heq => ?_⟩
        have harg := hdv2.2.2.2 (j - K) (by omega) ((j - K + 1) % K) (Nat.mod_lt _ (by omega)) heq
        by_cases hlast : j - K + 1 = K
        · rw [hlast, Nat.mod_self] at harg; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at harg; omega
      · rw [hv]; dsimp; omega
    refine ⟨⟨⟨⟨hwf2.1, hwf2.2.1⟩, hwf2.2.2⟩, ?_⟩, hmatch.2⟩
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hmatch.1
  · intro w hw
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with rfl | rfl
    · exact ⟨by omega, by simpa using hrv_in.1⟩
    · exact ⟨by omega, by simpa using hrv_in.2⟩
  · intro w hw
    have hw' : w < t + 2 := by change w < t + 1 + 1 at hw; omega
    by_cases h0 : w = 0
    · right; subst h0; simp [step1State]
    · by_cases hK : w = K
      · right; subst hK; simp [step1State, K]
      · left
        have hr := hrv_rev w hw' h0 hK
        simp only [step1State, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hr.1 h
        · exact hr.2 h
  · simp [step1State]
  · intro j hj
    have hlt : j < 2 * K + 1 := by
      simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj
      rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
    exact ⟨by omega, by rw [hlen1]; exact hun j hj⟩
  · intro j hj
    have hlt : j < 2 * K + 1 := by
      simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨by omega, by rw [hlen1]; exact hre j hj⟩
  · intro j hj hre_mem
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hre_mem
    rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hre_mem with h | h | h | h | h <;> omega
  · intro j hj
    by_cases h0 : j = 0 ∨ j = t ∨ j = K ∨ j = K + t ∨ j = 2 * K
    · right; rcases h0 with rfl | rfl | rfl | rfl | rfl <;> simp [step1State, K]
    · left
      simp only [step1State, List.mem_append, List.mem_map, List.mem_range]
      by_cases hlt : j < K
      · left; exact ⟨j - 1, by omega, by omega⟩
      · right; exact ⟨j - (K + 1), by omega, by omega⟩

lemma step1State_getD_spec (t : ℕ) (p : List ℕ) (e : ℕ) (he : e < 2 * (t + 1) + 1) :
    let K := t + 1
    (step1State t p).edges.getD e (0, 0, 2) =
      if e < K then (e, (e + 1) % K, 0)
      else if e < 2 * K then (step1DVert t p (e - K), step1DVert t p ((e - K + 1) % K), 1)
      else (0, K, 2) := by
  have hlen : (step1State t p).edges.length = 2 * (t + 1) + 1 := step1State_edges_len t p
  have he' : e < (step1State t p).edges.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
  rcases step1State_edges_spec t p e he' with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h3, hv⟩
  · simp only [h1, ↓reduceIte]; exact hv
  · simp only [show ¬ e < t + 1 by omega, h2, ↓reduceIte]; exact hv
  · simp only [show ¬ e < t + 1 by omega, show ¬ e < 2 * (t + 1) by omega, ↓reduceIte]; exact hv

lemma checkIso_step1_swapCD {t : ℕ} (ht : 2 ≤ t) {p : List ℕ} (hp : IsPerm t p) :
    checkIso (step1State t p) (step1State t (invPerm t p)) true (isoSwapCD t p).1 (isoSwapCD t p).2 = true := by
  let K := t + 1
  obtain ⟨hp2, hinv_get, hdv_inv⟩ := invPerm_spec hp
  obtain ⟨hdv_pos, hdv_invp, _, _⟩ := step1DVert_spec hp
  obtain ⟨_, hbounds, _⟩ := isPerm_props hp
  have hv_at : ∀ w < K + 1, ∀ d, (isoSwapCD t p).1.getD w d =
      if w = 0 then K else if w = K then 0 else step1DVert t p w := by
    intro w hw d
    rw [isoSwapCD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
      Option.map_some, Option.getD_some]
    by_cases h0 : w = 0
    · subst h0; simp [K]
    · by_cases hK : w = t + 1
      · subst hK; simp [show (t + 1 == 0) = false from beq_false_of_ne (by omega), K]
      · simp only [show (w == 0) = false from beq_false_of_ne h0,
          show (w == t + 1) = false from beq_false_of_ne hK, Bool.false_eq_true, ↓reduceIte,
          if_neg h0, if_neg (show w ≠ K by omega)]
        exact hinv_get w (by omega) (by omega)
  have he_at : ∀ j < 2 * K + 1, ∀ d, (isoSwapCD t p).2.getD j d =
      if j < K then K + j else if j < 2 * K then j - K else 2 * K := by
    intro j hj d
    rw [List.getD_eq_getElem?_getD]; dsimp only [isoSwapCD]
    by_cases h1 : j < t + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range h1]
      simp [show j < K by omega, K]
    · by_cases h2 : j < 2 * (t + 1)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        have hlt : j - ((List.range (t + 1)).map (fun j => t + 1 + j)).length < t + 1 := by simp; omega
        rw [List.getElem?_range hlt]
        simp [show ¬ j < K by omega, show j < 2 * K by omega, K]
      · rw [List.getElem?_append_right (by simp; omega)]
        have hz : j - ((List.range (t + 1)).map (fun j => t + 1 + j) ++ List.range (t + 1)).length = 0 := by simp; omega
        rw [hz]; simp [show ¬ j < K by omega, show ¬ j < 2 * K by omega, K]
  apply checkIso_step1_of_maps ht hp hp2 true (isoSwapCD t p).1 (isoSwapCD t p).2
  · simp [isoSwapCD]
  · simp [isoSwapCD]; omega
  · intro v hv
    simp only [isoSwapCD, List.mem_map, List.mem_range]
    by_cases h0 : v = 0
    · exact ⟨K, by omega, by subst h0; simp [K]⟩
    · by_cases hK : v = K
      · exact ⟨0, by omega, by subst hK; simp [K]⟩
      · have hb := hbounds (v - 1) (by omega)
        refine ⟨p.getD (v - 1) 0, by omega, ?_⟩
        simp only [show (p.getD (v - 1) 0 == 0) = false from beq_false_of_ne (by omega),
          show (p.getD (v - 1) 0 == t + 1) = false from beq_false_of_ne (by omega),
          Bool.false_eq_true, ↓reduceIte]
        rw [hinv_get _ hb.1 hb.2, hdv_invp (v - 1) (by omega)]; omega
  · intro i hi
    simp only [isoSwapCD, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    by_cases h1 : i < K
    · left; right; omega
    · by_cases h2 : i < 2 * K
      · left; left; exact ⟨i - K, by omega, by omega⟩
      · right; omega
  · constructor
    · rw [hv_at 0 (by omega)]; simp [K]
    · rw [hv_at K (by omega)]; simp [show K ≠ 0 by omega]
  · intro w hw h0 hK
    rw [hv_at w (by omega), if_neg h0, if_neg hK]
    have := hdv_pos w (by omega) (by omega); omega
  · intro j hj
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · right; rw [he_at (r + 1) (by omega)]; simp only [show r + 1 < K by omega, ↓reduceIte]
      exact ⟨r, hr, by omega⟩
    · left; rw [he_at (r + (t + 1 + 1)) (by omega)]
      simp only [show ¬ r + (t + 1 + 1) < K by omega, show r + (t + 1 + 1) < 2 * K by omega, ↓reduceIte]
      exact ⟨r, hr, by omega⟩
  · intro j hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | hj | hj | hj | hj
    · rw [he_at 0 (by omega)]; simp [K]
    · rw [hj, he_at t (by omega)]; simp [show t < K by omega, K]
    · rw [hj, he_at K (by omega)]; simp [K]
    · rw [hj, he_at (K + t) (by omega)]; simp [show ¬ K + t < K by omega, show K + t < 2 * K by omega, K]
    · rw [hj, he_at (2 * K) (by omega)]; simp [show ¬ 2 * K < K by omega, K]
  · intro j hj
    dsimp only
    rw [step1State_getD_spec t (invPerm t p) j hj, he_at j hj]
    by_cases h1 : j < t + 1
    · simp only [h1, show j < K by omega, ↓reduceIte]
      rw [step1State_getD_spec t p (K + j) (by omega)]
      simp only [show ¬ K + j < t + 1 by omega, show K + j < 2 * (t + 1) by omega, ↓reduceIte,
        show K + j - (t + 1) = j by omega]
      refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
      · rw [hv_at j (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; simp [step1DVert, K]
        · simp [hj0, show j ≠ K by omega]
      · rw [hv_at ((j + 1) % K) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega)))]
        by_cases hm0 : (j + 1) % K = 0
        · rw [hm0]; simp [step1DVert, K]
        · simp [hm0, show (j + 1) % K ≠ K by have := Nat.mod_lt (j + 1) (show 0 < K by omega); omega]; rfl
    · by_cases h2 : j < 2 * (t + 1)
      · simp only [h1, h2, show ¬ j < K by omega, show j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (j - K) (by omega)]
        simp only [show j - K < t + 1 by omega, ↓reduceIte]
        have hv_dv : ∀ r < K, (isoSwapCD t p).1.getD (step1DVert t (invPerm t p) r) (t + 2) = r := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0; simp only [step1DVert, beq_self_eq_true, ↓reduceIte]
            rw [hv_at K (by omega)]; simp [show K ≠ 0 by omega]
          · rw [hdv_inv r (by omega) (by omega)]
            have hb := hbounds (r - 1) (by omega)
            rw [hv_at _ (by omega), if_neg (by omega), if_neg (by omega), hdv_invp (r - 1) (by omega)]
            omega
        refine ⟨rfl, Or.inl ⟨hv_dv (j - K) (by omega), hv_dv ((j - K + 1) % K) (Nat.mod_lt _ (by omega))⟩⟩
      · simp only [h1, h2, show ¬ j < K by omega, show ¬ j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (2 * K) (by omega)]
        simp only [show ¬ 2 * K < t + 1 by omega, show ¬ 2 * K < 2 * (t + 1) by omega, ↓reduceIte]
        refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · rw [hv_at 0 (by omega)]; simp [K]
        · rw [hv_at K (by omega)]; simp [show K ≠ 0 by omega]

lemma checkIso_step1_revC {t : ℕ} (ht : 2 ≤ t) {p : List ℕ} (hp : IsPerm t p) :
    checkIso (step1State t p) (step1State t (revCPerm p)) false (isoRevC t).1 (isoRevC t).2 = true := by
  let K := t + 1
  obtain ⟨hp2, hdv_rev⟩ := revCPerm_spec hp
  obtain ⟨hdv_pos, _, _, _⟩ := step1DVert_spec hp
  have hv_at : ∀ w < K + 1, ∀ d, (isoRevC t).1.getD w d =
      if w = 0 then 0 else if w = K then K else K - w := by
    intro w hw d
    rw [isoRevC, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
      Option.map_some, Option.getD_some]
    by_cases h0 : w = 0
    · subst h0; simp
    · by_cases hK : w = t + 1
      · subst hK; simp [show (t + 1 == 0) = false from beq_false_of_ne (by omega), K]
      · simp [show (w == 0) = false from beq_false_of_ne h0,
          show (w == t + 1) = false from beq_false_of_ne hK, h0, hK, K]
  have he_at : ∀ j < 2 * K + 1, ∀ d, (isoRevC t).2.getD j d =
      if j < K then t - j else if j < 2 * K then j else 2 * K := by
    intro j hj d
    rw [List.getD_eq_getElem?_getD]; dsimp only [isoRevC]
    by_cases h1 : j < t + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range h1]
      simp [show j < K by omega]
    · by_cases h2 : j < 2 * (t + 1)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        have hlt : j - ((List.range (t + 1)).map (fun j => t - j)).length < t + 1 := by simp; omega
        rw [List.getElem?_map, List.getElem?_range hlt]
        simp [show ¬ j < K by omega, show j < 2 * K by omega]; omega
      · rw [List.getElem?_append_right (by simp; omega)]
        have hz : j - ((List.range (t + 1)).map (fun j => t - j) ++ (List.range (t + 1)).map (fun j => t + 1 + j)).length = 0 := by
          simp; omega
        rw [hz]; simp [show ¬ j < K by omega, show ¬ j < 2 * K by omega, K]
  apply checkIso_step1_of_maps ht hp hp2 false (isoRevC t).1 (isoRevC t).2
  · simp [isoRevC]
  · simp [isoRevC]; omega
  · intro v hv
    simp only [isoRevC, List.mem_map, List.mem_range]
    by_cases h0 : v = 0
    · exact ⟨0, by omega, by subst h0; simp⟩
    · by_cases hK : v = K
      · exact ⟨K, by omega, by subst hK; simp [K]⟩
      · refine ⟨K - v, by omega, ?_⟩
        simp only [show (K - v == 0) = false from beq_false_of_ne (by omega),
          show (K - v == t + 1) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte]
        omega
  · intro i hi
    simp only [isoRevC, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    by_cases h1 : i < K
    · left; left; exact ⟨t - i, by omega, by omega⟩
    · by_cases h2 : i < 2 * K
      · left; right; exact ⟨i - K, by omega, by omega⟩
      · right; omega
  · constructor
    · rw [hv_at 0 (by omega)]; simp
    · rw [hv_at K (by omega)]; simp [K]
  · intro w hw h0 hK
    rw [hv_at w (by omega), if_neg h0, if_neg hK]; omega
  · intro j hj
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · left; rw [he_at (r + 1) (by omega)]; simp only [show r + 1 < K by omega, ↓reduceIte]
      exact ⟨t - 2 - r, by omega, by omega⟩
    · right; rw [he_at (r + (t + 1 + 1)) (by omega)]
      simp only [show ¬ r + (t + 1 + 1) < K by omega, show r + (t + 1 + 1) < 2 * K by omega, ↓reduceIte]
      exact ⟨r, hr, rfl⟩
  · intro j hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | hj | hj | hj | hj
    · rw [he_at 0 (by omega)]; simp [K]
    · rw [hj, he_at t (by omega)]; simp [show t < K by omega]
    · rw [hj, he_at K (by omega)]; simp [K]
    · rw [hj, he_at (K + t) (by omega)]; simp [show ¬ K + t < K by omega, show K + t < 2 * K by omega, K]
    · rw [hj, he_at (2 * K) (by omega)]; simp [show ¬ 2 * K < K by omega, K]
  · intro j hj
    dsimp only
    rw [step1State_getD_spec t (revCPerm p) j hj, he_at j hj]
    by_cases h1 : j < t + 1
    · simp only [h1, show j < K by omega, ↓reduceIte]
      rw [step1State_getD_spec t p (t - j) (by omega)]
      simp only [show t - j < t + 1 by omega, ↓reduceIte]
      refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
      · rw [hv_at j (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [if_neg hj0, if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hv_at ((j + 1) % K) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega)))]
        by_cases hlast : j = t
        · subst hlast; simp [K]
        · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_neg (by omega)]; omega
    · by_cases h2 : j < 2 * (t + 1)
      · simp only [h1, h2, show ¬ j < K by omega, show j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p j (by omega)]
        simp only [h1, h2, ↓reduceIte]
        have hv_dv : ∀ r < K, (isoRevC t).1.getD (step1DVert t (revCPerm p) r) (t + 2) = step1DVert t p r := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0; simp only [step1DVert, beq_self_eq_true, ↓reduceIte]
            rw [hv_at K (by omega)]; simp [K]
          · rw [hdv_rev r (by omega) (by omega)]
            have hd := hdv_pos r (by omega) (by omega)
            rw [hv_at _ (by omega), if_neg (by omega), if_neg (by omega)]; omega
        refine ⟨rfl, Or.inl ⟨hv_dv (j - K) (by omega), hv_dv ((j - K + 1) % K) (Nat.mod_lt _ (by omega))⟩⟩
      · simp only [h1, h2, show ¬ j < K by omega, show ¬ j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (2 * K) (by omega)]
        simp only [show ¬ 2 * K < t + 1 by omega, show ¬ 2 * K < 2 * (t + 1) by omega, ↓reduceIte]
        refine ⟨rfl, Or.inl ⟨by rw [hv_at 0 (by omega)]; simp, by rw [hv_at K (by omega)]; simp [K]⟩⟩

lemma checkIso_step1_revD {t : ℕ} (ht : 2 ≤ t) {p : List ℕ} (hp : IsPerm t p) :
    checkIso (step1State t p) (step1State t (revDPerm t p)) false (isoRevD t).1 (isoRevD t).2 = true := by
  let K := t + 1
  obtain ⟨hp2, hdv_rev⟩ := revDPerm_spec hp
  have hv_at : ∀ w < K + 1, ∀ d, (isoRevD t).1.getD w d = w := by
    intro w hw d
    rw [isoRevD, List.getD_eq_getElem?_getD, List.getElem?_range hw, Option.getD_some]
  have he_at : ∀ j < 2 * K + 1, ∀ d, (isoRevD t).2.getD j d =
      if j < K then j else if j < 2 * K then K + (t - (j - K)) else 2 * K := by
    intro j hj d
    rw [List.getD_eq_getElem?_getD]; dsimp only [isoRevD]
    by_cases h1 : j < t + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_range h1]
      simp [show j < K by omega]
    · by_cases h2 : j < 2 * (t + 1)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        have hlt : j - (List.range (t + 1)).length < t + 1 := by simp; omega
        rw [List.getElem?_map, List.getElem?_range hlt]
        simp [show ¬ j < K by omega, show j < 2 * K by omega, K]
      · rw [List.getElem?_append_right (by simp; omega)]
        have hz : j - (List.range (t + 1) ++ (List.range (t + 1)).map (fun j => t + 1 + (t - j))).length = 0 := by
          simp; omega
        rw [hz]; simp [show ¬ j < K by omega, show ¬ j < 2 * K by omega, K]
  apply checkIso_step1_of_maps ht hp hp2 false (isoRevD t).1 (isoRevD t).2
  · simp [isoRevD]
  · simp [isoRevD]; omega
  · intro v hv; simp [isoRevD, hv]
  · intro i hi
    simp only [isoRevD, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    by_cases h1 : i < K
    · left; left; exact h1
    · by_cases h2 : i < 2 * K
      · left; right; exact ⟨t - (i - K), by omega, by omega⟩
      · right; omega
  · exact ⟨by rw [hv_at 0 (by omega)]; simp, by rw [hv_at K (by omega)]; simp [K]⟩
  · intro w hw h0 hK; rw [hv_at w (by omega)]; exact ⟨h0, hK⟩
  · intro j hj
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · left; rw [he_at (r + 1) (by omega)]; simp only [show r + 1 < K by omega, ↓reduceIte]
      exact ⟨r, hr, rfl⟩
    · right; rw [he_at (r + (t + 1 + 1)) (by omega)]
      simp only [show ¬ r + (t + 1 + 1) < K by omega, show r + (t + 1 + 1) < 2 * K by omega, ↓reduceIte]
      exact ⟨t - 2 - r, by omega, by omega⟩
  · intro j hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | hj | hj | hj | hj
    · rw [he_at 0 (by omega)]; simp [K]
    · rw [hj, he_at t (by omega)]; simp [show t < K by omega]
    · rw [hj, he_at K (by omega)]; simp [K]
    · rw [hj, he_at (K + t) (by omega)]; simp [show ¬ K + t < K by omega, show K + t < 2 * K by omega, K]
    · rw [hj, he_at (2 * K) (by omega)]; simp [show ¬ 2 * K < K by omega, K]
  · intro j hj
    dsimp only
    rw [step1State_getD_spec t (revDPerm t p) j hj, he_at j hj]
    by_cases h1 : j < t + 1
    · simp only [h1, show j < K by omega, ↓reduceIte]
      rw [step1State_getD_spec t p j (by omega)]
      simp only [h1, ↓reduceIte]
      refine ⟨rfl, Or.inl ⟨hv_at j (by omega) _, hv_at ((j + 1) % K) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))) _⟩⟩
    · by_cases h2 : j < 2 * (t + 1)
      · simp only [h1, h2, show ¬ j < K by omega, show j < 2 * K by omega, ↓reduceIte]
        set r := j - K
        have hr : r < K := by omega
        rw [step1State_getD_spec t p (K + (t - r)) (by omega)]
        simp only [show ¬ K + (t - r) < t + 1 by omega, show K + (t - r) < 2 * (t + 1) by omega,
          ↓reduceIte, show K + (t - r) - (t + 1) = t - r by omega]
        have hd1 := (step1DVert_spec hp2).2.2.1 r hr
        have hd2 := (step1DVert_spec hp2).2.2.1 ((r + 1) % K) (Nat.mod_lt _ (by omega))
        rw [hv_at _ hd1, hv_at _ hd2]
        refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · by_cases hr0 : r = 0
          · rw [hr0]; simp [step1DVert]
          · rw [hdv_rev r (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
            congr 1; omega
        · by_cases hlast : r = t
          · rw [hlast]; simp [step1DVert, K]
          · rw [Nat.mod_eq_of_lt (by omega), hdv_rev (r + 1) (by omega) (by omega)]
            congr 1; omega
      · simp only [h1, h2, show ¬ j < K by omega, show ¬ j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (2 * K) (by omega)]
        simp only [show ¬ 2 * K < t + 1 by omega, show ¬ 2 * K < 2 * (t + 1) by omega, ↓reduceIte]
        refine ⟨rfl, Or.inl ⟨hv_at 0 (by omega) _, hv_at K (by omega) _⟩⟩

lemma canonD4_spec (t : ℕ) (p : List ℕ) :
    (canonD4 t p).2.2.2 = d4Image t p (canonD4 t p).1 (canonD4 t p).2.1 (canonD4 t p).2.2.1 := by
  have haux : ∀ (ops : List (Bool × Bool × Bool)) (init : Bool × Bool × Bool × List ℕ),
      init.2.2.2 = d4Image t p init.1 init.2.1 init.2.2.1 →
      let res := ops.foldl (fun best (sw, rC, rD) =>
        let img := d4Image t p sw rC rD
        if lexLe img best.2.2.2 then (sw, rC, rD, img) else best) init
      res.2.2.2 = d4Image t p res.1 res.2.1 res.2.2.1 := by
    intro ops
    induction ops with
    | nil => intro init h; exact h
    | cons op rest ih =>
      intro init h
      rcases op with ⟨sw, rC, rD⟩
      dsimp only [List.foldl_cons]
      apply ih
      split_ifs
      · rfl
      · exact h
  exact haux _ (false, false, false, p) (by simp [d4Image])

lemma d4_pullback {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (t : ℕ) (ht2 : 2 ≤ t) (_ht8 : t ≤ 8) (p : List ℕ)
    (hlen : p.length = t) (hcov : ∀ j, 1 ≤ j → j ≤ t → j ∈ p)
    (ρ : Realization G' L X (step1State t p)) :
    Nonempty (Realization G' L X (step1State t (canonD4 t p).2.2.2)) := by
  have hp : IsPerm t p := ⟨hlen, hcov⟩
  set sw := (canonD4 t p).1
  set rC := (canonD4 t p).2.1
  set rD := (canonD4 t p).2.2.1
  set img := (canonD4 t p).2.2.2
  have himg : img = d4Image t p sw rC rD := canonD4_spec t p
  set p1 := if sw then invPerm t p else p
  have hp1 : IsPerm t p1 := by
    by_cases hsw : sw = true
    · rw [show p1 = invPerm t p by simp [p1, hsw]]; exact (invPerm_spec hp).1
    · rw [show p1 = p by simp [p1, Bool.eq_false_iff.mpr hsw]]; exact hp
  have ρ1 : Realization G' L X (step1State t p1) := by
    by_cases hsw : sw = true
    · rw [show p1 = invPerm t p by simp [p1, hsw]]
      exact iso_pullback ρ true (isoSwapCD t p).1 (isoSwapCD t p).2 (checkIso_step1_swapCD ht2 hp)
    · rw [show p1 = p by simp [p1, Bool.eq_false_iff.mpr hsw]]; exact ρ
  set p2 := if rC then revCPerm p1 else p1
  have hp2 : IsPerm t p2 := by
    by_cases hrC : rC = true
    · rw [show p2 = revCPerm p1 by simp [p2, hrC]]; exact (revCPerm_spec hp1).1
    · rw [show p2 = p1 by simp [p2, Bool.eq_false_iff.mpr hrC]]; exact hp1
  have ρ2 : Realization G' L X (step1State t p2) := by
    by_cases hrC : rC = true
    · rw [show p2 = revCPerm p1 by simp [p2, hrC]]
      exact iso_pullback ρ1 false (isoRevC t).1 (isoRevC t).2 (checkIso_step1_revC ht2 hp1)
    · rw [show p2 = p1 by simp [p2, Bool.eq_false_iff.mpr hrC]]; exact ρ1
  have ρ3 : Realization G' L X (step1State t img) := by
    rw [himg, d4Image]
    by_cases hrD : rD = true
    · simp only [hrD, ↓reduceIte]
      exact iso_pullback ρ2 false (isoRevD t).1 (isoRevD t).2 (checkIso_step1_revD ht2 hp2)
    · simp only [Bool.eq_false_iff.mpr hrD, Bool.false_eq_true, ↓reduceIte]
      exact ρ2
  exact ⟨ρ3⟩

end EightCone

namespace EightCone
open SimpleGraph

def packedIncidence : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => Nat.lor (Nat.shiftLeft (packedIncidence es) 1)
      (Nat.lor (Nat.shiftLeft 1 (Nat.mul e.1 32)) (Nat.shiftLeft 1 (Nat.mul e.2.1 32)))

def coloured : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => Nat.add (Nat.shiftLeft (coloured es) 1) (bif Nat.ble e.2.2 1 then 1 else 0)

def packSum : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => Nat.add (Nat.shiftLeft (packSum es) 6) (Nat.add e.1 e.2.1)

/-- Locate a candidate in a row of up to 32 edge bits by five comparisons.
The walk checker also tests the proposed bit explicitly. -/
def scanIndex (x : ℕ) : ℕ :=
  let a := bif Nat.ble 65536 x then 16 else 0
  let b := bif Nat.ble 256 (Nat.shiftRight x a) then Nat.add a 8 else a
  let c := bif Nat.ble 16 (Nat.shiftRight x b) then Nat.add b 4 else b
  let d := bif Nat.ble 4 (Nat.shiftRight x c) then Nat.add c 2 else c
  Nat.land 31 (bif Nat.ble 2 (Nat.shiftRight x d) then Nat.add d 1 else d)

def fastWalk (start sums table : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun n rh v m vis =>
      bif Nat.beq m 0 then Nat.beq v start && Nat.ble n 28 else
      let choices := Nat.land m (Nat.shiftRight table (Nat.mul 32 v))
      let i := scanIndex choices
      let next := Nat.sub (Nat.land (Nat.shiftRight sums (Nat.mul 6 i)) 63) v
      choices.testBit i && Nat.beq (Nat.land (Nat.shiftLeft 1 v) vis) 0 &&
        rh next (Nat.xor m (Nat.shiftLeft 1 i)) (Nat.lor vis (Nat.shiftLeft 1 v)))

lemma fastWalk_succ (start sums table n v m vis : ℕ) :
    fastWalk start sums table (n+1) v m vis =
    (bif Nat.beq m 0 then Nat.beq v start && Nat.ble n 28 else
      let choices := Nat.land m (Nat.shiftRight table (Nat.mul 32 v))
      let i := scanIndex choices
      let next := Nat.sub (Nat.land (Nat.shiftRight sums (Nat.mul 6 i)) 63) v
      choices.testBit i && Nat.beq (Nat.land (Nat.shiftLeft 1 v) vis) 0 &&
        fastWalk start sums table n next (Nat.xor m (Nat.shiftLeft 1 i))
          (Nat.lor vis (Nat.shiftLeft 1 v))) := rfl

def pairOK (st : GState) (mask : ℕ) : Bool :=
  let t := packedIncidence st.edges
  let c := coloured st.edges
  let w := fastWalk 1 (packSum st.edges) t 32 1
  Nat.ble 2 st.nv && Nat.ble st.nv 32 && Nat.ble st.edges.length 32 &&
    !(Nat.beq (Nat.lor mask c) c) && w mask 0 && w (Nat.xor mask c) 0

lemma incidence_bit {es : List (ℕ × ℕ × ℕ)} {z : ℕ}
    (h : (packedIncidence es).testBit z = true) :
    ∃ j, ∃ hj : j < es.length,
      z = 32 * es[j].1 + j ∨ z = 32 * es[j].2.1 + j := by
  induction es generalizing z with
  | nil => simp [packedIncidence] at h
  | cons e es ih =>
    change (((packedIncidence es <<< 1) |||
      ((1 <<< (e.1 * 32)) ||| (1 <<< (e.2.1 * 32)))).testBit z = true) at h
    have hpow (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [Nat.testBit_or, Bool.or_eq_true, hpow, decide_eq_true_eq] at h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hz, h⟩ | h | h
    · obtain ⟨j, hj, hw⟩ := ih h
      refine ⟨j+1, by simpa using hj, ?_⟩
      simp only [List.getElem_cons_succ]
      omega
    · refine ⟨0, by simp, Or.inl ?_⟩
      simp only [List.getElem_cons_zero]
      omega
    · refine ⟨0, by simp, Or.inr ?_⟩
      simp only [List.getElem_cons_zero]
      omega

lemma packSum_get {es : List (ℕ × ℕ × ℕ)} {i : ℕ}
    (h : ∀ j (hj : j < es.length), es[j].1 + es[j].2.1 < 64)
    (hi : i < es.length) :
    ((packSum es >>> (6*i)) &&& 63) = es[i].1 + es[i].2.1 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    have he : e.1 + e.2.1 < 64 := h 0 (by simp)
    have he' : packSum (e :: es) = 64 * packSum es + (e.1 + e.2.1) := by
      change (packSum es <<< 6) + _ = _
      rw [Nat.shiftLeft_eq, Nat.mul_comm]
      rfl
    rw [he']
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero, show (63 : ℕ) = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      change _ % 64 = e.1 + e.2.1
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he]
    | succ i =>
      rw [show 6 * (i+1) = 6 + 6 * i by omega, Nat.shiftRight_add]
      have hshift : (64 * packSum es + (e.1 + e.2.1)) >>> 6 = packSum es := by
        rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ)^6 = 64 from rfl,
          Nat.mul_add_div (by decide : 64 > 0), Nat.div_eq_of_lt he, Nat.add_zero]
      rw [hshift, List.getElem_cons_succ]
      apply ih _ (by simpa using hi)
      intro j hj
      exact h (j+1) (by simpa using hj)

lemma coloured_bit (es : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    (coloured es).testBit i = true ↔ (es.getD i (0,0,2)).2.2 < 2 := by
  induction es generalizing i with
  | nil => simp [coloured, List.getD]
  | cons e es ih =>
    have hc : coloured (e :: es) = 2 * coloured es + (if e.2.2 ≤ 1 then 1 else 0) := by
      change (coloured es <<< 1) + (bif Nat.ble e.2.2 1 then 1 else 0) = _
      rw [Nat.shiftLeft_eq, pow_one, Nat.mul_comm]
      by_cases h : e.2.2 ≤ 1
      · simp [Nat.ble_eq_true_of_le h, h]
      · have hn : Nat.ble e.2.2 1 = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq]
          exact h
        simp [hn, h]
    rw [hc]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.mul_add_mod]
      change decide _ = true ↔ e.2.2 < 2
      split_ifs <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 2 > 0)]
      have hz : (if e.2.2 ≤ 1 then 1 else 0) / 2 = (0 : ℕ) := by split <;> decide
      rw [hz, Nat.add_zero]
      exact ih i

lemma test_single_bit (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

lemma incidence_next {es : List (ℕ × ℕ × ℕ)} {m v : ℕ}
    (he : es.length ≤ 32)
    (h : (m &&& (packedIncidence es >>> (32*v))).testBit
      (scanIndex (m &&& (packedIncidence es >>> (32*v)))) = true) :
    let i := scanIndex (m &&& (packedIncidence es >>> (32*v)))
    ∃ hi : i < es.length, m.testBit i = true ∧ (es[i].1 = v ∨ es[i].2.1 = v) := by
  dsimp only
  set i := scanIndex (m &&& (packedIncidence es >>> (32*v)))
  have hi : i < 32 := by
    unfold i scanIndex
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide : (31 : ℕ) < 32)
  simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h
  obtain ⟨j, hj, hw⟩ := incidence_bit h.2
  change 32*v+i = 32*es[j].1+j ∨ 32*v+i = 32*es[j].2.1+j at hw
  have hij : i = j := by omega
  subst j
  exact ⟨hj, h.1, by omega⟩

lemma fastWalk_ok {nv start : ℕ} {es : List (ℕ × ℕ × ℕ)} {n m v vis : ℕ} {seen : List ℕ}
    (hnv : nv ≤ 32) (he : es.length ≤ 32)
    (hw : ∀ j (hj : j < es.length), es[j].1 < nv ∧ es[j].2.1 < nv ∧ es[j].1 ≠ es[j].2.1)
    (hv : ∀ a, a ∈ seen ↔ vis.testBit a = true)
    (h : fastWalk start (packSum es) (packedIncidence es) n v m vis = true) :
    ∃ l : List ℕ, checkWalk nv es start v l seen = true ∧
      (∀ a, a ∈ l ↔ m.testBit a = true) ∧ n ≤ l.length + 29 := by
  induction n generalizing v m vis seen with
  | zero => simp [fastWalk] at h
  | succ n ih =>
    by_cases hm : m = 0
    · subst m
      simp only [fastWalk_succ, Nat.beq_refl, cond_true, Bool.and_eq_true,
        Nat.beq_eq, Nat.ble_eq] at h
      refine ⟨[], ?_, ?_, ?_⟩
      · simp [checkWalk, h.1]
      · simp
      · simp only [List.length_nil]
        omega
    have hm' : Nat.beq m 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hm
    simp only [fastWalk_succ, hm', cond_false, Bool.and_eq_true,
      Nat.beq_eq, Nat.land_eq, Nat.shiftRight_eq', Nat.shiftLeft_eq', Nat.xor_eq, Nat.lor_eq] at h
    let i := scanIndex (m &&& (packedIncidence es >>> (32*v)))
    obtain ⟨⟨hchoice, hclear⟩, hnext⟩ := h
    obtain ⟨hi, hbit, hinc⟩ := incidence_next he hchoice
    change i < es.length at hi
    change m.testBit i = true at hbit
    change es[i].1 = v ∨ es[i].2.1 = v at hinc
    let next := es[i].1 + es[i].2.1 - v
    have hs : ((packSum es >>> (6*i)) &&& 63) = es[i].1 + es[i].2.1 :=
      packSum_get (fun j hj => by have := hw j hj; omega) hi
    change fastWalk _ _ _ n (((packSum es >>> (6*i)) &&& 63) - v)
      (m ^^^ (1 <<< i)) (vis ||| (1 <<< v)) = true at hnext
    rw [hs] at hnext
    have hv' : ∀ a, a ∈ v :: seen ↔ (vis ||| (1 <<< v)).testBit a = true := by
      intro a
      simp only [Nat.testBit_or, test_single_bit, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons, hv]
      exact ⟨fun h => h.elim (fun e => Or.inr e.symm) Or.inl,
        fun h => h.elim Or.inr (fun e => Or.inl e.symm)⟩
    obtain ⟨l, hl, hlm, hlen⟩ := ih hv' hnext
    have hnot : v ∉ seen := by
      intro hvs
      have hh := congrArg (fun u => Nat.testBit u v) hclear
      change ((1 <<< v) &&& vis).testBit v = (0 : ℕ).testBit v at hh
      simp [(hv v).mp hvs] at hh
    have hnoti : i ∉ l := by
      rw [hlm]
      simp [Nat.testBit_xor, hbit]
    refine ⟨i :: l, ?_, ?_, ?_⟩
    · have hnv' := hw i hi
      have hn : next < nv := by dsimp [next]; omega
      have heq : (if es[i].1 == v then es[i].2.1 else
          if es[i].2.1 == v then es[i].1 else nv) = next := by
        simp only [beq_iff_eq, next]
        split_ifs <;> omega
      rw [checkWalk, List.getElem?_eq_getElem hi]
      simp only [heq, hn, hnot, hnoti, decide_true, decide_false, Bool.not_false,
        Bool.and_true, if_true]
      exact hl
    · intro a
      by_cases ha : a = i
      · subst a; simp [hbit]
      rw [List.mem_cons, hlm, Nat.testBit_xor, test_single_bit]
      simp [ha, Ne.symm ha]
    · simp only [List.length_cons]
      omega

lemma pair_unsat {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V} {st : GState}
    (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (mask : ℕ) (hchk : pairOK st mask = true) : False := by
  let s := Finset.range st.edges.length
  let tag := fun i => (st.edges.getD i (0, 0, 2)).2.2
  have hcyc (l : List ℕ) (h : isValidCycle st.nv st.edges 1 l = true) :
      (∑ i ∈ s, if i ∈ l then (edgeLen ρ i : Int) else 0) ≤ (L : Int) := by
    have hl := lift_cycle_le ρ hmax 1 l h
    simp only [isValidCycle, Bool.and_eq_true] at h
    obtain ⟨hn, hb⟩ := checkWalk_nodup_edges st.nv st.edges 1 1 l []
      h.2
    rw [← sum_edgeLen_eq_finset ρ l hn hb]
    exact_mod_cast hl
  have hnz (a b : ℕ) : (!Nat.beq a b) = true ↔ a ≠ b := by
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  simp only [pairOK, Bool.and_eq_true, Nat.ble_eq, hnz, Nat.lor_eq, Nat.xor_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hn, hnv⟩, he⟩, hstrict⟩, hlw⟩, hrw⟩ := hchk
  have hempty : ∀ i, i ∈ ([] : List ℕ) ↔ (0 : ℕ).testBit i = true := by simp
  obtain ⟨left, hleft, hml, hll⟩ := fastWalk_ok hnv he ρ.edges_wf hempty hlw
  obtain ⟨right, hright, hmr, hlr'⟩ := fastWalk_ok hnv he ρ.edges_wf hempty hrw
  have hl : isValidCycle st.nv st.edges 1 left = true := by
    simp only [isValidCycle, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, hleft⟩
  have hr : isValidCycle st.nv st.edges 1 right = true := by
    simp only [isValidCycle, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, hright⟩
  have hcov (i : ℕ) : (2 ≤ tag i ∨ i ∈ left) ∨ i ∈ right := by
    by_cases htag : 2 ≤ tag i
    · exact Or.inl (Or.inl htag)
    have hbit := (coloured_bit st.edges i).mpr (lt_of_not_ge htag)
    rw [hml, hmr, Nat.testBit_xor, hbit]
    cases mask.testBit i <;> simp
  have hex : ∃ j, mask.testBit j = true ∧ (coloured st.edges).testBit j = false := by
    by_contra! hh
    apply hstrict
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or]
    cases h : mask.testBit j
    · simp
    · have h' := hh j h
      cases h'' : (coloured st.edges).testBit j <;> simp [h''] at h' ⊢
  obtain ⟨j, hjmask, hjcol⟩ := hex
  have hjmem := (hml j).mpr hjmask
  have hj := (checkWalk_nodup_edges st.nv st.edges 1 1 left [] hleft).2 j hjmem
  have hjn : 2 ≤ tag j := by
    apply le_of_not_gt
    intro h
    exact Bool.false_ne_true (hjcol.symm.trans ((coloured_bit st.edges j).mpr h))
  have hlr := add_le_add (hcyc left hl) (hcyc right hr)
  have hc : (∑ i ∈ s.filter (fun i => tag i == 0), (edgeLen ρ i : Int)) = (L : Int) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast ρ.sum_C
  have hd : (∑ i ∈ s.filter (fun i => tag i == 1), (edgeLen ρ i : Int)) = (L : Int) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast ρ.sum_D
  rw [Finset.sum_filter] at hc hd
  rw [← Finset.sum_add_distrib, ← show _ + _ = (L : Int) + L from congrArg₂ (· + ·) hc hd,
    ← Finset.sum_add_distrib] at hlr
  apply (not_lt_of_ge hlr)
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, Finset.mem_range.mpr hj, ?_⟩
  · have hm : (2 ≤ tag i ∨ i ∈ left) ∨ i ∈ right := hcov i
    simp only [beq_iff_eq]
    rcases hm with (h|h)|h <;> split_ifs <;> first | contradiction | omega
  · have hp : 1 ≤ edgeLen ρ j := by
      simpa only [edgeLen, dif_pos hj] using ρ.epath_pos j hj
    change 2 ≤ tag j at hjn
    simp only [beq_iff_eq]
    split_ifs <;> first | contradiction | omega




/-- The low bit selects the first vertex, five bits record the weight,
and the remaining bits are an edge mask. -/
def weightedCycle (code : ℕ) : ℕ × ℕ × ℕ :=
  (Nat.land code 1, Nat.shiftRight code 6, Nat.land (Nat.shiftRight code 1) 31)

def natMaskCount (i : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | c :: cs =>
    let pick := Nat.land 1 (Nat.shiftRight c.2.1 i)
    Nat.add (Nat.mul pick c.2.2) (natMaskCount i cs)

def natPositive (cC cD tag : ℕ) : ℕ :=
  bif Nat.beq tag 0 then cC else bif Nat.beq tag 1 then cD else 0

def natWeights (act : List ℕ) (cC cD : ℕ) (cycs : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, x, y => Nat.blt x y
  | e :: es, i, x, y =>
    let pos := natPositive cC cD e.2.2
    let neg := natMaskCount i cycs
    (Nat.ble pos neg || i ∈ act) &&
      natWeights act cC cD cycs es (Nat.add i 1) (Nat.add x pos) (Nat.add y neg)

def checkWeighted (st : GState) (eqOnes : List Nat) (delta cD : Nat) (codes : List Nat) : Bool :=
  let cycs := codes.map weightedCycle
  let sumW := cycs.foldl (fun acc (_, _, w) => acc + w) 0
  let chk := fun s m => fastWalk s (packSum st.edges) (packedIncidence st.edges) 32 s m 0
  if st.nv ≤ 32 && st.edges.length ≤ 32 && cD ≤ sumW + delta &&
      cycs.all (fun (s, m, _) => s < st.nv && chk s m) then
    natWeights eqOnes (sumW + delta - cD) cD cycs st.edges 0 0 (11 * delta)
  else false

lemma natMaskCount_eq_sum (i : ℕ) (cycs : List (ℕ × ℕ × ℕ)) :
    (natMaskCount i cycs : Int) =
      ((cycs.map fun (_, m, w) => if m.testBit i then (w : Int) else 0).sum) := by
  induction cycs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨s,m,w⟩ := c
    have hw : ((1 &&& (m >>> i)) * w : ℕ) = if m.testBit i then w else 0 := by
      unfold Nat.testBit
      rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h|h <;> simp [h]
    rw [List.map_cons,List.sum_cons]
    change (((1 &&& (m >>> i)) * w + natMaskCount i cs : ℕ) : Int) = _
    rw [hw, Nat.cast_add, ih]
    cases h : m.testBit i <;> simp [h]

def natCost (cC cD : ℕ) (cycs : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ) (i : ℕ) : Int :=
  ((if e.2.2 == 0 then (cC : Int) else 0) + (if e.2.2 == 1 then (cD : Int) else 0)) -
    (natMaskCount i cycs : Int)

lemma natCost_eq (cC cD : ℕ) (cycs : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ) (i : ℕ) :
    natCost cC cD cycs e i =
      (natPositive cC cD e.2.2 : Int) - (natMaskCount i cycs : Int) := by
  have hb (b : Bool) (x y : ℕ) : (bif b then x else y) = (if b then x else y) := by
    cases b <;> rfl
  simp only [natCost, natPositive, hb, Nat.beq_eq, beq_iff_eq]
  split_ifs <;> omega

lemma natWeights_sound (act : List ℕ) (cC cD : ℕ) (cycs : List (ℕ × ℕ × ℕ))
    (es : List (ℕ × ℕ × ℕ)) (i x y : ℕ)
    (h : natWeights act cC cD cycs es i x y = true) :
    (∀ j < es.length, i+j ∈ act ∨ natCost cC cD cycs (es.getD j (0,0,2)) (i+j) ≤ 0) ∧
    (∑ j ∈ Finset.range es.length, natCost cC cD cycs (es.getD j (0,0,2)) (i+j)) +
      (x : Int) < (y : Int) := by
  induction es generalizing i x y with
  | nil =>
    simp only [natWeights, Nat.blt_eq] at h
    simp [h]
  | cons e es ih =>
    simp only [natWeights, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      decide_eq_true_eq] at h
    let p := natPositive cC cD e.2.2
    let q := natMaskCount i cycs
    obtain ⟨hp, hs⟩ := ih (i+1) (x+p) (y+q) h.2
    constructor
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero]
        change i ∈ act ∨ natCost cC cD cycs e i ≤ 0
        rw [natCost_eq]
        rcases h.1 with hle | hm
        · exact Or.inr (by omega)
        · exact Or.inl hm
      | succ j =>
        rw [show i+(j+1) = (i+1)+j by omega]
        exact hp j (by simpa using hj)
    · rw [List.length_cons, Finset.sum_range_succ']
      have heq :
          (∑ j ∈ Finset.range es.length,
            natCost cC cD cycs ((e::es).getD (j+1) (0,0,2)) (i+(j+1))) =
          ∑ j ∈ Finset.range es.length,
            natCost cC cD cycs (es.getD j (0,0,2)) (i+1+j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i+(j+1) = (i+1)+j by omega]
        rfl
      rw [heq, Nat.add_zero]
      change _ + natCost cC cD cycs e i + (x : Int) < (y : Int)
      rw [natCost_eq]
      dsimp only [p, q] at hs
      omega


lemma weighted_unsat {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (eqOnes : List ℕ) (heq1 : ∀ e ∈ eqOnes, edgeLen ρ e = 1)
    (hL : 11 ≤ L) (delta cD : ℕ) (codes : List ℕ) (hchk : checkWeighted st eqOnes delta cD codes = true) :
    False := by
  unfold checkWeighted at hchk
  dsimp only at hchk
  set cycs := codes.map weightedCycle
  set sumW := cycs.foldl (fun acc (_, _, w) => acc + w) 0
  split_ifs at hchk with hpre
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre hchk
    obtain ⟨⟨⟨hnv, he⟩, hcD_le⟩, hall_cyc⟩ := hpre
    set cC := sumW + delta - cD
    let coeffFn := fun e => natCost cC cD cycs (st.edges.getD e (0,0,2)) e
    obtain ⟨hnonpos, hsumneg⟩ :=
      natWeights_sound eqOnes cC cD cycs st.edges 0 0 (11 * delta) hchk
    -- 1. Show ∑_{c ∈ cycs} w * (L - sum_el) ≥ 0
    have hcyc_nonneg : ∀ c ∈ cycs,
        (0 : Int) ≤ (c.2.2 : Int) * ((L : Int) -
          ∑ e ∈ Finset.range st.edges.length, if c.2.1.testBit e then (edgeLen ρ e : Int) else 0) := by
      intro ⟨s, m, w⟩ hmem
      obtain ⟨hs, hwalk⟩ := hall_cyc (s, m, w) hmem
      have hempty : ∀ i, i ∈ ([] : List ℕ) ↔ (0 : ℕ).testBit i = true := by simp
      obtain ⟨el, hchk, hmask, hlen⟩ := fastWalk_ok hnv he ρ.edges_wf hempty hwalk
      have hvc : isValidCycle st.nv st.edges s el = true := by
        simp only [isValidCycle, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hs, by omega⟩, hchk⟩
      have hle := lift_cycle_le ρ hmax s el hvc
      obtain ⟨hnod, hlt⟩ := checkWalk_nodup_edges st.nv st.edges s s el [] hchk
      dsimp only
      simp only [← hmask]
      rw [← sum_edgeLen_eq_finset ρ el hnod hlt]
      have hdiff : (0 : Int) ≤ (L : Int) - ((el.map (edgeLen ρ)).sum : Int) := by omega
      exact mul_nonneg (Nat.cast_nonneg w) hdiff
    have hsum_cycs_nonneg :
        (0 : Int) ≤ (cycs.map fun c =>
          (c.2.2 : Int) * ((L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              if c.2.1.testBit e then (edgeLen ρ e : Int) else 0)).sum := by
      have haux : ∀ l : List (ℕ × ℕ × ℕ),
          (∀ c ∈ l, (0 : Int) ≤ (c.2.2 : Int) * ((L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              if c.2.1.testBit e then (edgeLen ρ e : Int) else 0)) →
          (0 : Int) ≤ (l.map fun c => (c.2.2 : Int) * ((L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              if c.2.1.testBit e then (edgeLen ρ e : Int) else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (hl a List.mem_cons_self)
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      exact haux cycs hcyc_nonneg
    -- 2. Rewrite that sum as ∑_{e < m} coeffFn e * edgeLen ρ e
    have hsumW_eq : (sumW : Int) = (cycs.map fun c => (c.2.2 : Int)).sum := by
      have h1 : sumW = (cycs.map fun c => c.2.2).sum := by
        simpa [sumW] using foldl_add_eq cycs (fun c => c.2.2) 0
      rw [h1]
      generalize cycs = l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    have hsplit_sum : ∀ l : List (ℕ × ℕ × ℕ),
        (l.map fun c => (c.2.2 : Int) * ((L : Int) -
          ∑ e ∈ Finset.range st.edges.length,
            if c.2.1.testBit e then (edgeLen ρ e : Int) else 0)).sum =
        (l.map fun c => (c.2.2 : Int)).sum * (L : Int) -
          ∑ e ∈ Finset.range st.edges.length,
            ((l.map fun c => if c.2.1.testBit e then (c.2.2 : Int) else 0).sum) * (edgeLen ρ e : Int) := by
      intro l
      induction l with
      | nil => simp
      | cons c t ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [add_mul, mul_sub, Finset.mul_sum]
        have h2 : ∑ e ∈ Finset.range st.edges.length,
            ((if c.2.1.testBit e then (c.2.2 : Int) else 0) +
              (t.map fun c' => if c'.2.1.testBit e then (c'.2.2 : Int) else 0).sum) * (edgeLen ρ e : Int) =
            (∑ e ∈ Finset.range st.edges.length,
              (c.2.2 : Int) * (if c.2.1.testBit e then (edgeLen ρ e : Int) else 0)) +
            ∑ e ∈ Finset.range st.edges.length,
              (t.map fun c' => if c'.2.1.testBit e then (c'.2.2 : Int) else 0).sum * (edgeLen ρ e : Int) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [add_mul]
          congr 1
          split_ifs <;> ring
        linarith
    rw [hsplit_sum cycs, ← hsumW_eq] at hsum_cycs_nonneg
    have hL_split : ((sumW : Int) + delta) * (L : Int) =
        ∑ e ∈ Finset.range st.edges.length,
          ((if (st.edges.getD e (0,0,2)).2.2 == 0 then (cC : Int) else 0) +
           (if (st.edges.getD e (0,0,2)).2.2 == 1 then (cD : Int) else 0)) * (edgeLen ρ e : Int) := by
      have hC_int : (cC : Int) * (L : Int) = ∑ e ∈ Finset.range st.edges.length,
          (if (st.edges.getD e (0,0,2)).2.2 == 0 then (cC : Int) else 0) * (edgeLen ρ e : Int) := by
        have hL_C : (L : Int) =
            ((∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 0),
              edgeLen ρ e : ℕ) : Int) := by
          exact_mod_cast ρ.sum_C.symm
        rw [hL_C, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      have hD_int : (cD : Int) * (L : Int) = ∑ e ∈ Finset.range st.edges.length,
          (if (st.edges.getD e (0,0,2)).2.2 == 1 then (cD : Int) else 0) * (edgeLen ρ e : Int) := by
        have hL_D : (L : Int) =
            ((∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 1),
              edgeLen ρ e : ℕ) : Int) := by
          exact_mod_cast ρ.sum_D.symm
        rw [hL_D, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      have hcd : (sumW : Int) + delta = (cC : Int) + (cD : Int) := by omega
      rw [hcd, add_mul, hC_int, hD_int, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hge0 : (delta : Int) * L ≤ ∑ e ∈ Finset.range st.edges.length, coeffFn e * (edgeLen ρ e : Int) := by
      have heq : ∑ e ∈ Finset.range st.edges.length, coeffFn e * (edgeLen ρ e : Int) =
          ((sumW : Int) + delta) * (L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              ((cycs.map fun c => if c.2.1.testBit e then (c.2.2 : Int) else 0).sum) * (edgeLen ρ e : Int) := by
        rw [hL_split, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [coeffFn, natCost, natMaskCount_eq_sum]
        ring
      linarith
    -- 3. Upper-bound each term `coeffFn e * edgeLen ρ e ≤ coeffFn e`
    have hle_sum : ∑ e ∈ Finset.range st.edges.length, coeffFn e * (edgeLen ρ e : Int) ≤
        ∑ e ∈ Finset.range st.edges.length, coeffFn e := by
      refine Finset.sum_le_sum fun e he => ?_
      have he' : e < st.edges.length := Finset.mem_range.mp he
      have hnp : e ∈ eqOnes ∨ coeffFn e ≤ 0 := by
        simpa only [Nat.zero_add] using hnonpos e he'
      rcases hnp with hmem1 | hle0
      · rw [heq1 e hmem1]; simp
      · have hpos : (1 : Int) ≤ (edgeLen ρ e : Int) := by
          simp only [edgeLen, dif_pos he']
          exact_mod_cast ρ.epath_pos e he'
        nlinarith
    -- 4. And `∑ e, coeffFn e < 11 * delta` from `hsumneg`
    have hlt0 : ∑ e ∈ Finset.range st.edges.length, coeffFn e < 11 * (delta : Int) := by
      simpa [coeffFn] using hsumneg
    have hd : 11 * (delta : Int) ≤ (delta : Int) * L := by
      rw [mul_comm 11]
      exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg delta)
    linarith

lemma expand_weighted {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (act : List ℕ) (hact_wf : ∀ e ∈ act, e < st.edges.length)
    (hL : 11 ≤ L) (delta cD : ℕ) (codes : List ℕ)
    (hchk : checkWeighted st act delta cD codes = true) :
    ∃ isE u a, (isE, u, a) ∈ activeExpansions st act ∧ Nonempty (Realization G' L X (expandState st isE u a)) := by
  classical
  have hex_u : ∃ u ∈ act, ∃ hu : u < st.edges.length, 2 ≤ (ρ.epath u hu).length := by
    by_contra hall
    push Not at hall
    apply weighted_unsat ρ hmax act _ hL delta cD codes hchk
    intro e he
    have hlt := hact_wf e he
    have hpos := ρ.epath_pos e hlt
    have hle := hall e he hlt
    simp only [edgeLen, dif_pos hlt]
    omega
  obtain ⟨u0, hu0_mem, hu0_lt, hu0_len⟩ := hex_u
  obtain ⟨z0, hz0_supp, hz0_ne1, hz0_ne2⟩ := exists_intVert_of_ge_two _ (ρ.epath_isPath u0 hu0_lt) hu0_len
  let U : Set V := {z | ∃ u ∈ act, ∃ hu : u < st.edges.length, isIntVert ρ u hu z}
  let A : Set V := {y | (∃ v ∈ st.rverts, y = ρ.phi v) ∨
    (∃ a, a ∉ act ∧ ∃ ha : a < st.edges.length, isIntVert ρ a ha y)}
  have hU_ne : ∃ z, z ∈ U := ⟨z0, u0, hu0_mem, hu0_lt, hz0_supp, hz0_ne1, hz0_ne2⟩
  have hA_ne : ∃ y, y ∈ A := by
    cases hrv : st.rverts with
    | nil => exact absurd hrv ρ.rverts_nonempty
    | cons v0 _ => exact ⟨ρ.phi v0, Or.inl ⟨v0, by simp [hrv], rfl⟩⟩
  have hU_notX : ∀ z ∈ U, z ∉ X := by
    rintro z ⟨u, _, hu, hz⟩
    exact (ρ.epath_int u hu z hz.1 hz.2.1 hz.2.2).2
  have hA_notX : ∀ y ∈ A, y ∉ X := by
    rintro y (⟨v, hv, rfl⟩ | ⟨a, _, ha, hy⟩)
    · exact (ρ.rverts_wf v hv).2
    · exact (ρ.epath_int a ha y hy.1 hy.2.1 hy.2.2).2
  have hUA_disj : ∀ z, z ∈ U → z ∉ A := by
    rintro z ⟨u, hu_mem, hu_lt, hz⟩ (⟨v, hv_mem, rfl⟩ | ⟨a, ha_not, ha_lt, hza⟩)
    · exact (ρ.epath_int u hu_lt (ρ.phi v) hz.1 hz.2.1 hz.2.2).1 v (ρ.rverts_wf v hv_mem).1 rfl
    · have hne : u ≠ a := fun h => ha_not (h ▸ hu_mem)
      exact ρ.epath_disj u hu_lt a ha_lt hne z hz.1 hz.2.1 hz.2.2 hza.1
  let HasBridge (len : ℕ) : Prop :=
    ∃ z ∈ U, ∃ y ∈ A, ∃ R : G'.Walk z y, R.IsPath ∧ R.length = len ∧ ∀ w ∈ R.support, w ∉ X
  have hBridge : ∃ len, HasBridge len := by
    obtain ⟨z, hz⟩ := hU_ne
    obtain ⟨y, hy⟩ := hA_ne
    obtain ⟨r, hr⟩ := hconn.exists_isPath ⟨z, hU_notX z hz⟩ ⟨y, hA_notX y hy⟩
    let R := r.map (Embedding.induce (X : Set V)ᶜ).toHom
    have hR_path : R.IsPath :=
      (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hr
    refine ⟨R.length, z, hz, y, hy, R, hR_path, rfl, fun w hw => ?_⟩
    have hw' : w ∈ (r.map (Embedding.induce (X : Set V)ᶜ).toHom).support := hw
    rw [Walk.support_map, List.mem_map] at hw'
    obtain ⟨⟨w', hw''⟩, _, rfl⟩ := hw'
    exact hw''
  obtain ⟨z, hzU, y, hyA, R, hR_path, hR_len, hR_notX⟩ := Nat.find_spec hBridge
  have hR_pos : 1 ≤ R.length := by
    have hne : z ≠ y := fun h => hUA_disj z hzU (h ▸ hyA)
    exact Walk.not_nil_iff_lt_length.mp (R.not_nil_of_ne hne)
  have hR_int_notU : ∀ w ∈ R.support, w ≠ z → w ∉ U := by
    intro w hw hwz hwU
    have hshort : HasBridge (R.dropUntil w hw).length :=
      ⟨w, hwU, y, hyA, R.dropUntil w hw, hR_path.dropUntil hw, rfl,
        fun t ht => hR_notX t (R.support_dropUntil_subset_support hw ht)⟩
    have hmin := Nat.find_min' hBridge hshort
    have hlt := Walk.length_dropUntil_lt_length hw hwz
    omega
  have hR_int_notA : ∀ w ∈ R.support, w ≠ y → w ∉ A := by
    intro w hw hwy hwA
    have hshort : HasBridge (R.takeUntil w hw).length :=
      ⟨z, hzU, w, hwA, R.takeUntil w hw, hR_path.takeUntil hw, rfl,
        fun t ht => hR_notX t (R.support_takeUntil_subset_support hw ht)⟩
    have hmin := Nat.find_min' hBridge hshort
    have hlt := Walk.length_takeUntil_lt_length hw hwy
    omega
  have hR_int_clean : ∀ w ∈ R.support, w ≠ z → w ≠ y →
      (∀ i < st.nv, w ≠ ρ.phi i) ∧ w ∉ X ∧
      (∀ e (he : e < st.edges.length), w ∉ (ρ.epath e he).support) := by
    intro w hw hwz hwy
    have hw_notX : w ∉ X := hR_notX w hw
    have hw_not_phi : ∀ i < st.nv, w ≠ ρ.phi i := by
      intro i hi hwi
      rcases ρ.phi_X_or_rv i hi with hX | hrv
      · exact hw_notX (hwi ▸ hX)
      · exact hR_int_notA w hw hwy (Or.inl ⟨i, hrv, hwi⟩)
    refine ⟨hw_not_phi, hw_notX, fun e he hwe => ?_⟩
    have hwf := ρ.edges_wf e he
    have hint : isIntVert ρ e he w :=
      ⟨hwe, hw_not_phi _ hwf.1, hw_not_phi _ hwf.2.1⟩
    by_cases hact : e ∈ act
    · exact hR_int_notU w hw hwz ⟨e, hact, he, hint⟩
    · exact hR_int_notA w hw hwy (Or.inr ⟨e, hact, he, hint⟩)
  obtain ⟨u, hu_mem, hu_lt, hz_int⟩ := hzU
  rcases hyA with ⟨v, hv_mem, rfl⟩ | ⟨a, ha_not, ha_lt, hy_int⟩
  · refine ⟨false, u, v, ?_, ⟨expandV_realization ρ u hu_lt z hz_int v hv_mem R hR_path hR_pos hR_int_clean⟩⟩
    unfold activeExpansions
    rw [List.mem_flatMap]
    exact ⟨u, hu_mem, List.mem_append_left _ (List.mem_map.mpr ⟨v, hv_mem, rfl⟩)⟩
  · have hua_ne : u ≠ a := fun h => ha_not (h ▸ hu_mem)
    refine ⟨true, u, a, ?_, ⟨expandE_realization ρ u hu_lt z hz_int a ha_lt hua_ne y hy_int R hR_path hR_pos hR_int_clean⟩⟩
    unfold activeExpansions
    rw [List.mem_flatMap]
    refine ⟨u, hu_mem, List.mem_append_right _ (List.mem_map.mpr ⟨a, ?_, rfl⟩)⟩
    rw [List.mem_filter, List.mem_range]
    exact ⟨ha_lt, by simp [ha_not]⟩

end EightCone

namespace EightCone
open SimpleGraph

abbrev CEdge := ℕ × ℕ × ℕ

def cPack (w : ℕ) (f : CEdge → ℕ) : List CEdge → ℕ
  | [] => 0
  | e :: es => Nat.add (Nat.shiftLeft (cPack w f es) w) (f e)

def cReplace (w : ℕ) (f : CEdge → ℕ) (value i : ℕ) (old new : CEdge) : ℕ :=
  Nat.sub (Nat.add value (Nat.shiftLeft (f new) (Nat.mul w i)))
    (Nat.shiftLeft (f old) (Nat.mul w i))

def cExpanded (st : GState) (isE : Bool) (u a w : ℕ) (f : CEdge → ℕ) : ℕ :=
  let es := st.edges
  let z := st.nv
  let v := es.getD u (0,0,2)
  let h := cReplace w f (cPack w f es) u v (v.1,z,v.2.2)
  let e := (z,v.2.1,v.2.2)
  let offset := Nat.mul w es.length
  bif isE then
    let y := Nat.add z 1
    let r := es.getD a (0,0,2)
    let q := cReplace w f h a r (r.1,y,r.2.2)
    Nat.add q (Nat.shiftLeft (cPack w f [e,(y,r.2.1,r.2.2),(z,y,2)]) offset)
  else Nat.add h (Nat.shiftLeft (cPack w f [e,(z,a,2)]) offset)

def cInc (e : CEdge) : ℕ :=
  Nat.lor (Nat.shiftLeft 1 (Nat.mul e.1 32)) (Nat.shiftLeft 1 (Nat.mul e.2.1 32))

def cSum (e : CEdge) : ℕ := Nat.add e.1 e.2.1
def cCol (e : CEdge) : ℕ := bif Nat.ble e.2.2 1 then 1 else 0

def childLen (st : GState) (isE : Bool) : ℕ :=
  Nat.add st.edges.length (bif isE then 3 else 2)

def childOK (st : GState) (isE : Bool) (u a mask : ℕ) : Bool :=
  let p := cExpanded st isE u a
  let c := p 1 cCol
  let nv := Nat.add st.nv (bif isE then 2 else 1)
  let k := fastWalk 1 (p 6 cSum) (p 1 cInc) 32 1
  Nat.blt u st.edges.length && (!isE || (Nat.blt a st.edges.length && !Nat.beq u a)) &&
    Nat.ble 2 nv && Nat.ble nv 32 && Nat.ble (childLen st isE) 32 &&
    !(Nat.beq (Nat.lor mask c) c) && k mask 0 && k (Nat.xor mask c) 0

lemma cPack_append (w : ℕ) (f : CEdge → ℕ) (es more : List CEdge) :
    cPack w f (es ++ more) = cPack w f es + (cPack w f more <<< (w * es.length)) := by
  induction es with
  | nil => simp [cPack]
  | cons e es ih =>
    change (cPack w f (es ++ more) <<< w) + f e =
      (cPack w f es <<< w) + f e + (cPack w f more <<< (w * (es.length+1)))
    rw [ih, Nat.mul_succ]
    simp only [Nat.shiftLeft_eq, pow_add]
    ring

lemma cReplace_ok (w : ℕ) (f : CEdge → ℕ) (es : List CEdge) (i : ℕ)
    (e : CEdge) (hi : i < es.length) :
    cReplace w f (cPack w f es) i (es.getD i (0,0,2)) e =
      cPack w f (es.set i e) := by
  have hp : cPack w f (es.set i e) + (f es[i] <<< (w*i)) =
      cPack w f es + (f e <<< (w*i)) := by
    induction es generalizing i with
    | nil => simp at hi
    | cons h es ih =>
      cases i with
      | zero =>
        change (cPack w f es <<< w) + f e + (f h <<< (w * 0)) =
          (cPack w f es <<< w) + f h + (f e <<< (w * 0))
        simp only [Nat.mul_zero, Nat.shiftLeft_zero]
        omega
      | succ i =>
        have hi' : i < es.length := by simpa using hi
        rw [List.getElem_cons_succ]
        change (cPack w f (es.set i e) <<< w) + f h + (f es[i] <<< (w*(i+1))) =
          (cPack w f es <<< w) + f h + (f e <<< (w*(i+1)))
        have hx := congrArg (fun n => n * 2^w) (ih i hi')
        rw [Nat.mul_succ]
        simp only [Nat.shiftLeft_eq, Nat.add_mul, pow_add, ← Nat.mul_assoc] at hx ⊢
        omega
  change cPack w f es + (f e <<< (w*i)) - (f (es.getD i (0,0,2)) <<< (w*i)) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  omega

lemma cExpanded_ok (st : GState) (isE : Bool) (u a w : ℕ) (f : CEdge → ℕ)
    (hu : u < st.edges.length)
    (ha : isE = true → a < st.edges.length ∧ u ≠ a) :
    cExpanded st isE u a w f = cPack w f (expandState st isE u a).edges := by
  unfold cExpanded expandState
  dsimp only
  cases isE with
  | false =>
    simp only [Bool.not_false, if_true, cond_false, cPack_append, List.length_set]
    rw [cReplace_ok _ _ _ _ _ hu]
    rfl
  | true =>
    obtain ⟨halt, hne⟩ := ha rfl
    let v := st.edges.getD u (0,0,2)
    let z := st.nv
    let e := (v.1,z,v.2.2)
    have hget : (st.edges.set u e).getD a (0,0,2) = st.edges.getD a (0,0,2) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, List.getD_eq_getElem?_getD]
    have hlen : a < (st.edges.set u e).length := by simpa using halt
    simp only [Bool.not_true, Bool.false_eq_true, if_false, cond_true, cPack_append, List.length_set]
    rw [cReplace_ok _ _ _ _ _ hu, ← hget, cReplace_ok _ _ _ _ _ hlen, hget]
    rfl

lemma disjoint_or_add (x y : ℕ)
    (h : ∀ i, x.testBit i = true → y.testBit i = true → False) :
    x ||| y = x + y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have htail : (x ||| y) / 2 = x / 2 + y / 2 := by
      rw [Nat.or_div_two]
      apply ih (x/2) (by omega)
      intro i
      simpa only [Nat.testBit_div_two] using h (i+1)
    have hzero : x % 2 = 1 → y % 2 = 1 → False := by
      simpa only [Nat.mod_two_eq_one_iff_testBit_zero] using h 0
    have hpart : (x ||| y) % 2 = 1 ↔ x % 2 = 1 ∨ y % 2 = 1 :=
      Nat.or_mod_two_eq_one
    have hx' := Nat.div_add_mod x 2
    have hy' := Nat.div_add_mod y 2
    have hxy := Nat.div_add_mod (x ||| y) 2
    rw [htail] at hxy
    have hrem : (x ||| y) % 2 = x % 2 + y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one y with h2 | h2
      · have h3 := (Nat.mod_two_eq_zero_or_one (x ||| y)).resolve_right (by simp [hpart,h1,h2])
        rw [h3,h1,h2]
      · rw [hpart.mpr (.inr h2),h1,h2]
      · rw [hpart.mpr (.inl h1),h1,h2]
      · exact (hzero h1 h2).elim
    rw [hrem] at hxy
    linarith only [hx',hy',hxy]

lemma cPack_inc {es : List CEdge} (he : es.length ≤ 32) :
    cPack 1 cInc es = packedIncidence es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he' : es.length < 32 := by simp only [List.length_cons] at he; omega
    change (cPack 1 cInc es <<< 1) + cInc e = (packedIncidence es <<< 1) ||| cInc e
    rw [ih he'.le]
    symm
    apply disjoint_or_add
    intro i hi hj
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨j, hj', hbit⟩ := incidence_bit hi.2
    change ((1 <<< (e.1*32)) ||| (1 <<< (e.2.1*32))).testBit i = true at hj
    simp only [Nat.testBit_or, test_single_bit, Bool.or_eq_true, decide_eq_true_eq] at hj
    omega

lemma cPack_sum (es : List CEdge) : cPack 6 cSum es = packSum es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [cPack, packSum, ih]; rfl

lemma cPack_col (es : List CEdge) : cPack 1 cCol es = coloured es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [cPack, coloured, ih]; rfl

lemma child_pair {st : GState} {isE : Bool} {u a m : ℕ}
    (h : childOK st isE u a m = true) : pairOK (expandState st isE u a) m = true := by
  have hlen : childLen st isE = (expandState st isE u a).edges.length := by
    cases isE <;> simp [childLen, expandState]
  have hnv : Nat.add st.nv (bif isE then 2 else 1) = (expandState st isE u a).nv := by
    cases isE <;> rfl
  unfold childOK at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hu, ha⟩, hn⟩, hv⟩, he⟩, hc⟩, h1⟩, h2⟩ := h
  rw [Nat.blt_eq] at hu
  have ha' : isE = true → a < st.edges.length ∧ u ≠ a := by
    intro hx
    rw [hx] at ha
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at ha
    exact ha
  have hp (w : ℕ) (f : CEdge → ℕ) := cExpanded_ok st isE u a w f hu ha'
  rw [hlen, Nat.ble_eq] at he
  rw [hnv] at hn hv
  simp only [hp, cPack_inc he, cPack_sum, cPack_col] at hc h1 h2
  simp only [pairOK, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hn,hv⟩, Nat.ble_eq_true_of_le he⟩,hc⟩,h1⟩,h2⟩

def childBatch {α : Type} (f : GState → α → Bool) (st : GState) :
    List (Bool × ℕ × ℕ) → ℕ → List α → Bool
  | [], _, _ => true
  | (x,u,a) :: rest, n, bs =>
    let k := Nat.sub (childLen st x) 2
    let m := Nat.land n (Nat.sub (Nat.shiftLeft 1 k) 1)
    let n' := Nat.shiftRight n k
    if m = 0 then
      match bs with
      | [] => false
      | b :: tail => f (expandState st x u a) b && childBatch f st rest n' tail
    else childOK st x u a (Nat.shiftLeft (Nat.add m (Nat.shiftLeft 1 k)) 1) &&
      childBatch f st rest n' bs

lemma childBatch_sound {V α : Type} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    {f : GState → α → Bool}
    (hf : ∀ st b, f st b = true → Realization G' L X st → False)
    (st : GState) (l : List (Bool × ℕ × ℕ)) (n : ℕ) (bs : List α)
    (h : childBatch f st l n bs = true) :
    ∀ x u a, (x,u,a) ∈ l → Realization G' L X (expandState st x u a) → False := by
  induction l generalizing n bs with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨x,u,a⟩ := first
    rw [childBatch.eq_def] at h
    dsimp only at h
    split at h
    · cases bs with
      | nil => contradiction
      | cons b t =>
        rw [Bool.and_eq_true] at h
        intro y v d hu ρ
        rcases List.mem_cons.mp hu with heq | hr
        · cases heq
          exact hf _ _ h.1 ρ
        · exact ih _ _ h.2 y v d hr ρ
    · rw [Bool.and_eq_true] at h
      intro y v d hu ρ
      rcases List.mem_cons.mp hu with heq | hr
      · cases heq
        exact pair_unsat ρ hmax _ (child_pair h.1)
      · exact ih _ _ h.2 y v d hr ρ

end EightCone

namespace EightCone

-- Compute the same two cycles at size eight using the positions of the entries.
def lightStep (p : List ℕ) : GState :=
  if p.length = 8 then
    let v := fun j => p.idxOf j + 1
    ⟨10, [(0,1,0),(1,2,0),(2,3,0),(3,4,0),(4,5,0),(5,6,0),(6,7,0),(7,8,0),(8,0,0),
       (9,v 1,1),(v 1,v 2,1),(v 2,v 3,1),(v 3,v 4,1),(v 4,v 5,1),
       (v 5,v 6,1),(v 6,v 7,1),(v 7,v 8,1),(v 8,9,1),(0,9,2)],
      [0,9], [0,8,9,17,18], [1,2,3,4,5,6,7,10,11,12,13,14,15,16]⟩
  else step1State 8 p

lemma lightStep_eq (p : List ℕ) : lightStep p = step1State 8 p := by
  by_cases hp : p.length = 8
  · have h0 : (List.range 8).map (fun i => p.getD i 0) = p := by
      apply List.ext_getElem (by simp [hp])
      intro i hi hj
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ 0 hj]
    have h (j : ℕ) : p.idxOf j =
        (List.range 8).findIdx (fun i => p.getD i 0 == j) := by
      simpa only [h0,List.idxOf,Function.comp_def] using List.findIdx_map (List.range 8) (fun i => p.getD i 0) (· == j)
    simp only [lightStep, hp, ↓reduceIte, h]
    rfl
  · exact if_neg hp

end EightCone

namespace EightCone
open SimpleGraph

/-- One branch certifies a family of heavy edges and all possible bridge attachments.
The low bits encode the first child. A zero mask denotes a recursive certificate. -/
inductive Branch where
  | done (i : ℕ)
  | br (act : List ℕ) (delta cD : ℕ) (codes : List ℕ) (masks : ℕ) (sub : List Branch)

/-- In the initial state the newest uncoloured edge is 18. We choose the
complementary pair in the order whose first member omits edge zero and includes
the newest edge. This leaves 17 bits here. Both cycles are checked in full. -/
def batch (f : GState → Branch → Bool) : List GState → ℕ → List Branch → Bool
  | [], _, _ => true
  | st :: rest, n, bs =>
    let m := Nat.land n 131071
    let n' := Nat.shiftRight n 17
    if m = 0 then
      match bs with
      | [] => false
      | b :: tail => f st b && batch f rest n' tail
    else pairOK st (Nat.shiftLeft (Nat.add m 131072) 1) && batch f rest n' bs

def traceOK (cache : List GState) : ℕ → GState → Branch → Bool
  | 0, _, _ => false
  | _ + 1, st, .done i => decide (cache[i]? = some st)
  | k + 1, st, .br a d c codes n bs =>
    a.all (fun i => decide (i < st.edges.length)) &&
      checkWeighted st a d c codes && childBatch (traceOK cache k) st (activeExpansions st a) n bs

section
variable {V : Type} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}

omit [DecidableEq V] in
lemma batch_sound (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    {f : GState → Branch → Bool}
    (hf : ∀ st b, f st b = true → Realization G' L X st → False)
    (l : List GState) (n : ℕ) (bs : List Branch)
    (h : batch f l n bs = true) :
    ∀ u ∈ l, Realization G' L X u → False := by
  induction l generalizing n bs with
  | nil => simp
  | cons st rest ih =>
    rw [batch.eq_def] at h
    dsimp only at h
    split at h
    · cases bs with
      | nil => contradiction
      | cons b t =>
        rw [Bool.and_eq_true] at h
        intro u hu ρ
        rcases List.mem_cons.mp hu with rfl | hr
        · exact hf _ _ h.1 ρ
        · exact ih _ _ h.2 u hr ρ
    · rw [Bool.and_eq_true] at h
      intro u hu ρ
      rcases List.mem_cons.mp hu with rfl | hr
      · exact pair_unsat ρ hmax _ h.1
      · exact ih _ _ h.2 u hr ρ

lemma trace_sound (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected) (hL : 11 ≤ L) {cache : List GState}
    (used : ∀ st ∈ cache, Realization G' L X st → False) (k : ℕ) :
    ∀ st b, traceOK cache k st b = true → Realization G' L X st → False := by
  induction k with
  | zero => simp [traceOK]
  | succ k ih =>
    intro st b h ρ
    rcases b with i | ⟨a,d,c,codes,n,bs⟩
    · rw [traceOK, decide_eq_true_eq] at h
      exact used _ (List.mem_of_getElem? h) ρ
    rw [traceOK, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    have hlt : ∀ i ∈ a, i < st.edges.length := fun i hi => of_decide_eq_true (h.1.1 i hi)
    obtain ⟨x,i,j,hmem,⟨ρ'⟩⟩ := expand_weighted ρ hmax hconn a hlt hL d c codes h.1.2
    exact childBatch_sound hmax ih st _ _ _ h.2 x i j hmem ρ'

end

def Excluded (st : GState) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V},
    (∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L) →
    (G'.induce (X : Set V)ᶜ).Connected → 11 ≤ L →
    Realization G' L X st → False

def Checked (l : List GState) : Prop := ∀ st ∈ l, Excluded st

lemma noneChecked : Checked [] := by simp [Checked]

lemma addChecked {st : GState} {l : List GState} (h : Excluded st)
    (h' : Checked l) : Checked (st :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hr
  · exact h
  · exact h' u hr

lemma verify {l : List GState} (used : Checked l) (st : GState) (b : Branch)
    (h : traceOK l 4 st b = true) : Excluded st := by
  intro V inst G' L X hmax hconn hL ρ
  exact trace_sound hmax hconn hL (cache := l)
    (fun s hs => used s hs hmax hconn hL) 4 st b h ρ

def Block (ps : List (List ℕ)) : Prop := ∀ p ∈ ps, Excluded (step1State 8 p)

def blockOK (l : List GState) (ps : List (List ℕ)) (n : ℕ) (sub : List Branch) : Bool :=
  batch (traceOK l 4) (ps.map lightStep) n sub

lemma block_sound {l : List GState} (used : Checked l) (ps : List (List ℕ)) (n : ℕ)
    (sub : List Branch) (h : blockOK l ps n sub = true) : Block ps := by
  have he : lightStep = step1State 8 := funext lightStep_eq
  unfold blockOK at h
  rw [he] at h
  intro p hp V inst G' L X hmax hconn hL ρ
  exact batch_sound hmax (trace_sound hmax hconn hL (cache := l)
    (fun s hs => used s hs hmax hconn hL) 4) _ _ _ h _
    (List.mem_map.mpr ⟨p,hp,rfl⟩) ρ

end EightCone

namespace EightCone

lemma forwardStep {es : List (ℕ × ℕ × ℕ)} {s u v e t : ℕ} {r z : List ℕ}
    (he : es[e]? = some (u,v,t)) (hv : v < 10)
    (hu : u ∉ z) (hr : e ∉ r)
    (hh : checkWalk 10 es s v r (u :: z) = true) :
    checkWalk 10 es s u (e :: r) z = true := by
  rw [checkWalk,he]
  simp [hv,hu,hr,hh]

-- When both first edges meet at vertex one, swap those edges and add
-- the bridge twice. The two new cycles cannot both have length at most L.
theorem leading_one {p : List ℕ} (hp : IsPerm 8 p) (hp1 : p.getD 0 0 = 1) :
    Excluded (step1State 8 p) := by
  intro V inst G L X hmax _hc _hL ρ
  let es := (step1State 8 p).edges
  let v := step1DVert 8 p
  obtain ⟨hpos,hinv,hlt,hinj⟩ := step1DVert_spec hp
  have v1 : v 1 = 1 := by
    have hx := hinv 0 (by decide)
    rw [hp1] at hx
    exact hx
  have eqv (i j : ℕ) (hi : i < 9) (hj : j < 9) : v i = v j ↔ i = j :=
    ⟨hinj i hi j hj,congrArg v⟩
  have red : isValidCycle 10 es 1 [1,2,3,4,5,6,7,8,18,9] = true := by
    have h9 : es[9]? = some (9,1,1) := by
      change some (9,v 1,1) = _
      rw [v1]
    change checkWalk 10 es 1 9 [9] [0,8,7,6,5,4,3,2,1] = true
    rw [checkWalk,h9]
    rfl
  have blue : isValidCycle 10 es (v 1) [10,11,12,13,14,15,16,17,18,0] = true := by
    rw [isValidCycle]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hlt 1 (by decide),by decide⟩,?_⟩
    refine forwardStep (t:=1) (v:=v 2) rfl (hlt 2 (by decide)) ?_ (by decide) ?_
    · simp
    refine forwardStep (t:=1) (v:=v 3) rfl (hlt 3 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    refine forwardStep (t:=1) (v:=v 4) rfl (hlt 4 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    refine forwardStep (t:=1) (v:=v 5) rfl (hlt 5 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    refine forwardStep (t:=1) (v:=v 6) rfl (hlt 6 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    refine forwardStep (t:=1) (v:=v 7) rfl (hlt 7 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    refine forwardStep (t:=1) (v:=v 8) rfl (hlt 8 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    refine forwardStep (t:=1) (v:=v 0) rfl (hlt 0 (by decide)) ?_ (by decide) ?_
    · simp (disch := decide) [eqv]
    have nv0 (k : ℕ) (ha : 1 ≤ k) (hb : k ≤ 8) : 0 ≠ v k :=
      (Nat.ne_of_lt (hpos k ha hb).1)
    have nv9 (k : ℕ) (ha : 1 ≤ k) (hb : k ≤ 8) : 9 ≠ v k :=
      (Nat.ne_of_gt (Nat.lt_succ_of_le (hpos k ha hb).2.1))
    have e18 : es[18]? = some (0,9,2) := rfl
    have e0 : es[0]? = some (0,1,0) := rfl
    change checkWalk 10 es (v 1) 9 [18,0] [v 8,v 7,v 6,v 5,v 4,v 3,v 2,v 1] = true
    simp (disch := decide) [checkWalk,e18,e0,nv0,nv9,v1]
  have r := lift_cycle_le ρ hmax _ _ red
  have b := lift_cycle_le ρ hmax _ _ blue
  have cr := ρ.sum_C
  have cb := ρ.sum_D
  rw [step1State_filter_C] at cr
  rw [step1State_filter_D, Finset.sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)] at cb
  change ∑ i ∈ Finset.range 9, edgeLen ρ i = L at cr
  change ∑ i ∈ Finset.range 9, edgeLen ρ (i+9) = L at cb
  have hend : 18 < (step1State 8 p).edges.length := by rw [step1State_edges_len]; decide
  have hbridge : 1 ≤ edgeLen ρ 18 := by
    rw [edgeLen,dif_pos hend]
    exact ρ.epath_pos _ _
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at r b
  norm_num [Finset.sum_range_succ] at cr cb
  omega

end EightCone

namespace EightCone

lemma leCons {a b : ℕ} {x y : List ℕ} :
    a :: x ≤ b :: y ↔ a < b ∨ a = b ∧ x ≤ y := by
  simp only [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq]
  tauto

lemma goodLex (x y : List ℕ) : lexLe x y = true ↔ x ≤ y := by
  induction x generalizing y with
  | nil => cases y <;> simp [lexLe, le_iff_lt_or_eq]
  | cons a x ih =>
    cases y with
    | nil => simp [lexLe]
    | cons b y =>
      refine Iff.trans ?_ leCons.symm
      by_cases h : a = b
      · simp [lexLe, h, ih]
      · simp [lexLe, h]

def InOrb (p q : List ℕ) : Prop := ∃ s c d, q = d4Image 8 p s c d

lemma leastImg (p q : List ℕ) (h : InOrb p q) : (canonD4 8 p).2.2.2 ≤ q := by
  let f := fun (best : Bool × Bool × Bool × List ℕ) (op : Bool × Bool × Bool) =>
    let img := d4Image 8 p op.1 op.2.1 op.2.2
    if lexLe img best.2.2.2 then (op.1, op.2.1, op.2.2, img) else best
  have aux (ops : List (Bool × Bool × Bool)) (b : Bool × Bool × Bool × List ℕ) :
      (ops.foldl f b).2.2.2 ≤ b.2.2.2 ∧
      ∀ a ∈ ops, (ops.foldl f b).2.2.2 ≤ d4Image 8 p a.1 a.2.1 a.2.2 := by
    induction ops generalizing b with
    | nil => simp
    | cons a l ih =>
      let x := d4Image 8 p a.1 a.2.1 a.2.2
      have hk : (f b a).2.2.2 ≤ b.2.2.2 ∧ (f b a).2.2.2 ≤ x := by
        by_cases ht : x ≤ b.2.2.2
        · unfold x at ht ⊢
          simp [f, goodLex, ht]
        · unfold x at ht ⊢
          have hh := le_of_not_ge ht
          simp [f, goodLex, ht, hh]
      obtain ⟨h1,h2⟩ := ih (f b a)
      refine ⟨h1.trans hk.1, ?_⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | hl
      · exact h1.trans hk.2
      · exact h2 o hl
  obtain ⟨s,c,d,rfl⟩ := h
  let ops : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  exact (aux ops (false,false,false,p)).2 (s,c,d) (by cases s <;> cases c <;> cases d <;> decide)

variable {p q : List ℕ}

lemma invGet (h : IsPerm 8 p) {i : ℕ} (hi : i < (invPerm 8 p).length) :
    (invPerm 8 p)[i] = step1DVert 8 p (i+1) := by
  rw [← List.getD_eq_getElem _ 0 hi]
  rw [(invPerm_spec h).1.1] at hi
  exact (invPerm_spec h).2.1 (i+1) (by omega) (by omega)

lemma invTwice (h : IsPerm 8 p) : invPerm 8 (invPerm 8 p) = p := by
  have hi := invPerm_spec h
  apply List.ext_getElem (((invPerm_spec hi.1).1.1).trans h.1.symm)
  intro j hj hk
  rw [invGet hi.1, hi.2.2 (j+1) (by omega) (by rw [h.1] at hk; omega)]
  exact List.getD_eq_getElem _ 0 hk

lemma invC (h : IsPerm 8 p) : invPerm 8 (revCPerm p) = revDPerm 8 (invPerm 8 p) := by
  have hc := revCPerm_spec h
  apply List.ext_getElem (((invPerm_spec hc.1).1.1).trans
    (revDPerm_spec (invPerm_spec h).1).1.1.symm)
  intro j hj hk
  have hj8 : j < 8 := by simpa only [(invPerm_spec hc.1).1.1] using hj
  simp only [revDPerm, List.getElem_map, invGet h, invGet hc.1,
    hc.2 (j+1) (by omega) (by omega)]

lemma invD (h : IsPerm 8 p) : invPerm 8 (revDPerm 8 p) = revCPerm (invPerm 8 p) := by
  have hd := revDPerm_spec h
  apply List.ext_getElem (((invPerm_spec hd.1).1.1).trans
    (revCPerm_spec (invPerm_spec h).1).1.1.symm)
  intro j hj hk
  have hj8 : j < 8 := by simpa only [(invPerm_spec hd.1).1.1] using hj
  simp only [revCPerm, List.getElem_reverse, invGet h, invGet hd.1,
    hd.2 (j+1) (by omega) (by omega), (invPerm_spec h).1.1]
  congr 1
  omega

lemma revDTwice (h : IsPerm 8 p) : revDPerm 8 (revDPerm 8 p) = p := by
  apply List.ext_getElem (by simp [revDPerm])
  intro i hi hj
  have b := (isPerm_props h).2.1 i (by rw [h.1] at hj; exact hj)
  rw [List.getD_eq_getElem _ _ hj] at b
  simp only [revDPerm,List.getElem_map]
  omega

lemma InOrb.perm (h : InOrb p q) (hp : IsPerm 8 p) : IsPerm 8 q := by
  obtain ⟨s,c,d,rfl⟩ := h
  have h1 : IsPerm 8 (if s then invPerm 8 p else p) := by
    split
    · exact (invPerm_spec hp).1
    · exact hp
  have h2 := (revCPerm_spec h1).1
  cases c <;> cases d
  · exact h1
  · exact (revDPerm_spec h1).1
  · exact h2
  · exact (revDPerm_spec h2).1

lemma InOrb.rc (h : InOrb p q) : InOrb p (revCPerm q) := by
  obtain ⟨s,c,d,rfl⟩ := h
  refine ⟨s,!c,d,?_⟩
  cases c <;> cases d <;> simp [d4Image,revDPerm,revCPerm,List.map_reverse]

lemma InOrb.rd (h : InOrb p q) (hp : IsPerm 8 p) : InOrb p (revDPerm 8 q) := by
  obtain ⟨s,c,d,rfl⟩ := h
  refine ⟨s,c,!d,?_⟩
  cases d
  · rfl
  · exact revDTwice (InOrb.perm ⟨s,c,false,rfl⟩ hp)

lemma InOrb.inv (h : InOrb p q) (hp : IsPerm 8 p) : InOrb p (invPerm 8 q) := by
  obtain ⟨s,c,d,rfl⟩ := h
  let x := if s then invPerm 8 p else p
  have hx : IsPerm 8 x := InOrb.perm ⟨s,false,false,rfl⟩ hp
  have hy : InOrb p (invPerm 8 x) := by
    cases s
    · exact ⟨true,false,false,rfl⟩
    · rw [show x = invPerm 8 p from rfl, invTwice hp]
      exact ⟨false,false,false,rfl⟩
  cases d <;> cases c
  · exact hy
  · change InOrb p (invPerm 8 (revCPerm x))
    rw [invC hx]
    exact hy.rd hp
  · change InOrb p (invPerm 8 (revDPerm 8 x))
    rw [invD hx]
    exact hy.rc
  · change InOrb p (invPerm 8 (revDPerm 8 (revCPerm x)))
    rw [invD (revCPerm_spec hx).1,invC hx]
    exact (hy.rd hp).rc


def quickInv (p : List ℕ) : List ℕ := (List.range 8).map (fun j => p.idxOf (j+1) + 1)

lemma quickEq (hp : IsPerm 8 p) : quickInv p = invPerm 8 p := by
  apply List.ext_getElem (by simp [quickInv, invPerm])
  intro j hj hk
  have j8 : j < 8 := by simpa only [quickInv,List.length_map,List.length_range] using hj
  have hx := (step1DVert_spec hp).1 (j+1) (by omega) (by omega)
  have hi : step1DVert 8 p (j+1)-1 < p.length := by rw [hp.1]; omega
  rw [List.getD_eq_getElem _ _ hi] at hx
  have hh := (isPerm_props hp).1.idxOf_getElem _ hi
  rw [hx.2.2] at hh
  rw [invGet hp]
  simp only [quickInv,List.getElem_map,List.getElem_range,hh]
  omega

def good (p : List ℕ) : Bool :=
  lexLe p (revDPerm 8 (revCPerm p)) &&
  (let z := quickInv p
   lexLe p z && lexLe p (revDPerm 8 z) && lexLe p (revCPerm z) && lexLe p (revDPerm 8 (revCPerm z)))

def endpoints : List (ℕ × ℕ) :=
  ((List.range 4).map (·+1)).flatMap fun a =>
    ((List.range 8).map (·+1)).filterMap fun b =>
      if a < b ∧ b ≤ 9 - a then some (a,b) else none

def pairHeads (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap fun x => (xs.filter (· != x)).map (x,·)

def fillPair (xs : List ℕ) (ab : ℕ × ℕ) : List (List ℕ) :=
  (listPermsAux 4 ((xs.filter (· != ab.1)).filter (· != ab.2))).map
    (fun r => ab.1 :: ab.2 :: r)

def repChunk (i : ℕ) : List (List ℕ) :=
  let (a, b) := endpoints.getD (i/8) (0,0)
  let xs := ((List.range 8).map (·+1)).filter (fun j => j != a && j != b)
  let ys := (((pairHeads xs).drop (i%8*4)).take 4).flatMap (fillPair xs)
  (ys.map (fun m => a :: (m ++ [b]))).filter good

lemma splitPairs {m xs : List ℕ} (h : m ∈ listPermsAux 6 xs) :
    ∃ ab ∈ pairHeads xs, m ∈ fillPair xs ab := by
  rw [listPermsAux] at h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
  rw [listPermsAux] at hn
  obtain ⟨y, hy, hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  exact ⟨(x,y),List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,
    List.mem_map.mpr ⟨r,hr,rfl⟩⟩

lemma inChunk {α : Type} {xs : List α} {x : α}
    (hx : x ∈ xs) (hl : xs.length = 30) :
    ∃ i < 8, x ∈ (xs.drop (i*4)).take 4 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨j / 4, by omega, List.mem_iff_getElem.mpr ⟨j % 4, ?_, ?_⟩⟩
  · rw [List.length_take,List.length_drop]
    omega
  · rw [List.getElem_take,List.getElem_drop]
    congr 1
    omega

lemma repMem {a b : ℕ} {m : List ℕ}
    (hp : IsPerm 8 (a :: (m ++ [b]))) (hab : a < b) (hb : b ≤ 9 - a)
    (hg : good (a :: (m ++ [b])) = true) :
    a ≠ 1 → ∃ i, 56 ≤ i ∧ i < 128 ∧ a :: (m ++ [b]) ∈ repChunk i := by
  intro ha1
  let xs := ((List.range 8).map (·+1)).filter (fun j => j != a && j != b)
  have ha := (isPerm_props hp).2.1 0 (by decide)
  change 1 ≤ a ∧ a ≤ 8 at ha
  have hab' : (a,b) ∈ endpoints := by
    refine List.mem_flatMap.mpr ⟨a, List.mem_map.mpr ⟨a-1,
      List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    exact List.mem_filterMap.mpr ⟨b, List.mem_map.mpr ⟨b-1, List.mem_range.mpr
      (by omega), by omega⟩, by simp [hab,hb]⟩
  have hc : xs.length = 6 ∧ xs.Nodup ∧ (pairHeads xs).length = 30 := by
    have e : endpoints.all (fun ab =>
        let ys := ((List.range 8).map (·+1)).filter (fun j => j != ab.1 && j != ab.2)
        decide (ys.length = 6 ∧ ys.Nodup ∧ (pairHeads ys).length = 30)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp e _ hab')
  have hm : m ∈ listPermsAux 6 xs := by
    apply mem_listPerms_aux 6 xs m hc.1 hc.2.1
    · have t := hp.1
      simp only [List.length_cons,List.length_append,List.length_nil] at t
      omega
    · intro j hj
      obtain ⟨hy,hj⟩ := List.mem_filter.mp hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      rw [List.mem_range] at hi
      simp only [Bool.and_eq_true,bne_iff_ne] at hj
      simpa only [List.mem_cons, List.mem_append, List.not_mem_nil,hj.1,hj.2,
        false_or, or_false] using hp.2 (i+1) (by omega) (by omega)
  obtain ⟨ab,habh,hmt⟩ := splitPairs hm
  obtain ⟨k,hk,hk'⟩ := inChunk habh hc.2.2
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hab'
  have hn : endpoints.length = 16 := by decide
  have lower : 7 ≤ i := by
    by_contra hl
    have hf : ∀ j : Fin 7, (endpoints.getD j.val (0,0)).1 = 1 := by decide +kernel
    have hyd := hf ⟨i,by omega⟩
    change (endpoints.getD i (0,0)).1 = 1 at hyd
    rw [List.getD_eq_getElem _ _ hi, hi'] at hyd
    exact ha1 hyd
  refine ⟨8*i+k, by omega, by omega, ?_⟩
  unfold repChunk
  rw [show (8*i+k)/8 = i by omega, show (8*i+k)%8 = k by omega, List.getD_eq_getElem _ _ hi, hi']
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m,List.mem_flatMap.mpr ⟨ab,hk',hmt⟩,rfl⟩, hg⟩

theorem cover {P : List ℕ → Prop}
    (h1 : ∀ p : List ℕ, IsPerm 8 p → p.getD 0 0 = 1 → P p)
    (h : ∀ i : ℕ, 56 ≤ i → i < 128 → ∀ p ∈ repChunk i, P p) :
    ∀ p, IsPerm 8 p → P (canonD4 8 p).2.2.2 := by
  intro p hp
  let y := (canonD4 8 p).2.2.2
  have hy : InOrb p y := ⟨_,_,_,canonD4_spec 8 p⟩
  have hy8 := hy.perm hp
  by_cases hh : y.getD 0 0 = 1
  · exact h1 y hy8 hh
  have cg : good y = true := by
    have hz := hy.inv hp
    simp only [good,quickEq hy8,Bool.and_eq_true,goodLex]
    exact ⟨leastImg _ _ (hy.rc.rd hp), ⟨⟨⟨leastImg _ _ hz,leastImg _ _ (hz.rd hp)⟩,
      leastImg _ _ hz.rc⟩,leastImg _ _ (hz.rc.rd hp)⟩⟩
  have c : y ≤ revCPerm y := leastImg _ _ hy.rc
  have cd : y ≤ revDPerm 8 (revCPerm y) := leastImg _ _ (hy.rc.rd hp)
  change P y
  have shape (l : List ℕ) (hylen : l.length = 8) : ∃ a b m, l = a :: (m ++ [b]) := by
    cases l with
    | nil => simp at hylen
    | cons a ys =>
      cases he : ys.reverse with
      | nil => simp [List.reverse_eq_nil_iff.mp he] at hylen
      | cons b ms =>
        refine ⟨a,b,ms.reverse,?_⟩
        simp [← List.reverse_cons,← he]
  obtain ⟨a,b,m,eq⟩ := shape y hy8.1
  rw [eq] at hy8 hh cg c cd ⊢
  have hne := (List.nodup_cons.mp (isPerm_props hy8).1).1
  have hn : a ≠ b := fun h => hne (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h)))
  simp only [revCPerm,revDPerm,List.reverse_cons,List.reverse_append,List.reverse_nil,
    List.cons_append,List.nil_append,List.map_cons] at c cd
  have h1 := leCons.mp c
  have h2 := leCons.mp cd
  have ha := (isPerm_props hy8).2.1 0 (by decide)
  change 1 ≤ a ∧ a ≤ 8 at ha
  obtain ⟨i,hl,hu,hp⟩ := repMem hy8 (by omega) (by omega) cg hh
  exact h i hl hu _ hp

end EightCone

namespace EightCone

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

-- The endpoint extension argument follows @TheBeems' reduction R1 (Apache-2.0).
-- Removing just the internal vertices isolates the two endpoints together.
theorem path_length_eleven {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKConnected G 8)
    {a b c d : Fin n} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath G p) (_hq : IsLongestPath G q) (hc : c ∉ p.support.toFinset) :
    11 ≤ p.length + 2 := by
  by_contra hsmall
  let S := (p.support.toFinset.erase a).erase b
  have ha := List.mem_toFinset.mpr p.start_mem_support
  have hb := List.mem_toFinset.mpr p.end_mem_support
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.1.support_nodup, Walk.length_support]
  have hS : S.card < 8 := by
    by_cases hba : b = a
    · have hz : 0 = p.length := hp.1.getVert_injOn
        (show 0 ∈ {i | i ≤ p.length} from Nat.zero_le _)
        (show p.length ∈ {i | i ≤ p.length} from Nat.le_refl p.length)
        (by rw [Walk.getVert_zero, Walk.getVert_length, hba])
      have hs : S.card ≤ (p.support.toFinset.erase a).card := Finset.card_erase_le
      rw [Finset.card_erase_of_mem ha] at hs
      exact lt_of_le_of_lt hs (by omega)
    · unfold S
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hb⟩), Finset.card_erase_of_mem ha]
      omega
  let T := (S : Set (Fin n))ᶜ
  let u : T := ⟨a, by simp [T, S]⟩
  let v : T := ⟨c, fun h => hc (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2⟩
  have keep {x y : T} (e : (G.induce T).Adj x y)
      (hx : x.val = a ∨ x.val = b) : y.val = a ∨ y.val = b := by
    have hy : y.val ∈ p.support := by
      by_contra hn
      change G.Adj x.val y.val at e
      rcases hx with hx | hx <;> rw [hx] at e
      · have hl := hp.2 _ _ (p.cons e.symm) (hp.1.cons hn)
        simp only [Walk.length_cons] at hl
        omega
      · have hl := hp.2 _ _ (p.concat e) (hp.1.concat hn e)
        rw [Walk.length_concat] at hl
        omega
    by_contra! hn
    exact y.property (show y.val ∈ S from
      Finset.mem_erase.mpr ⟨hn.2, Finset.mem_erase.mpr ⟨hn.1, List.mem_toFinset.mpr hy⟩⟩)
  have along {x y : T} (w : (G.induce T).Walk x y) :
      (x.val = a ∨ x.val = b) → (y.val = a ∨ y.val = b) := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (keep e hx)
  obtain ⟨w⟩ := (hG.2 S hS).preconnected u v
  have hcv : c = a ∨ c = b := along w (Or.inl rfl)
  exact hc (hcv.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))

def Impossible : Prop :=
  ∀ {V : Type} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V},
    (∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L) →
    (G'.induce (X : Set V)ᶜ).Connected → 11 ≤ L →
    ∀ p, IsPerm 8 p →
      Realization G' L X (step1State 8 (canonD4 8 p).2.2.2) → False

-- The cone and permutation reduction adapts @LocalSymmetry's R1.H1 (Apache-2.0).
theorem finish (himpossible : Impossible) : OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2.H2 := by
  classical
  intro n G hG a b c d p q hp hq _ha _hb hc _hd count
  have eleven := path_length_eleven hG hp hq hc
  have hpq : p.length = q.length := le_antisymm (hq.2 _ _ _ hp.1) (hp.2 _ _ _ hq.1)
  obtain ⟨C, hC_cyc, hC_len, hC_supp⟩ := liftPath_toCycle p hp.1 (by omega)
  obtain ⟨D, hD_cyc, hD_len, hD_supp⟩ := liftPath_toCycle q hq.1 (by omega)
  set L := p.length + 2
  have hDL : D.length = L := by omega
  have hmax : ∀ (v : Option (Fin n)) (E : (liftGraph G).Walk v v), E.IsCycle → E.length ≤ L :=
    fun v E hE => liftGraph_cycle_le hp v E hE
  set X : Finset (Option (Fin n)) := C.support.toFinset ∩ D.support.toFinset
  have hX_eq : X = insert none ((p.support.toFinset ∩ q.support.toFinset).image some) := by
    rw [show X = C.support.toFinset ∩ D.support.toFinset from rfl, hC_supp, hD_supp]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨h1 | ⟨u, hu, rfl⟩, h2 | ⟨v, hv, hv'⟩⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · cases h2
      · cases hv'; exact Or.inr ⟨u, ⟨hu, hv⟩, rfl⟩
    · rintro (rfl | ⟨u, ⟨hu, hv⟩, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨u, hu, rfl⟩, Or.inr ⟨u, hv, rfl⟩⟩
  have hX_card : X.card = (p.support.toFinset ∩ q.support.toFinset).card + 1 := by
    rw [hX_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
    simp
  have h8 : X.card = 8 := by omega
  have hX2 : 2 ≤ X.card := by omega
  have hXL : X.card < L := by omega
  have hconn : ((liftGraph G).induce (X : Set (Option (Fin n)))ᶜ).Connected :=
    liftGraph_connected_compl hG X h8.le
  obtain ⟨perm, hplen, hpcov, ⟨ρ0⟩⟩ :=
    build_raw_step1 C D hC_cyc hD_cyc hC_len hDL X rfl hX2 hXL hconn
  obtain ⟨ρc⟩ := d4_pullback X.card hX2 h8.le perm hplen hpcov ρ0
  have hpmem : IsPerm X.card perm := ⟨hplen, hpcov⟩
  rw [h8] at hpmem ρc
  exact himpossible hmax hconn eleven perm hpmem ρc

end EightCone

-- Packaging each reflected judgement as data keeps the kernel checks in
-- declaration order and bounds peak memory. Each projection below recovers
-- exactly the verified proposition.
namespace EightCone

set_option maxHeartbeats 60000000 in
def e1 : PLift (Excluded (lightStep [2,1,4,5,6,7,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24813891,8773187] 0x80bfcc2ef71f880000000000084ff7fda027ec077f4023d10c00bfc817ff3f800000000000084ff73d9037f402ff00002ff [.br [10] 0 1 [116180163,18004803] 0x3ddd08ebba11a774217ecc4eed0cbd4ab55f6f403968e5efc88bdda393b7642746a256ad54adfa117ab562bede8074f442df91173359276ee8449df08000002ddd08a3552add989 [.br [] 0 6 [989119045,683119235,976777539,351241221,344955907,677063045] 0x0 []],.br [6] 0 4 [262481477,131746179,131222403,110942403,212395459,212182659,88780099,97733379] 0x3cbe10cafa03a2f84175a49ecbd119a7a63b4f447e4f041293fdf8ec80053db355ac96cbc11dd7a23b2d04f6be80fcbe002527fbfdda0365f086eb991b5f406cbe10b2f446cb493 [],.br [10] 0 1 [117227715,16957251] 0x3dfd00ebfa01a7f4017fcc0eef0c3d4eb45f67423a6a256fe883dde383b7e40747a216af542dfe107abd60bece8472f1c3dfd10733d9076fe8049ff00000002dfd00a3d50adf981 [.br [] 0 6 [686671043,671186891,110418629,979396419,973634885,112628359,977939719,108028867] 0x0 []],.br [6] 0 1 [260386371,133317507,210300355] 0x3cfe00ca7a23a3f80177a41ecfd019afa43b4f447e4f0412d3edf86ca0043df357ac16cfc01ddfa03b3d00f6be80fcbe0025a7dbfcda4367f006ef981b4f446cfe00b3f406cf483 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e2 : PLift (Excluded (lightStep [2,1,7,8,6,5,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22971715,10615363] 0x80bfcd0fd71f810d0bdc0000000003fda027ec077f4022f02c00bfc817fc000000000090ff73f8032f8237f402ff00002ff [.br [4] 0 8 [194906953,161303427,164723079,116041861,111327877,82171975,78244419] 0x1263edcbba02198fb49117fccdd19d8382fb6744664e0d9a73cdffad004897ff7cc499223ff2045fe4897fc929feeddd01d93827b67444131f6ef9893b77404263edb6704d022ff [],.br [7] 0 2 [268124163,218812291,101996483,82171971] 0x1215dfcbea0218577c10b6f78b50bf8ec084d2bdcd12efc5ed41dbca428078783ab6a8217de002dbdb7d40490aff924bfdf9ec01f2d82010aefede921b7d404215dff7d800016de [],.br [7] 0 2 [113033923,195779075,155901315,73221443] 0x1205ff340bfe1817fc1037f70b52be8ec486d2b5c91aefcded41dbea028038f83a37a8207fe000dfdb7d404d02ff9a4bdde9ec41d2d8a0102ffedf90197d484205ffd7d880006fe [],.br [4] 0 2 [260967235,264386883,231557507,112259781,226589571] 0x1243fd893836190ff4d017fccfd09d8780fb6f404d31f69273ddefed006817ff7dc419a03ff3005fe6817fcd29f6e5dd01d97807b6f404121feefb88397f404243fdb6f00d802ff []]) (by decide +kernel)⟩
def e3 : PLift (Excluded (lightStep [2,1,6,5,8,7,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22451523,11135555] 0x80bfcd4f571b8a090ff73782000003fda027ec077f4022b0ac00bfc817fc0000090ff73f80088ff72b8a37f402ff00002ff [.br [5] 0 2 [199102787,164197251,112628867,77723203] 0x12d3d5c958161b4f549497bc4fd11d8585730b0ef686969253fdcaca92291ff3794559293f72125ee4a57df65605e57d0124a7fbb4b4a4169eaef28abb2b02c2d3d5b4b0ad092f7 [],.br [5,7] 0 1 [131748227,10868291] 0x240bfe6817fc302ff8206fee16a57b0d0ccfa37a6d95259bda83b7d4050071f0f56d5040ffc001bfb6fa80ecb423340bffd2d8a0102ffedf90192d0ac205ffc2d4ac006fe2487fa690ff4321fe9b43f599fa23b5f4062161dec9c0b35a7ab959524123fe6fb88399f822650fd725605ed7d013487fbb6f404121feefb88395f424243fd94b0ad943f5 []]) (by decide +kernel)⟩
def e4 : PLift (Excluded (lightStep [2,1,7,8,5,6,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcd4f571f810d4b5c98fb400003fda027ec077f4022b0ac00bfc817fc0000090ff494f773f8032b8a37f402ff00002ff [.br [3,5] 0 1 [263587139,157938819] 0x3487fb92b02c721fe9b63d5c9ba1391702f2de80cc8c3bd9185792912cbab7a67b883c9b812658f5764a15ecac0bcbba0396f404521fee7b883b2b02ca43fd96f00d963d569fc0191b02f07f001393f5c9fa0330b0bf61615e49c13d95847e9962c543fe677883c9f8039bf407e7b006c6c0bd9584795f40727f00677883b1b02e4fe0093f405193f5 [],.br [4] 0 1 [265433411,111987395,226589571] 0x1a53dd895856394f74d017fccfd09c8584f96b4876ee809a53ddefed006817ff3d4519a03ff3005fe6817ff2f680eddd01c9584796b484529eee7a8a397f404a53dd96b08d802ff []]) (by decide +kernel)⟩
def e5 : PLift (Excluded (lightStep [2,1,5,6,7,8,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24547651,9039427] 0x80bfcc4f771f8400000088ff4c4b7ffda027ec077f4023b08c00bfc817fc84ff73f8000000088ff73b8837f402ff00002ff [.br [10] 0 1 [115131587,19053379] 0x3dbd08eb7a11a6f4217dcc4eea8abfafa01caa6af7cc45eea9a9d54b55b6e427456156aad2a0eadabbea22febe8074ec22df311732b8a76de8449bf08000002dbd08a2b4aadb989 [.br [] 0 14 [985450565,687833231,988709381,980701509,348776007,975321859,336011011,336805127] 0x0 []],.br [10] 0 1 [117227715,16957251] 0x3dfd00ebfa01a7f4017fcc0eee8a3fa7a11d2b0ab7ec41eee9a1d5cb45b7e407476116aed220e2dbbbfa20fe9e8472e9a3dfb10733b8876fe8049ff00000002dfd00a3b48adf981 [.br [] 0 9 [684574407,982052421,671186893,987407369,974413123,977303365,103840201,103160715] 0x0 []]]) (by decide +kernel)⟩
def e6 : PLift (Excluded (lightStep [2,1,4,5,7,6,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24813891,8773187] 0x80bfcc2ef7178a32f8800000084ff7fda027ec077f4023d10c00bfc817ff3f803278a00000084ff73d9037f402ff00002ff [.br [16] 0 4 [263529029,128603523,109894851,126508419,210824131,213753987,84066115,92495619] 0x3c5e28cafa03a178a172a55ec5d29ca7a23b57427e27127c7640035ea9a956ab62e14ee5d29d8a85717f4066ce94ed7d01f8bc41fdda0362f146e59a9b5f406c5e28b174a6c54ab [],.br [6] 0 2 [262481475,260910147,133841283,131222403,209776581] 0x3cfe00caba13a3f80177a41ecfd018aba5336f4876ae84fcce04f8ac90043df357ac16cfc01ddfa03b3d00f2ae84ed7d01f9bc01fd5a2367f006ef981b57426cfe00b3f406cf483 []]) (by decide +kernel)⟩
def e7 : PLift (Excluded (lightStep [2,1,4,5,6,8,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22718787,10868291] 0x80bfcd2eb4a2ef72f8400000084ff7fda027ec077f4022d14c00bfc817ff2f8433f8000000084ff72d9437f402ff00002ff [.br [5] 0 4 [265626179,261959747,111989955,128079749,215540163,88256323,211660931,98780931] 0x3cde08c96887a3782176a45ecdd099828f736746764a25fcce04f96c8004bdd356ac56cdc09ddba13b3502f6ae84ecb443f9bc004d2aff66f046ed989b2d10ecde08b37426cd48b [],.br [5] 0 1 [260912195,133317507,209778627] 0x3cfe00c92897a3f80177a41ecfd019868e736f44764a25fcce04f92c90043df357ac16cfc01ddfa03b3d00f6be80ecb443f9bc004daadf67f006ef981b2512ecfe00b3f406cf483 []]) (by decide +kernel)⟩
def e8 : PLift (Excluded (lightStep [2,1,4,6,5,7,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24813891,8773187] 0x80bfcc2ef71f880000032595084ff7fda027ec077f4023d10c00bfc817ff3f800000033591094fb73d9037f402ff00002ff [.br [6] 0 8 [264052809,130174859,127032195,213443013,212706437,89303875,84066115,80072261] 0x3cae14cafa03a2b8517524becad159a5a6bb4b4576ae88fcae04f8ec80057da3552cb6cac15dd5a2bb2905f6be80ed4d15f97c01fdda036570a6ea995b5f406cae14b2b456ca497 [],.br [6] 0 1 [260386371,133841283,209776579] 0x3cfe00ca5a2ba3f80177a41ecfd019afa43b4b4576ae88fcae04f84ca8043df357ac16cfc01ddfa03b3d00f6be80ed4d15f97c01fc9a5367f006ef981b4b456cfe00b3f406cf483 []]) (by decide +kernel)⟩
def e9 : PLift (Excluded (lightStep [2,1,7,6,5,4,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [20623683,12963395] 0x80bfce2e74a0ff4b16ec000033b883fda027ec077f4021d18c00bfc817ff3f8033d9000000090ff71d9837f402ff00002ff [.br [3] 0 4 [198577475,128722371,115657923,156947843,152173699,69825859,82283523,169554947] 0x1263f5cbba02198fd41b3da1325bf9aba1bb674266ce86fcce20f9ac8005bd537cc459223ff02cf69b250ac951fefcd640dbba03b67424131faec984bb77404263f5b6702c167b4 [],.br [3] 0 1 [264637763,104362435,218233987] 0x1243fd8b3a1a190ff41a3de1b05bf9afa0bb6f404d31fa9273ede9ec80053d737dc419a03ff028f79b2d08cd41fef4f640cbba03b6f404121feecb84397f404243fdb6f00c147bc []]) (by decide +kernel)⟩
def e10 : PLift (Excluded (lightStep [2,1,5,4,6,7,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [23766339,9820739] 0x80bfccaed71f8800000088ff7f1a33fda027ec077f4023512c00bfc817ff3f8000000088ff73d903359237f402ff00002ff [.br [6] 0 4 [264052805,115132611,130174853,211871683,213753987,84066115,96685827] 0x3cbe10cafa03a2f84174a4decbd119a7a63b4f444951fefcae08f8ec8005bd9354acd6cbc11dd7a23b2506f6be80fcbe00feed01fd5a2365f086eb991b5f406cbe10b2f446c949b [],.br [6] 0 1 [261433923,132793731,209776579] 0x3cfe00ca7a23a3f80176a45ecfd019afa43b4f444971f6fcae08f86ca004bdd356ac56cfc01ddfa03b3502f6be80fcbe00fe6d21fc5a6367f006ef981b4f446cfe00b3f406cd48b []]) (by decide +kernel)⟩
def e11 : PLift (Excluded (lightStep [2,1,6,7,8,5,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24021315,9565763] 0x80bfcc8fb71f82090ff4c8bbc00003fda027ec077f4023704c00bfc817fc0000088ff73f80090ff7378437f402ff00002ff [.br [7] 0 4 [268124165,218812293,116707523,81121859,100949955,69557571] 0x1215dfcbea0218577c10b6f78d513f8ec11e6d40c99577c5ed41dbca4280787839b668217de002dbdb7d40490afffcf600f36a07f3584010aefede921b7d404215dff7d800016de [],.br [7] 0 2 [117227715,196826115,155900803,67981123] 0x1205ff340bfe1817fc1037f70d5332f6da9c6d48c91aefcded41dbea028038f8393768207fe000dfdb7d404d02ff9736dce36a47d358c0102ffedf90197d484205ffd7d880006fe []]) (by decide +kernel)⟩
def e12 : PLift (Excluded (lightStep [2,1,4,8,7,6,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24290115,9296963] 0x80bfcc6ee4e0bdc00003359133b813fda027ec077f4023911c00bfc817ff3b81000003dda133f803399137f402ff00002ff [.br [4] 0 2 [195377731,115132611,130701699,162622339,84066115] 0x3f3694cb7a03acda5179acaccbd19da7a2334f467e4b221352fbda4aaa0339ab7906bef349501ad55f2d813e57026dbd01da7a23b4955779b4a6d2955b6f406f3694b4915ed3595 [],.br [4] 0 1 [260193091,117227715,226589571] 0x3f76848a7a33adda117bac2ccfd09dafa03dcda53f8b521b12fbdaca8a0239eb7b063ef7485012d75d3d813a770265bd01dafa03b595177bb426d694597f406f7684b5911ed7585 []]) (by decide +kernel)⟩
def e13 : PLift (Excluded (lightStep [2,1,6,8,7,5,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [21924675,11662403] 0x80bfcd8fa7178532f810d8bac00003fda027ec077f4022705c00bfc817fc0000088ff72f8133f803278537f402ff00002ff [.br [7] 0 2 [263930883,223005571,116707523,67460931] 0x1215dfcbea0218577c10b6f789517f8ac29f2d8109b575c5ed41dbca428078783bb648217de002dbdb7d40490afffcb604f9ec01f2585010aefede921b7d404215dff7d800016de [],.br [7] 0 2 [113034435,196826115,155900803,72174403] 0x1205ff340bfe1817fc1037f7095372f6da85ddb6091aefcded41dbea028038f83b3748207fe000dfdb7d404d02ff92b5db2e6db9d258d0102ffedf90197d484205ffd7d880006fe []]) (by decide +kernel)⟩
def e14 : PLift (Excluded (lightStep [2,1,7,6,8,5,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [19828035,13759043] 0x80bfce8f94a0ff72f820c8bbc00003fda027ec077f4021706c00bfc817fc00000a8fd73f80337843178637f402ff00002ff [.br [7] 0 2 [268124163,220908931,114610883,67460931] 0x1215dfcbea0218577c10b6f78551bf2ea07f2d82099577c5ed41dbca428078783db628217de002dbdb7d40490afffcf600f9ac21f1586010aefede921b7d404215dff7d800016de [],.br [7] 0 2 [201019395,153804163,81642051,101470147] 0x1205ff340bfe1817fc1037f70553b2f6da84bd74c91aefcded41dbea028038f83d3728207fe000dfdb7d404d02fff4f6202eeda9d158e0102ffedf90197d484205ffd7d880006fe []]) (by decide +kernel)⟩
def e15 : PLift (Excluded (lightStep [2,1,7,8,6,4,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd0fd71f810d0bdc000008d6bffda027ec077f4022f02c00bfc817fff5a400000090ff73f8032f8237f402ff00002ff [.br [4] 0 2 [194386755,165497219,116041859,77724227] 0x126badcbaa8219aeb49155fccd559d828afb6554664a2de5cd2134d75a48b6ff7c869922bbf20557e492ff72ee80edd541d928a7b65544135d6ef90d3b7550426badb6514d02abf [],.br [4] 0 1 [260713283,116707523,226589571] 0x1243fd8928b6190ff4d017fccfd09d8780fb6f404d35d6e5cd2124d77a6817ff7dc419a03ff3005fe6817ff2ee80e5d541d97807b6f404121feefb88397f404243fdb6f00d802ff []]) (by decide +kernel)⟩
def e16 : PLift (Excluded (lightStep [2,1,4,5,7,8,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcdae571f84092ef7278a084ff7fda027ec077f402251ac00bfc817fc996df3f8032f88084ff7259a37f402ff00002ff []) (by decide +kernel)⟩
def e17 : PLift (Excluded (lightStep [2,1,4,5,8,6,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceae94a2ef7078e33782084ff7fda027ec077f4021516c00bfc817ff17863378233f80084ff7159637f402ff00002ff []) (by decide +kernel)⟩
def e18 : PLift (Excluded (lightStep [2,1,4,5,8,7,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [23766339,9820739] 0x80bfccaed4e0bbc92ef73782084ff7fda027ec077f4023512c00bfc817ff37820a96df3f80084ff7359237f402ff00002ff []) (by decide +kernel)⟩
def e19 : PLift (Excluded (lightStep [2,1,4,6,5,8,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd6ea4a2ef72b8533784084ff7fda027ec077f4022915c00bfc817ff2b8533f80333851d5ab3299537f402ff00002ff []) (by decide +kernel)⟩
def e20 : PLift (Excluded (lightStep [2,1,4,6,7,5,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc2ef7138d32b8933788084ff7fda027ec077f4023d10c00bfc817ff3f803359132b890acf373d9037f402ff00002ff []) (by decide +kernel)⟩
def e21 : PLift (Excluded (lightStep [2,1,4,6,7,8,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfccee671f8432b8908aef733893fda027ec077f4023119c00bfc817fc84ff73f8032b89337883319937f402ff00002ff []) (by decide +kernel)⟩
def e22 : PLift (Excluded (lightStep [2,1,4,6,8,5,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd2ed7159532f823278a333853fda027ec077f4022d12c00bfc817ff2f823238b33f803378432d9237f402ff00002ff []) (by decide +kernel)⟩
def e23 : PLift (Excluded (lightStep [2,1,4,6,8,7,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcdee47178a32f8208aef7238b3fda027ec077f402211bc00bfc817fc84ff72f8233f803278a3219b37f402ff00002ff []) (by decide +kernel)⟩
def e24 : PLift (Excluded (lightStep [2,1,4,7,5,6,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc2ef70b8b32f883278a084ff7fda027ec077f4023d10c00bfc817ff3f8032d9132b890b4f573d9037f402ff00002ff []) (by decide +kernel)⟩
def e25 : PLift (Excluded (lightStep [2,1,4,7,5,8,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfccaeb71b853059d3378432b893fda027ec077f4023514c00bfc817ff378433f803259932f883359437f402ff00002ff []) (by decide +kernel)⟩
def e26 : PLift (Excluded (lightStep [2,1,4,7,6,5,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [24813891,8773187] 0x80bfcc2ef71b890b16df3788084ff7fda027ec077f4023d10c00bfc817ff3f80084ff72d910a4f773d9037f402ff00002ff []) (by decide +kernel)⟩
def e27 : PLift (Excluded (lightStep [2,1,4,7,6,8,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceee271b8932f8408aef7138d3fda027ec077f402111dc00bfc817fc84ff73f80337883178c3119d37f402ff00002ff []) (by decide +kernel)⟩
def e28 : PLift (Excluded (lightStep [2,1,4,7,8,5,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22195011,11392067] 0x80bfcd6ea71f82092ef7238d084ff7fda027ec077f4022915c00bfc817ff2b85084ff73f801d5ab3299537f402ff00002ff []) (by decide +kernel)⟩
def e29 : PLift (Excluded (lightStep [2,1,4,7,8,6,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd6ea71f820d0bbf259532b853fda027ec077f4022915c00bfc817ff2b853eda133f8032f843299537f402ff00002ff []) (by decide +kernel)⟩
def e30 : PLift (Excluded (lightStep [2,1,4,8,5,6,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfce6ec71d9130b8b0a96df3b813fda027ec077f4021913c00bfc817ff1b830a96df3b8133f803199337f402ff00002ff []) (by decide +kernel)⟩
def e31 : PLift (Excluded (lightStep [2,1,4,8,5,7,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceee87159532d913138733b813fda027ec077f4021117c00bfc817ff138731b8333b8133f803119737f402ff00002ff []) (by decide +kernel)⟩
def e32 : PLift (Excluded (lightStep [2,1,4,8,6,5,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcf6e471d9130b8b3259533b813fda027ec077f402091bc00bfc817ffdda133b8132b8933f803099b37f402ff00002ff []) (by decide +kernel)⟩
def e33 : PLift (Excluded (lightStep [2,1,4,8,6,7,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc6ee4e8b5f0b8b3359133b813fda027ec077f4023911c00bfc817ff3b81315933d5a933f803399137f402ff00002ff []) (by decide +kernel)⟩
def e34 : PLift (Excluded (lightStep [2,1,4,8,7,5,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd6ea4e0bdf2d913238d33b813fda027ec077f4022915c00bfc817ff2b8533b813dda133f803299537f402ff00002ff []) (by decide +kernel)⟩
def e35 : PLift (Excluded (lightStep [2,1,5,4,6,8,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcdae94aaed72f84088ff7f1a33fda027ec077f4022516c00bfc817ff2f8433f80088ff72d943259637f402ff00002ff []) (by decide +kernel)⟩
def e36 : PLift (Excluded (lightStep [2,1,5,4,7,6,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceae56956af2f88088ff7d1ab3fda027ec077f402151ac00bfc817ff3f8032d920a8f773d903159a37f402ff00002ff []) (by decide +kernel)⟩
def e37 : PLift (Excluded (lightStep [2,1,5,4,7,8,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [21673283,11913795] 0x80bfcdae571f840d0b7c88ff72b8a3fda027ec077f402251ac00bfc817fc88ff73f8032f88084ff7259a37f402ff00002ff []) (by decide +kernel)⟩
def e38 : PLift (Excluded (lightStep [2,1,5,4,8,6,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceae971d920b16bc88ff73b823fda027ec077f4021516c00bfc817ffdda2088ff73f80084ff7159637f402ff00002ff []) (by decide +kernel)⟩
def e39 : PLift (Excluded (lightStep [2,1,5,4,8,7,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [23766339,9820739] 0x80bfccaed4e0bbf2d92088ff73b823fda027ec077f4023512c00bfc817fc88ff7dda233f80084ff7359237f402ff00002ff []) (by decide +kernel)⟩
def e40 : PLift (Excluded (lightStep [2,1,5,6,4,7,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd6e971f88094fd725953e9a63fda027ec077f4022916c00bfc817ff3f80094fd73d9032d943299637f402ff00002ff []) (by decide +kernel)⟩
def e41 : PLift (Excluded (lightStep [2,1,5,6,4,8,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22195523,11391555] 0x80bfcd6e971d94094fd7259533b843fda027ec077f4022916c00bfc817fc94fd73f80084ff72d943299637f402ff00002ff []) (by decide +kernel)⟩
def e42 : PLift (Excluded (lightStep [2,1,5,6,7,4,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfce6e34a4fb70d9a088ff73b883fda027ec077f402191cc00bfc817ff3f8033d9031d98088ff7199c37f402ff00002ff []) (by decide +kernel)⟩
def e43 : PLift (Excluded (lightStep [2,1,5,6,8,4,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc4fb70d9a32f823259532b8a3fda027ec077f4023b04c00bfc817ff2f8232d9233f8032d9433b8437f402ff00002ff []) (by decide +kernel)⟩
def e44 : PLift (Excluded (lightStep [2,1,5,6,8,7,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcd4f54a4f772f82088ff4d4b5ffda027ec077f4022b0ac00bfc817fc84ff72f8233f80088ff72b8a37f402ff00002ff []) (by decide +kernel)⟩
def e45 : PLift (Excluded (lightStep [2,1,5,7,4,6,8,3])) := ⟨verify noneChecked _ (.br [7] 0 1 [16629827,25321347] 0x813fe3fd03158ab4dca365c5369c637dc014b4b7f424c817fc013ff3584b6dc237dc034dca375c40817ff7ec02eb09004ff []) (by decide +kernel)⟩
def e46 : PLift (Excluded (lightStep [2,1,5,7,4,8,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfccaeb7178932d943278933b843fda027ec077f4023514c00bfc817ff2b8533f803299532f883359437f402ff00002ff []) (by decide +kernel)⟩
def e47 : PLift (Excluded (lightStep [2,1,5,7,6,4,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceee24acfa7099d3159933b883fda027ec077f402111dc00bfc817ff3f8033d9032b8931d983119d37f402ff00002ff []) (by decide +kernel)⟩
def e48 : PLift (Excluded (lightStep [2,1,5,7,6,8,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcc4f77178532f84088ff4c4b7ffda027ec077f4023b08c00bfc817fc84ff73f8032b890a8fb73b8837f402ff00002ff []) (by decide +kernel)⟩
def e49 : PLift (Excluded (lightStep [2,1,5,7,8,4,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc4fb71f8209ae7488ff4c4bbffda027ec077f4023b04c00bfc817ff2b85084ff73f8032d9433b8437f402ff00002ff []) (by decide +kernel)⟩
def e50 : PLift (Excluded (lightStep [2,1,5,7,8,6,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcdcf271f82094f7727850dcb2ffda027ec077f402230dc00bfc817fc84ff488ff73f8032f843238d37f402ff00002ff []) (by decide +kernel)⟩
def e51 : PLift (Excluded (lightStep [2,1,5,8,4,6,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc4fd7159530b8b33781333853fda027ec077f4023b02c00bfc817ff1b8333781084ff73f8033b8237f402ff00002ff []) (by decide +kernel)⟩
def e52 : PLift (Excluded (lightStep [2,1,5,8,4,7,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc4fd7159530997337813d9a63fda027ec077f4023b02c00bfc817ff378131b833359133f8033b8237f402ff00002ff []) (by decide +kernel)⟩
def e53 : PLift (Excluded (lightStep [2,1,5,8,6,4,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcccfa7099d32b85337813138b3fda027ec077f4023305c00bfc817ff2b85315933378133f803338537f402ff00002ff []) (by decide +kernel)⟩
def e54 : PLift (Excluded (lightStep [2,1,5,8,6,7,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcecf471b8930787337810ecb4ffda027ec077f402130bc00bfc817fc84ff717833378133f803138b37f402ff00002ff []) (by decide +kernel)⟩
def e55 : PLift (Excluded (lightStep [2,1,5,8,7,4,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcccf671b853259933781333893fda027ec077f4023309c00bfc817ff37813359132b8933f803338937f402ff00002ff []) (by decide +kernel)⟩
def e56 : PLift (Excluded (lightStep [2,1,5,8,7,6,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [23499587,10087491] 0x80bfcccf64e0bdf2b89337810ccb6ffda027ec077f4023309c00bfc817fc84ff737810acf673f803338937f402ff00002ff []) (by decide +kernel)⟩
def e57 : PLift (Excluded (lightStep [2,1,6,4,5,7,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcdaea71f88090ff7e5a508cfd7fda027ec077f4022515c00bfc817ff3f80090ff488ff73d903259537f402ff00002ff []) (by decide +kernel)⟩
def e58 : PLift (Excluded (lightStep [2,1,6,4,5,8,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcdaea71595090ff73784333853fda027ec077f4022515c00bfc817fc90ff73f803338526d50f259537f402ff00002ff []) (by decide +kernel)⟩
def e59 : PLift (Excluded (lightStep [2,1,6,4,7,5,8,3])) := ⟨verify noneChecked _ (.br [7] 0 1 [16629827,25321347] 0x813fe3fd03158ab49cb341cf369c337dc01534d7ec22c817fc013ff2d82b75c1355c937dc036dc20817ff7ec02db05004ff []) (by decide +kernel)⟩
def e60 : PLift (Excluded (lightStep [2,1,6,4,7,8,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc8f771f8432b890c8b7f33893fda027ec077f4023708c00bfc817fc88ff73f80090ff48aef7378837f402ff00002ff []) (by decide +kernel)⟩
def e61 : PLift (Excluded (lightStep [2,1,6,4,8,5,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc8fb71d9232b853259533b823fda027ec077f4023704c00bfc817ff2b8533b8233f80319963378437f402ff00002ff []) (by decide +kernel)⟩
def e62 : PLift (Excluded (lightStep [2,1,6,4,8,7,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfccaed71595329933359233b823fda027ec077f4023512c00bfc817ff3b823299333f80339923359237f402ff00002ff []) (by decide +kernel)⟩
def e63 : PLift (Excluded (lightStep [2,1,6,5,4,7,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22718787,10868291] 0x80bfcd2eb71f88090ff7e5a526b44ffda027ec077f4022d14c00bfc817ff3f80090ff73d90088ff72d9437f402ff00002ff []) (by decide +kernel)⟩
def e64 : PLift (Excluded (lightStep [2,1,6,5,4,8,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [22718787,10868291] 0x80bfcd2eb71d94090ff4996ef3b843fda027ec077f4022d14c00bfc817fc90ff73f8026d50c88ff72d9437f402ff00002ff []) (by decide +kernel)⟩
def e65 : PLift (Excluded (lightStep [2,1,6,5,7,4,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcf6e14b4f9490ff7259533b883fda027ec077f402091ec00bfc817ff3f8033d9031d983199c3099e37f402ff00002ff []) (by decide +kernel)⟩
def e66 : PLift (Excluded (lightStep [2,1,6,5,7,8,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcd4f571f84090ff4dcb4cc4b7ffda027ec077f4022b0ac00bfc817fc94fd73f80090ff73b8832b8a37f402ff00002ff []) (by decide +kernel)⟩
def e67 : PLift (Excluded (lightStep [2,1,6,5,8,4,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd2eb4b2e7490ff737820a56bffda027ec077f4022d14c00bfc817ff1b860a56df3f8033b8432d9437f402ff00002ff []) (by decide +kernel)⟩
def e68 : PLift (Excluded (lightStep [2,1,6,7,4,5,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [19576131,14010947] 0x80bfceae56956ac90ff7378808cfb7fda027ec077f402151ac00bfc817ff3f80088ff73d90090ff7159a37f402ff00002ff []) (by decide +kernel)⟩
def e69 : PLift (Excluded (lightStep [2,1,6,7,4,8,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc8f771b8a30b8d3359433b843fda027ec077f4023708c00bfc817ff3b8433f803399431b8c3378837f402ff00002ff []) (by decide +kernel)⟩
def e70 : PLift (Excluded (lightStep [2,1,6,7,5,4,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceae54a8fd70d990a96df3b883fda027ec077f402151ac00bfc817ff3f8033d90088ff71d983159a37f402ff00002ff []) (by decide +kernel)⟩
def e71 : PLift (Excluded (lightStep [2,1,6,7,5,8,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcecf14a8fd70b8d337840c4b7ffda027ec077f402130ec00bfc817fcacf973f8033b8831b8c3138e37f402ff00002ff []) (by decide +kernel)⟩
def e72 : PLift (Excluded (lightStep [2,1,6,7,8,4,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfccaeb71f82090ff4caabc8cf77fda027ec077f4023514c00bfc817fc88ff48aef73f80090ff7359437f402ff00002ff []) (by decide +kernel)⟩
def e73 : PLift (Excluded (lightStep [2,1,6,8,4,5,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd2ed4e2adf2f81327893138b3fda027ec077f4022d12c00bfc817ff2f813138b32d9133f8032d9237f402ff00002ff []) (by decide +kernel)⟩
def e74 : PLift (Excluded (lightStep [2,1,6,8,4,7,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfccaed7178932f813259532b853fda027ec077f4023512c00bfc817ff2b8532f813299533f803359237f402ff00002ff []) (by decide +kernel)⟩
def e75 : PLift (Excluded (lightStep [2,1,6,8,5,4,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc8fd70d9932f810a96df2b893fda027ec077f4023702c00bfc817ff2f8132d91088ff73f803378237f402ff00002ff []) (by decide +kernel)⟩
def e76 : PLift (Excluded (lightStep [2,1,6,8,5,7,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcc8fd70b8d32f81327850d4b6ffda027ec077f4023702c00bfc817fc94fb72f8132b8933f803378237f402ff00002ff []) (by decide +kernel)⟩
def e77 : PLift (Excluded (lightStep [2,1,6,8,7,4,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcdaea7159532f810daaac8cf77fda027ec077f4022515c00bfc817fc88ff48aef72f8133f803259537f402ff00002ff []) (by decide +kernel)⟩
def e78 : PLift (Excluded (lightStep [2,1,7,4,5,6,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcf2e64a0ff72f88098fb72b893fda027ec077f4020d19c00bfc817ff3f80090ff72b8933d9030d9937f402ff00002ff []) (by decide +kernel)⟩
def e79 : PLift (Excluded (lightStep [2,1,7,4,5,8,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd0f7715953cda93378432b893fda027ec077f4022f08c00bfc817ff378433f8032b893359432f8837f402ff00002ff []) (by decide +kernel)⟩
def e80 : PLift (Excluded (lightStep [2,1,7,4,6,5,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcf6e44a0ff72b8a33788094fd7fda027ec077f402091bc00bfc817ff3f803359232b8933d903099b37f402ff00002ff []) (by decide +kernel)⟩
def e81 : PLift (Excluded (lightStep [2,1,7,4,6,8,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd4f571b8932f84325953338a3fda027ec077f4022b0ac00bfc817ff2b8533f80337883319a32b8a37f402ff00002ff []) (by decide +kernel)⟩
def e82 : PLift (Excluded (lightStep [2,1,7,4,8,5,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd2ed71b8532d923238d33b823fda027ec077f4022d12c00bfc817ff2b8533b8233f80092ef72d9237f402ff00002ff []) (by decide +kernel)⟩
def e83 : PLift (Excluded (lightStep [2,1,7,4,8,6,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd0fb719933cda53359233b823fda027ec077f4022f04c00bfc817ff3b82090ff73f803399232f8437f402ff00002ff []) (by decide +kernel)⟩
def e84 : PLift (Excluded (lightStep [2,1,7,5,4,6,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcfae24a0ff72f88327893238d3fda027ec077f402051dc00bfc817ff3f803278933d90335943059d37f402ff00002ff []) (by decide +kernel)⟩
def e85 : PLift (Excluded (lightStep [2,1,7,5,4,8,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd0f77178932d943278933b843fda027ec077f4022f08c00bfc817fc90ff73f80325993359432f8837f402ff00002ff []) (by decide +kernel)⟩
def e86 : PLift (Excluded (lightStep [2,1,7,5,6,4,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfce2e74a0ff4b56af259533b883fda027ec077f4021d18c00bfc817ff3f8033d9032b89094fb71d9837f402ff00002ff []) (by decide +kernel)⟩
def e87 : PLift (Excluded (lightStep [2,1,7,5,6,8,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcf4f24a0ff72f84327850c4b7ffda027ec077f4020b0dc00bfc817fcb4fa73f803278533b8830b8d37f402ff00002ff []) (by decide +kernel)⟩
def e88 : PLift (Excluded (lightStep [2,1,7,5,8,4,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcd2eb715953259a337823338a3fda027ec077f4022d14c00bfc817ff37823359233f8033b8432d9437f402ff00002ff []) (by decide +kernel)⟩
def e89 : PLift (Excluded (lightStep [2,1,7,5,8,6,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16375875,17211203] 0x80bfcd0fb7178532b8a337820ccb5ffda027ec077f4022f04c00bfc817fca4fd7378233f803338a32f8437f402ff00002ff []) (by decide +kernel)⟩
def e90 : PLift (Excluded (lightStep [2,1,7,6,4,5,8,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceae54a0ff4b16ef37883338a3fda027ec077f402151ac00bfc817ff3f803338a33d90090ff7159a37f402ff00002ff []) (by decide +kernel)⟩
def e91 : PLift (Excluded (lightStep [2,1,7,6,4,8,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfce4f34a0ff72b8a3359433b843fda027ec077f4021b0cc00bfc817ff3b8433f80339943378831b8c37f402ff00002ff []) (by decide +kernel)⟩
def e92 : PLift (Excluded (lightStep [2,1,7,6,5,8,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [20355395,13231683] 0x80bfce4f34a0ff4f4b2f37840c4b7ffda027ec077f4021b0cc00bfc817fca4fb73f8033b88090ff71b8c37f402ff00002ff []) (by decide +kernel)⟩
def e93 : PLift (Excluded (lightStep [2,1,7,6,8,4,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfceae94a0ff72f820caabcacf57fda027ec077f4021516c00bfc817fca8fd4aaed73f80335943159637f402ff00002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c56 : PLift (Block (repChunk 56)) := ⟨block_sound (addChecked e1.down (addChecked e7.down (addChecked e6.down (addChecked e16.down (addChecked e17.down (addChecked e18.down (addChecked e8.down (addChecked e19.down (addChecked e20.down (addChecked e21.down (addChecked e22.down (addChecked e23.down (addChecked e24.down (addChecked e25.down (addChecked e26.down (addChecked e27.down (addChecked e28.down (addChecked e29.down (addChecked e30.down (addChecked e31.down (addChecked e32.down (addChecked e33.down (addChecked e34.down (addChecked e12.down (addChecked e10.down (addChecked e35.down (addChecked e36.down (addChecked e37.down (addChecked e38.down (addChecked e39.down (addChecked e40.down (addChecked e41.down (addChecked e42.down (addChecked e5.down (addChecked e43.down (addChecked e44.down (addChecked e45.down (addChecked e46.down (addChecked e47.down (addChecked e48.down (addChecked e49.down (addChecked e50.down (addChecked e51.down (addChecked e52.down (addChecked e53.down (addChecked e54.down (addChecked e55.down (addChecked e56.down (addChecked e57.down (addChecked e58.down (addChecked e59.down (addChecked e60.down (addChecked e61.down (addChecked e62.down (addChecked e63.down (addChecked e64.down (addChecked e65.down (addChecked e66.down (addChecked e67.down (addChecked e3.down (addChecked e68.down (addChecked e69.down (addChecked e70.down (addChecked e71.down (addChecked e72.down (addChecked e11.down (addChecked e73.down (addChecked e74.down (addChecked e75.down (addChecked e76.down (addChecked e77.down (addChecked e13.down (addChecked e78.down (addChecked e79.down (addChecked e80.down (addChecked e81.down (addChecked e82.down (addChecked e83.down (addChecked e84.down (addChecked e85.down (addChecked e86.down (addChecked e87.down (addChecked e88.down (addChecked e89.down (addChecked e90.down (addChecked e91.down (addChecked e9.down (addChecked e92.down (addChecked e93.down (addChecked e14.down (addChecked e4.down (addChecked e15.down (addChecked e2.down noneChecked))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ 0x0 [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.done 6,.done 7,.done 8,.done 9,.done 10,.done 11,.done 12,.done 13,.done 14,.done 15,.done 16,.done 17,.done 18,.done 19,.done 20,.done 21,.done 22,.done 23,.done 24,.done 25,.done 26,.done 27,.done 28,.done 29,.done 30,.done 31,.done 32,.done 33,.done 34,.done 35,.done 36,.done 37,.done 38,.done 39,.done 40,.done 41,.done 42,.done 43,.done 44,.done 45,.done 46,.done 47,.done 48,.done 49,.done 50,.done 51,.done 52,.done 53,.done 54,.done 55,.done 56,.done 57,.done 58,.done 59,.done 60,.done 61,.done 62,.done 63,.done 64,.done 65,.done 66,.done 67,.done 68,.done 69,.done 70,.done 71,.done 72,.done 73,.done 74,.done 75,.done 76,.done 77,.done 78,.done 79,.done 80,.done 81,.done 82,.done 83,.done 84,.done 85,.done 86,.done 87,.done 88,.done 89,.br [1] 0 1 [22717763,10869315] 0x80bfcd2ed71f810d2adc98f74c4bdffda027ec077f4022d12c00bfc817fc90ff4c4bdc92ef73f8032d9237f402ff00002ff [],.br [1] 0 1 [16629827,16957251] 0x80bfcd6e971f810d6a9c9aeb494fb7fda027ec077f4022916c00bfc817fff5a4090ff496eb73f803299637f402ff00002ff [],.br [1] 0 1 [16629827,16957251] 0x80bfcdae571f810daa5cc8bdc8d6bffda027ec077f402251ac00bfc817fc90ff492ef49ae773f803259a37f402ff00002ff [],.done 90,.done 91,.done 92] (by decide +kernel)⟩
def e94 : PLift (Excluded (expandState (lightStep [2,1,8,7,5,6,4,3]) true 1 4)) := ⟨verify noneChecked _ (.br [3] 0 6 [195956039,113564867,163145095,114357443,113425539,79821891,81236997] 0x12d3d5cb5a421b4f549296fccad2dda5a5334b4b72ce889ad3d5ff4d4049577f794559253df20a5be49577c949fee5bd01db5a43b4b4a4169eaef28abb6b4842d3d5b4b0ad052df []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e95 : PLift (Excluded (expandState (lightStep [2,1,8,7,6,5,4,3]) true 1 4)) := ⟨verify noneChecked _ (.br [3] 0 10 [197002565,196228423,114085059,161832331,114877639,114726019,81122371,80456713] 0x12c3f5cb7a021b0fd49217fccbd0dda7a1334f434d71f2800000ff6d004917ff79c459243ff2085fe4917fc0000012a3fddb7a03b4f424161faef388bb6f4042c3f5b4f02d042ff [.br [5] 0 4 [1605243203,1332392515,1571385731,1299042947,907048899,651482307,882095619,609686787] 0x92b3ddcb4b43432b3dd24b4fd7654d25de534949252ffde1349c13b2db994b4d76d0d2d9b434f7ffa680fe6ac077a49a7de1309c9052ff24957ff6d2d0ddb5349412b3dddf1389017b2d9dfd2a92da5a1a12b3ddb6a692a0b4fd6fa9c489052ff [],.br [5] 0 2 [2141335875,1835389571,643327427,882869763] 0x92a3fd8b434f432a3fd34b0fd7655d05de57414d242ffde1741c13a2fb994f4576d1d0d34acf7492bbbdee6ec077a5987de1701cd042ff34917ff2d2d0ddb5741412a3fddf1781017a2f9dfd6a125a7a1a12a3fdb6ae82b0b0fd6fabc08d042ff []]) (by decide +kernel)⟩
def e96 : PLift (Excluded (expandState (lightStep [2,1,8,7,6,5,4,3]) true 1 6)) := ⟨verify noneChecked _ (.br [7] 0 8 [268124163,262883847,223006089,110417605,79024707,104092613,82171971,72701253] 0x1215dfcbea0218577c10b6f78f5032715f6000000d12efc5ed41dbca4280787838b6e8217de002dbdb7d40490aff8000002517fbf3d80010aefede921b7d404215dff7d800016de [.br [3] 0 2 [1604980035,1236628867,885128259,585008259] 0x92cbf5cb6958432cbf504b6e541adb9501b6e54924aff9b295b76d25699b495b49a65df24957fc1adb9524937ff6f20eb2492ffc904aff04b2fd7edb50124957ff6da561db495a402db95dbc83aedb4ac212cbf5f6da8080b6e56da48d6904aff [],.br [3] 0 1 [1803959619,921759939,2106150275] 0x928bfd8b495b4328bfd04a6e741a9b9d01a6e74d20aff9b395976d656134b2fd492ebed34857fc1a9b9d34837ff6f60e33482ffcd00aff04a2ff7adf50134857ff2da561db59584029b9ddbd838e5bcac2128bfdd6fa8080a6e76dac8c6d00aff []]) (by decide +kernel)⟩
def e97 : PLift (Excluded (expandState (lightStep [2,1,8,7,6,5,4,3]) true 1 13)) := ⟨verify noneChecked _ (.br [7] 0 4 [117227715,114085059,198923269,152754051,153803651,70077253] 0x1205ff340bfe1817fc1037f70f5233715b600000091aefcded41dbea028038f83837e8207fe000dfdb7d404d02ff8000003517bbd3d880102ffedf90197d484205ffd7d880006fe [.br [3] 0 2 [1337337155,1504271747,584373443,885763075] 0x9acbd5cb6d5043acbd504b2ed7c5ad4101b2ed49a4adf9b2d5376d35499b4d5349275df06b6e5412dbb5269377f6f30cb2692f7c984adf06b2f57edb50126917ff6db541db4d52402cbb5dbcc32edb6a821acbd5f2da9080b2ed6da6896984adf [],.br [3] 0 1 [1872110915,2039045507,853604547] 0x9a8bdd8b4d5343a8bdd04a2ef785ed4101a2ef4da0adf9b3d5176d754136b2f549aebcd06a6e74129bbd368377f6f70c33682f7cd80adf06a2f77adf50136817ff2db541db5d504028bbddbdc30e5bea821a8bddd2fa9080a2ef6dae886d80adf []]) (by decide +kernel)⟩
def e98 : PLift (Excluded (expandState (lightStep [2,1,8,7,6,5,4,3]) true 1 15)) := ⟨verify noneChecked _ (.br [3] 0 1 [260193603,226844035,116973763] 0x1283fd8a7a1a1a0ff4d017fccfd05dafa026b0fd4971f6800000efed006817ff7bc419a03ff3005fe6817fc000001aa3f5cb7a03b5f404141feef788397f404283fdb5f00d802ff [.br [5] 0 2 [1537881411,1231935107,653324483,876024579] 0x9ab3d5cb5b4143ab3d524a4ff49a93fddc534b49a12ffdc134bc1bb2d39b4b4d76d4d259b534d7f7e680fc7ac077249afdc130bc9812ff26857ff6d6d05db534941ab3d5dd138b01fb2d1ddd2ab2dada0a1ab3d5b2a696a0a4ff6ea9c589812ff [],.br [5] 0 1 [2074228035,1768281731,909665219] 0x9aa3f58b534d43aa3f534a0ff4da83fddc57434da02ffdc1743c1ba2f39b4f4576d5d0536acf549abbb5ec7ec0772598fdc1703cd802ff36817ff2d6d05db574141aa3f5dd178301fa2f1ddd6a325afa0a1aa3f5b2ae86b0a0ff6eabc18d802ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e99 : PLift (Excluded (lightStep [2,1,8,7,5,6,4,3])) := ⟨verify (addChecked e94.down noneChecked) _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4e0bec000000000000003fda027ec077f4023f00c00bfc817fc000000000000000a0ff73f8037f402ff00002ff [.done 0,.br [3] 0 1 [113564867,229205379,194132291] 0x12a3edcb7a021a8fb49217fccdd15daba233434f76ce889ab3cdff6d004917ff7ac499243ff2085fe4917fcd49f6edbd01db1a63b57444151f6ef5893b6f4042a3edb5704d042ff [],.br [7] 0 4 [268124165,226148739,220908419,110417603,113564867,67460933] 0x1255d7cbea0219575c12b6b78f5032715f669177f6ca94c5ed41db4a528178583ab6a8257d600adadb7d4076ca949215ff2517fbf3d80012aebeda929b7d404255d7f7d800056d6 [],.br [7] 0 2 [117227715,194729475,155901315,70077251] 0x1205ff340bfe1817fc1037f70b52b3795a649577f6ca94cded41dbea028038f83837e8207fe000dfdb7d4076ca949a05ff3597abd2d8a0102ffedf90196d4a4205ffd6d8a0006fe [],.br [3] 0 1 [229205379,194132291,46456003] 0x1283fdcb3a221a0ff493177ccfd05dafa0334b4b76ce889a93ddff2d204997bf7bc419263ef20c5de4997bcd49f6edbd01db5a43b5f404141feef7883b67444283fdb5f00d062ef [],.br [3] 0 1 [260193603,227890563,115927235] 0x1283fd8a5a5a1a0ff4d017fccfd05dafa026b4f572ce8892d3ddefed006817ff7bc419a03ff3005fe6817fcd49fae5bd01cb5a43b5f404141feef788397f404283fdb5f00d802ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e100 : PLift (Excluded (lightStep [2,1,8,6,7,5,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4e8bacb0fd40000000003fda027ec077f4023f00c00bfc817fc0000000000a0ff4a8fb73f8037f402ff00002ff [.br [16] 0 6 [194907461,194133315,160783749,162625923,111213253,111848067,76148291,78612997] 0x13a2eb3745d61e8bacd4177ec5d15ca7a13b57444dd965f77690350bdfb9665762e0a9882ef350bdec84ff66ee82e57d01daba2317f4041d175ee599595f4443a2ebb17455882ef [],.br [7] 0 4 [266028035,262883843,218812293,116707525,74797379,67460931] 0x1215dfcbea0218577c10b6f78f5032755d64b2fd4d12efc5ed41dbca4280787838b6e8217de002dbdb7d40490aff928bfd2557dbf3d80010aefede921b7d404215dff7d800016de [],.br [7] 0 4 [115131587,111987395,156947845,195779077,75317571,67981123] 0x1205ff340bfe1817fc1037f70f5233755964bd74c91aefcded41dbea028038f83837e8207fe000dfdb7d404d02ff92b5db35579bd3d880102ffedf90197d484205ffd7d880006fe [],.br [3] 0 3 [260967747,262809923,260193603,116707525,114877635,226590087] 0x1aa3ed8aba2a3a8fb4d017fccfd05caba23b6f404d51f6b332dbefed006817ff3ac499a03ff3005fe6817fcd49f6e5dd01db7a03957444551f6e7589397f404aa3ed95704d802ff []]) (by decide +kernel)⟩
def e101 : PLift (Excluded (lightStep [2,1,8,7,6,5,4,3])) := ⟨verify (addChecked e95.down (addChecked e96.down (addChecked e97.down (addChecked e98.down noneChecked)))) _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4e0bec000000000000003fda027ec077f4023f00c00bfc817fc000000000000000a0ff73f8037f402ff00002ff [.done 0,.br [10] 0 1 [116181187,18003779] 0x3ddd10a3be23a774417ecc8eed893dcb32bcae64feee8072c9b3d5ab25b7644746e096add120e4ddbeba60e8ff80fad983deb1273378476ee8849df10000002ddd10a3744add991 [.br [] 0 2 [987407363,674583491,351242243] 0x0 []],.done 1,.done 2,.br [10] 0 1 [117227715,16957251] 0x3dfd00ebfa01a7f4017fcc0eef883dcf30bea664faee887ac9a3d5eb05b7e40747e016afd020e0dfbcba64fd6cc1f2f983def10733f8076fe8049ff00000002dfd00a3f40adf981 [.br [] 0 11 [983628359,985726019,686151877,973365059,671707091,979769613,106710469,101742537,110278283] 0x0 []],.done 3]) (by decide +kernel)⟩
def e102 : PLift (Excluded (lightStep [2,1,8,4,5,6,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4e2aecb0f7400000a56effda027ec077f4023f00c00bfc817fca0ff400000a56eca2ef73f8037f402ff00002ff [.br [4] 0 4 [194329155,156621443,101219267,116295811,89037123,86682435,200493059,162621827] 0x12b5abcbba021ad6ac15b556ccd15254b7e4b56ef2ee80cdcd19da8aaa4ab6ef764caeccc15016d544cabec951feeddd01db9a224a96fc15ad5ed4955b774042b5abb334540b6aa [],.br [4] 0 1 [194329155,104358851,156424579] 0x1295bbcbba021a56ec14b5d6ced05254b7e4b8f776ee80cded09daca8a4ab6ef774c2ecec05012d744cabec951fee5dd01dbda024a96fc14added6945b77404295bbb3b414096ba []]) (by decide +kernel)⟩
def e103 : PLift (Excluded (lightStep [2,1,8,5,6,7,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4e4b6cb0fb4c8bec00003fda027ec077f4023f00c00bfc817fc00000a0ff4c8beca4f773f8037f402ff00002ff [.br [7] 0 2 [267076611,224053635,103045059,76929603] 0x1295dbcbea021a576c14b6d78f503350bbe4b2fb76aa92c5ed41daca4a8278683cb6c8297da012db5b7d404945feed5525242bfff3d80014aeded6925b7d404295dbf7d800096da [],.br [7] 0 2 [116180163,196825603,152755075,72174915] 0x1205ff340bfe1817fc1037f707527252bbe6b17af6aa92cded41dbea028038f83837e8207fe000dfdb7d404d42fded5525340bffd1d890102ffedf90195d494205ffd5d890006fe []]) (by decide +kernel)⟩
def e104 : PLift (Excluded (lightStep [2,1,8,5,7,6,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4ecb4cb4f54a8fd400003fda027ec077f4023f00c00bfc817fc00000a8fd4a0ff4acf573f8037f402ff00002ff [.br [7] 0 2 [268124163,224053635,111466179,67460931] 0x12b5d3cbea021ad74c15b6978f503354bafb454d4955fac5ed41da8a5a82f8483db6882b7d2016da5b7d4076ca94ed5525242bfff3d80015ae9ed492db7d4042b5d3f7d8000b6d2 [],.br [7] 0 2 [117227715,195778051,151707523,73222467] 0x1205ff340bfe1817fc1037f70552f256bafb454d4d52f9cded41dbea028038f83837e8207fe000dfdb7d4076ca94ed5525340bffd158b0102ffedf9019554b4205ffd558b0006fe []]) (by decide +kernel)⟩
def e105 : PLift (Excluded (lightStep [2,1,8,6,5,7,4,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4f4b2cd0beca8fb400003fda027ec077f4023f00c00bfc817fc00000a0ff4a4f74b4f373f8037f402ff00002ff [.br [7] 0 2 [268124163,226148739,75882051,100949955] 0x12d5cbcbea021b572c16b6578f503350bbfb4d4976ca94c5ed41da4a6a8378283eb6482d7ca01ad95b7d40769a92ed552524abdff3d80016ae5ed2935b7d4042d5cbf7d8000d6ca [],.br [7] 0 2 [194730499,151707523,108806595,82691139] 0x1205ff340bfe1817fc1037f703537252bbfb4d4976ca94cded41dbea028038f83837e8207fe000dfdb7d40769a92ed5525348bdfd0d8d0102ffedf90194d4d4205ffd4d8d0006fe []]) (by decide +kernel)⟩
def e106 : PLift (Excluded (lightStep [2,1,8,6,7,4,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4eaaacb0fd400000ad6affda027ec077f4023f00c00bfc817ffd5a5000000a0ff4aaeb73f8037f402ff00002ff [.br [12] 0 2 [226148739,267603971,76148291] 0x37f6808bfa038fda013fac0f05557eeed219455372eaa0ed4555101cfd8bd60b3fa40a0a6aacbea03b51557bfb4065554535575bd159533fb407752d49555567f680d559525f581 [],.br [3] 0 2 [260713795,262289731,117227715,114611395,226590085] 0x1aabad8aaaaa3aaeb4d017fccfd05caaaa3b6f404d55d6e5cd21efed006817ff3a8699a03ff3005fe6817ff2ee80e5d541db7a03955544555d6e750d397f404aabad95514d802ff []]) (by decide +kernel)⟩
def e107 : PLift (Excluded (lightStep [2,1,8,4,5,7,6,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4eaaafcda90a8fb4ad6affda027ec077f4023f00c00bfc817fc996bca0ff4ad6acaaeb73f8037f402ff00002ff []) (by decide +kernel)⟩
def e108 : PLift (Excluded (lightStep [2,1,8,4,6,5,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4e2aecb4f54996bca56effda027ec077f4023f00c00bfc817fca0ff7f5a20b566ca2ef73f8037f402ff00002ff []) (by decide +kernel)⟩
def e109 : PLift (Excluded (lightStep [2,1,8,4,6,7,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4eea4cb0fb7d5a90acf57fda027ec077f4023f00c00bfc817fff5a20a0ff4a8f74aee573f8037f402ff00002ff []) (by decide +kernel)⟩
def e110 : PLift (Excluded (lightStep [2,1,8,4,7,6,5,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4e6acfcda50aaed4a4fd7fda027ec077f4023f00c00bfc817fca4fd7eda20a0ff4a6ed73f8037f402ff00002ff []) (by decide +kernel)⟩
def e111 : PLift (Excluded (lightStep [2,1,8,5,4,6,7,3])) := ⟨verify noneChecked _ (.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4eaaacb0f74a96eff1a63fda027ec077f4023f00c00bfc817fca0ff4a96eca2ef4aaeb73f8037f402ff00002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c57 : PLift (Block (repChunk 57)) := ⟨block_sound (addChecked e102.down (addChecked e107.down (addChecked e108.down (addChecked e109.down (addChecked e110.down (addChecked e111.down (addChecked e103.down (addChecked e104.down (addChecked e105.down (addChecked e106.down (addChecked e100.down (addChecked e99.down (addChecked e101.down noneChecked))))))))))))) _ 0xb7feaa102df94f3745a7ea9102dffaa840b7eb3c541f3faa440b7e83cf02dfa0f3cab6bd2c522ddf4b1487e7ea8902df90f3c0b7e43cf41f3dcb240b7e659b02dfa8f2f659243e702dfa0f3c0b7e83cf22db896ed4b5625bb11f9fda0bed05f682fb417da0bed05f682fb417da0bed05f682fb417da0bed05f682fb417da0bed05f682fb417da0bed04000000000000000000000000000000000000000000000000000000000000000000000000 [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.br [1] 0 1 [25067843,8519235] 0x80bfcc0ff4eaaacb2eb7d5a508d6dffda027ec077f4023f00c00bfc817ffeda40a0ff7d9a50aaeb73f8037f402ff00002ff [],.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4f6a2cb56aca96ec956bffda027ec077f4023f00c00bfc817fca0ff4a2ef4a96ecb6e373f8037f402ff00002ff [],.done 6,.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4e4bacb56aca8fd4956bffda027ec077f4023f00c00bfc817ffeda40956dca0ff4a4fb73f8037f402ff00002ff [],.done 7,.br [1] 0 1 [16629827,16957251] 0x80bfcc0ff4f2a6cb16ec996dca4f77fda027ec077f4023f00c00bfc817fca0ff4a2ef4a96ecb2e773f8037f402ff00002ff [],.done 8,.done 9,.done 10,.done 11,.done 12] (by decide +kernel)⟩
def e112 : PLift (Excluded (lightStep [2,5,1,7,8,6,4,3])) := ⟨verify noneChecked _ (.br [10] 0 1 [22719043,10802627] 0x1f268f2f4535f413a26cf7740b7348bad6537248f2f053af450d1bafaa657e229f5f412238cf7f4037348a7fc025e8a5c9a3 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c58 : PLift (Block (repChunk 58)) := ⟨block_sound (addChecked e112.down noneChecked) _ 0x16ffb54205bf21e7a0f9fb52205bfed50816fc000083e702dfa0f3c0b7e45b7fb427da13ed09f6840000096f4000055ad12def5a48000025bd51f4800004b7bd69211fc88fe447f223f909fc84fe427f213f902dffaa840b7e23cf21f3faa440b7feaa102dfdda8ba593ea9102df90f3c0b7e43cf12db88f9d07e683f351e9eaaa7d513ea8902dffaa840b7e23cfdb497aa440b7feaa102dfa4f37a593ea9102dfeda880b7ed3c912db88f9d07e7b2c521f990fcfd513ea89 [.br [] 0 2 [32196867,25440195,20623939,22402179] 0x0 [],.done 0,.br [10] 0 1 [24814147,8707523] 0x1d26af3f4139a6974746b7740b534abbd613524af3f013bf410c1befba6175742bd229e138af7f403534aa7fc027e82549ab [],.br [10] 0 1 [25068099,8453571] 0x1f268f3f413926afaa6977740b7348bbd6137248f3f013bf410c1befba617b6617d229e3388f7f4037348a7fc027e825c9a3 [],.br [7] 0 1 [16629827,25321347] 0x813fe3fd0355454917bfd4a94aef277dc012b8abd42d4817fc013ff55454817ff65456d6b477dc00aaf2f7ec02aa1a804ff []] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c59 : PLift (Block (repChunk 59)) := ⟨block_sound noneChecked _ 0x51f4916f76d2445bd21fc90fe487f243f911fc88fe447f223f915dc916f4577245bd02dffaa840b7ff690ed48faa440b7feaa102dffda4087cfea9102dff6a840b7e43cffb447da2107e7aaa9ed44f6a27d513ea8902dffaa840b7ff690ed48faa440b7feaa102dffda4147cbea9102dff6a840b7fb694fb447da23554baaa5ed44f6a27d513ea8902dffaa840b7ff69041f3faa440b7feaa102dffda4107cfea9102dfeaa940b7ff6880000116ec87e7ea89 [.br [5] 0 2 [12899267,13693635,27358597,27133507,25831235] 0x90bee3fc435fc024b4d767c08b4f4feda10917efca2b490fec10bec917ef6b4175fc00a0fdf6fc00b4f4f6f412bf04042fb [],.br [10] 0 1 [25068099,8453571] 0x1e474f3f413947576f40b6554b6b44bbd6136454f3f013bf410c1bef6b44bb4717c435e2594f7f4036554a7fc027e82591d3 [],.br [10] 0 1 [25068099,8453571] 0x1e664f3f413966576f40b6744bb2697bd6136644f3f013bf410c1befaa657b6617c625e2784f7f4036744a7fc027e8259993 []] (by decide +kernel)⟩
def e113 : PLift (Excluded (lightStep [2,6,5,1,8,7,4,3])) := ⟨verify noneChecked _ (.br [2,5,7] 0 1 [16629827,27940483] 0x813ff2d4a4a576cd1bdb65c8a7bd037dc01030fcc1bdf2d0a4013ff7dc03ace876d4849576f7ec025a94804ff7bb818ff10d7f0092d35d9d05f2aa929bb3dbb01f28adfba81492cbdad05d7f00fba81dbf00f7a88afc116ee05eae87374275bc826fc0b77c026349f715176ac867741b37027b74277bc03aae876b48777c03b66266e84daba1 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c60 : PLift (Block (repChunk 60)) := ⟨block_sound (addChecked e113.down noneChecked) _ 0x16fc279e05bffb4876a47a5a205bfd554816ffed21ba9109f3816ffb54205bfdd50fda23ed11ba89dd44f6a27b513d2c945d9816fc279e05bffb4876a47a5a205bfa556816ffed215a9509f3816ffb54205bf00007da2107e683f3ed44f6a27a59285bb02df800000b7ff690dd48a2e9c0b7faaa502dfa0f9c0b7fbaa102dffda20000093d3dd4484fcc0b7fdaa102dff5a4b7523da9102dff6a840b7f92cb02dfeea840b7fd68afb427da13ed09f684 [.done 0,.br [3,12] 0 1 [16375875,25845123] 0x7f780ca555c6654ea3c5c8656de74000c7fea1d5ca455404bfdf7009ff00ff680d6744fe6a035aabea1d594aab7de01aea473fc020b0f66b49677c132b0c72e847ae6473f803bfc032d0c6eaa573f8035fc032b0c72f843bee027f804ba91 [],.br [10] 0 1 [25071683,8449987] 0x1d47573f48394754f1a7777443d22d7bd683545573f083bf483d42d6159577f403d22d7bd680e1a7f555527fc027e90551d5 []] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c61 : PLift (Block (repChunk 61)) := ⟨block_sound noneChecked _ 0x5bf09e7816ffed215a95a96a816fed55205bffb485ea4427ce05bfeb52016ffad29f688bd44dea2447e623f315d9800000b7e53cd02dffda437523b2d102dfcaaac0b7ff690bd4894f940b7fbaa102dffda23554a25bb11f984fcc0b7e23cf02df88f3f752255ad02dff5a900b7fa696db4508f9c0b7fbaa102dfeda484b6ff684fb427da13ed09f68441fca0fe507f283f941fca0fe487f243f921fc90fe487f243f929ec9ae64000053e9bb49216f6ed144bb92dd8a16f4977285bd [.br [10] 0 1 [10021315,23500355] 0x1da6973b4935f40b0b0db774135b48bb96935a4973b093bb490c5b6fca25f9a697774125bc877f4035b4927fc027692569a5 [],.br [] 0 2 [24023619,32721923,10330499] 0x0 []] (by decide +kernel)⟩
def c62 : PLift (Block (repChunk 62)) := ⟨block_sound noneChecked _ 0x2df84f3c0b7ff69011f38ae9c0b7e000002dffda4047ce13e702df88f3c0b7e23cffb447da237513ba89d554e4ba745b3b2c9 [.br [2,4] 0 1 [24021571,28406403] 0x69a95cdf04e5b85dbf009df08c8c35ea3c5c9a15e9995cde04412d7db521eab85cac25ddf00dbf00edb849be0926a55dee073fc025fc0b0b0d7a6e275b487ad6475ec066f44b3f803bfc035d4879ae173f8032b0c75fc03bee027f8057b81 []] (by decide +kernel)⟩
def c63 : PLift (Block (repChunk 63)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def e114 : PLift (Excluded (expandState (lightStep [2,1,7,8,5,6,3,4]) true 12 9)) := ⟨verify noneChecked _ (.br [1,3] 0 1 [265949507,145091907] 0x75ff0193f80305b111705bfd9fe0135fc104eaaae49e1212aabb92d888542feed7d02d9fc01bbfc0323705099575c97c042555776bf8078fa40b3f802aff80b3fc01505bf2804fea55d506adaa8202ff32b4ab91f8108adab8322f7cfdd00256d566fd80edfd0032b6aa000bfc6adaa8a05ff0645efd79d004aaabedfd0097fc004027f97f800002ff []) (by decide +kernel)⟩
def e115 : PLift (Excluded (expandState (lightStep [2,1,7,8,5,6,3,4]) true 16 0)) := ⟨verify noneChecked _ (.br [1,7] 0 1 [150455363,252369667] 0x2cabab92a8ab037050355d506abab91b82b2db9064962acbde008574540aeaae4a82bf154580557572fb8064ae0acbde0192d88b353d46caa2ab2a8a8655d5e2acb0155d52507fb97f400341fe8202fff555580a0ff6355d48263edcfdd00056d562fd8081575542aea8000bfc102ff8243fdf755481a0ff40aaabedfd00b7f400283fd97f800002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e116 : PLift (Excluded (lightStep [2,1,7,8,5,6,3,4])) := ⟨verify (addChecked e114.down (addChecked e115.down noneChecked)) _ (.br [5,12,14,16] 0 1 [19650051,27801027] 0xc7f04c7f041d5551d559285fdd7d02c7e04e7f04c6e0a195751d5599ff00d7f00c7e04000008fe0800000d975737c2367c405d5545d594d9b573782059757258a85d59777c032784b67c4098fb7268aacf09165d535d9535d95db720de74015d55ca06b0000015d959ff00df700de740cb622ea7a815b55ca26a0000057655aba2b37c236fc005d554555d7ab62b37820597572b828555d777c032f80b6fc0090ff7268aadf014ae8a [.br [3,5] 0 1 [74306627,112338307] 0x1ca64ac299296ae8ad37c2345e0ad6fc025df1005d5574a64a0555d76ad8ad37820165d5d2b82815575d77c035bf00090ff749a2aa532556f80a95d14e5b11616c44dbf4169fe012bf8203aaaba4f0902aabba5b11050bfbabe8169fc01b7f8068dc140caba82aabbabf8069fc01cbd2152d88a9fe0197e82 [],.done 0,.br [5,7] 0 1 [82678851,102388611] 0x1c6e0ac1b828355d50d575746e0ad6dc834962ad7bc025f7400575574a82b35574c155d5d7dc035ef00d2d88b6a7a8056d574aa2aa3705669aa82abaae2f0560bc14b574569be11a2f056b7e012ef8802eaaba532502aaebb56c569bc100b2ea82aaebaef80697c05adf800487fba4d1551782ab7c054ae8a [],.done 1]) (by decide +kernel)⟩
def e117 : PLift (Excluded (lightStep [2,1,5,6,7,8,3,4])) := ⟨verify noneChecked _ (.br [7] 0 10 [29771651,27675529,24891401,18537603,11061957,10079303,5526981,4544327] 0xc57773dc831b848000033588b7bc027dd00475773a08f3d880457777dc033b808000033588b7bc0046d773a88af701115dd [.br [5] 0 2 [262476611,131229059,212398787,81757187] 0x3cae0acaee81a2b829753656cb7489a6eb1b4dd23e47037d6f00d94c940574d7752e56cb648dd6e91b2b8280ae9aed7740f95c05f5bc0365b247c6a22b5dd02cae0ab2dd22ca6ca [],.br [5] 0 2 [261363139,260380483,133390595,132277123,210302661] 0x3cee02ca6e91a3b809773616cf7409aeea1b4dd23e47037d2f08d9cc840474f7772e16cf640ddee81b3b80808e9eed7740f95c05f4bc2367b207c2a2ab4dd22cee02b3dd02ce6c2 []]) (by decide +kernel)⟩
def e118 : PLift (Excluded (lightStep [2,1,7,8,6,5,3,4])) := ⟨verify noneChecked _ (.br [1] 0 1 [22717763,10869315] 0x80bfcd0fd71f810d0bdc00003fba000697e7ec077f4022f02c00bfc0697c817fc0000090ff73f8032f8237f402ff00002ff [.br [4] 0 4 [194906947,198846787,164977029,111213251,111848067,82171971,78359043] 0x1263edcbba02198fb49117fccdd19d8382fb6744664e0dffce802074be4897ff7c4599223ff2045fe40e97c912ffeddd01d93827b67444131f6ef88b3b77404263edb6704d022ff [],.br [4] 0 1 [264907075,112513731,226589571] 0x1243fd893836190ff4d017fccfd09d8780fb6f404d31f6fb8aa324d7ba6817ff7d4519a03ff3005fe49af74d02ffe5dd01d97807b6f404121feefa8a397f404243fdb6f00d802ff []]) (by decide +kernel)⟩
def e119 : PLift (Excluded (lightStep [2,1,6,5,8,7,3,4])) := ⟨verify noneChecked _ (.br [1,3,5] 0 1 [24020291,11662403] 0x1dbe223fc435fc01755143d14d2513f29928251df6f40bdba21517372b828555d75fc036fc03caaa86aaad6f886ce8a8df0c0945f9bf04ddf0057551de740135750565d8de0c444dbdef000147f1555dddf009bb24bbc0533a2880bfd559506555c90ff737823fba0056d567ec077f40155d5000bfc56d54817ff3f8005555f7f402ff00002ff []) (by decide +kernel)⟩
def e120 : PLift (Excluded (lightStep [2,1,6,7,8,3,5,4])) := ⟨verify noneChecked _ (.br [7] 0 12 [22727305,20696069,16044231,28005643,9754311,27673987,2645443,4541259] 0xcb7373dc4399ea32d84a77d037bc014f4340717f7a4873d8404b7377bc037dc03b9e832d84b75c800697f348caeb1112dcd []) (by decide +kernel)⟩
def e121 : PLift (Excluded (lightStep [2,1,5,7,6,8,3,4])) := ⟨verify noneChecked _ (.br [7] 0 6 [32915845,25644803,24891397,19585667,8965831,5592389,2448195] 0xc57773dc831385b2b84b3588b7bc027dd00475773a08f3d880457777dc033b80b3588b158cb7bc0046d773a88af701115dd []) (by decide +kernel)⟩
def e122 : PLift (Excluded (lightStep [2,1,6,5,7,8,3,4])) := ⟨verify noneChecked _ (.br [7] 0 4 [29771653,23777923,20699139,12175429,5526979,352067] 0xd57573dc830b86b2d88b63c337bc027dd00575572a0af3d880557577dc032b82b2d88b7bc036bc2056d572a8aad705155d5 []) (by decide +kernel)⟩
def e123 : PLift (Excluded (lightStep [2,1,6,7,5,8,3,4])) := ⟨verify noneChecked _ (.br [7] 0 4 [25644805,24891395,22729347,16302275,14271043,2383301] 0xed7173dc83158ab4bc5353c637bc027dd006f517120ef3d8806d7177dc03158ab7bc035bc4353c606ed17128eaa70d1b5c5 []) (by decide +kernel)⟩
def e124 : PLift (Excluded (lightStep [2,1,5,6,8,7,3,4])) := ⟨verify noneChecked _ (.br [7] 0 2 [31867779,18603011,12110019,4544323] 0xd57572dca35dc832b82b258ab7bc027dd00575572a0af2d8a0557577dc034dca33b80b258ab7bc0056d572a8aaf701155d5 []) (by decide +kernel)⟩
def e125 : PLift (Excluded (lightStep [2,1,5,8,6,7,3,4])) := ⟨verify noneChecked _ (.br [7] 0 2 [30886147,17554947,16302275,2381763] 0xed74715cb35dc834dca33381b7bc027dd006f547120bf158b06d7477dc034dca355c933b80b7bc006ed47128baf7011b5d1 []) (by decide +kernel)⟩
def e126 : PLift (Excluded (lightStep [2,1,5,8,7,6,3,4])) := ⟨verify noneChecked _ (.br [7] 0 2 [26692867,23843331,14207171,2381763] 0xcd76735c93158ab6dc833381b7bc027dd004f5673209f358904d7677dc033381b55c933b80b7bc004ed673289af701135d9 []) (by decide +kernel)⟩
def e127 : PLift (Excluded (lightStep [2,1,7,5,6,8,3,4])) := ⟨verify noneChecked _ (.br [7] 0 2 [26692355,24825987,15320131,286659] 0xf57273dc831d88b4bc5363c337bc027dd00775270a0df3d880757277dc031d88b6bc137bc034bc5076d270a8da970b1d5c9 []) (by decide +kernel)⟩
def e128 : PLift (Excluded (lightStep [2,1,7,6,5,8,3,4])) := ⟨verify noneChecked _ (.br [7] 0 2 [25644803,24825987,13158083,3496259] 0xe57373dc831d88b4bc53158cb7bc027dd00675371a0cf3d880657377dc031d88b7bc032b84b5bc4066d371a8cab709195cd []) (by decide +kernel)⟩
def e129 : PLift (Excluded (lightStep [2,1,5,7,8,6,3,4])) := ⟨verify noneChecked _ (.br [4] 0 1 [14012995,27421571,25704899] 0x1bba0b3fc025fc207d52757c102d16f55c90455f42d9673f8004977755c90455f45d5675fc002d16f3f8033688a7f804ee82 []) (by decide +kernel)⟩
def e130 : PLift (Excluded (lightStep [2,1,6,8,7,3,5,4])) := ⟨verify noneChecked _ (.br [4] 0 1 [30681539,11131459,25326467] 0x1d5e923fc235fc017b5043b12f53d134dc502b16f6f40bd5a90313af55c93278185b5675fc036fc032f8134ec5076a4d57a4 []) (by decide +kernel)⟩
def e131 : PLift (Excluded (lightStep [2,1,5,6,3,7,8,4])) := ⟨verify noneChecked _ (.br [1] 0 1 [24551747,9035331] 0x80bfcc4ef71f8832d92325953fba026cc667ec077f4023b10c00bfc84ff73f80056cd446cf72d9433b9037f402ff00002ff []) (by decide +kernel)⟩
def e132 : PLift (Excluded (lightStep [2,1,6,7,8,5,3,4])) := ⟨verify noneChecked _ (.br [1] 0 1 [24021315,9565763] 0x80bfcc8fb71f82090ff4c8bbffba000697e7ec077f4023704c00bfc0697c817fc88ff73f80090ff7378437f402ff00002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c64 : PLift (Block (repChunk 64)) := ⟨block_sound (addChecked e131.down (addChecked e117.down (addChecked e124.down (addChecked e121.down (addChecked e129.down (addChecked e125.down (addChecked e126.down (addChecked e122.down (addChecked e119.down (addChecked e123.down (addChecked e120.down (addChecked e132.down (addChecked e130.down (addChecked e127.down (addChecked e128.down (addChecked e116.down (addChecked e118.down noneChecked))))))))))))))))) _ 0x8bba00000000000014baa000022ee80001ab4a000012ee80000ab5a000012f6800004bba00005ad4956d44bda00004ad6800012b5a55b50000017f40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd [.done 0,.done 1,.done 2,.done 3,.done 4,.br [] 0 4 [24822915,11913795,27798981,22795267,9755331,4666117] 0x0 [],.done 5,.done 6,.done 7,.done 8,.done 9,.done 10,.done 11,.br [1] 0 1 [23766339,9820739] 0x80bfcc8fd47552f2f81327853fba002695e7ec077f4023702c00bfc2695c817ff2f8105556f3f803378237f402ff00002ff [],.done 12,.br [1] 0 1 [21670723,11916355] 0x80bfcd8fa7178532f810d8baffba000697e7ec077f4022705c00bfc0697c817fc88ff72f8133f803278537f402ff00002ff [],.done 13,.br [1] 0 1 [22718787,10868291] 0x80bfcd0fb7178505555f37823fba001696e7ec077f4022f04c00bfc1696c817ff378233f8004d55f2f8437f402ff00002ff [],.done 14,.br [1] 0 1 [19574083,14012995] 0x80bfce8f94a0ff72f820c8bbffba000697e7ec077f4021706c00bfc0697c817fca8fd73f80337843178637f402ff00002ff [],.done 15,.done 16] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e133 : PLift (Excluded (lightStep [2,3,1,8,7,6,5,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1fd60b3f4139d6280000000003bb6137d408039f73f013bf411827f40000000003dd219425f77f400039f67fc027e825f582 [.br [4] 0 4 [162470469,195582851,196242179,114665605,81447235,79755715] 0x3f3496cb7e01acd259fdac14cbf18da7e2134fc63b8a5b7ead84fb6a05bcca5779a4b7fb4822881fe5927f7faa436dbf00da7e201b0faf79b4a6b3496b6fc02f3496b4f853db582 [],.br [7] 0 2 [255116931,82497859,227740995,105716355] 0x1629ddcbde01ef9a083156efced04fccb147927762efa06dcf2048743bb74c84a0d3e862bdd0855bbb7bc00b14feff6486fdcb045847ff6eb9069d522b7bc00629ddf3b41042add [],.br [7] 0 1 [188143107,164698563,68702147] 0x1609fd3c13fbcf9a883057ef4ed24eccb5459a7766efa06def0048347bb7cc04e0d2e860bfd0815fbb7bc00f04fef764a6edcb4478477f6fb8069f50297bc80609fdd3b49040afd [],.br [4] 0 3 [227482179,227879621,261769987,260594563,260209411,81850823] 0x3f74868a7e31add219bfac14cff08dafe01dcd25bf8a5376ed84ebea05bdca177ba4377f4823801fe7827f7baa4b65bf00dafe001a0fef7bb426b748697fc02f7486b5f8135f582 []]) (by decide +kernel)⟩
def e134 : PLift (Excluded (lightStep [2,3,1,5,6,7,8,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [24552003,8969667] 0x1fd60b3b5139b6900000377413b970b7d408039f73b113bb513f921bbb6100000377411464f77f400039f67fc0276a25f582 [.br [6] 0 2 [229320003,131418755,246719107,80399683] 0x3ead94cafe01aab6517574a6cbf109a7e61b4fc43eae8215993d0ab6d20535b7756ca6cbe10dd7e21b2b8536bf807d5d04fccb85b2f8400a6b6eab592b5fc02ead94b2fc42cae94 [],.br [6] 0 4 [227224901,133513859,132597251,244624005,83542339,82363843] 0x3eed84ca7e21abb611777426cff009afe41b4fc43e8e8a15d92d0a36f20435f7776c26cfe00ddfe01b3b8136bf807d1d14fc4ba5b3f800086beeaf582b4fc42eed84b3fc02cee84 []]) (by decide +kernel)⟩
def e135 : PLift (Excluded (lightStep [2,3,1,7,8,6,5,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [22972995,10548675] 0x1fd60b2f4535f413ad64800003ab6537d408039f72f053af451827f400003ed21b5f411525b77f400039f67fc025e8a5f582 [.br [5] 0 2 [160904771,198726531,112169987,81850819] 0x3f94a6cbbe01ae5299feac14cdf30d83c59b67c8264f1a7784e6fbaa05be4a977ca537fd4822841fffe921b6ef806c9e24db3e40198f6f7cb526b94a6b77c02f94a6b67893dd582 [],.br [5] 0 2 [231027395,226965059,260593541,83026243,78702019] 0x3fb486893c69aed219bfac14cff10d87c19b6fc03bca537f84c6ebea05beca177da4377f4823801ffde929b2ef806cbe04db7e00190fef7db426bb48697fc02fb486b6f8135f582 []]) (by decide +kernel)⟩
def e136 : PLift (Excluded (lightStep [2,3,1,8,6,7,5,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1fd60b3f413956abcd25800003bb6137d408039f73f013bf411827f400003dd21bd5299425f77f400039f67fc027e825f582 [.br [16] 0 4 [162869957,196629379,196244227,110074883,109427843,76209477] 0x3e55aaecab55a956a9bbad16c5f28ca7e21b57c83b36d2757522dca753b956ab62f141c80df3d13bb377c232bf806d5f208bfe001e8b5f72bd46a55aa95fc82e55aab17ca3575a2 [],.br [4] 0 1 [227351235,262173571,80931139] 0x3754a68abe518d5299bfac14cff08cabe41b6fc03baa5376ed84ebea059d4a973aa5377f4823801ffdd929b2ef806dbf00cabe403a8f6f3ab526354a697fc02754a69578935f582 []]) (by decide +kernel)⟩
def e137 : PLift (Excluded (lightStep [2,3,1,8,7,5,6,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1fd60b3f4139d62800003a36d3bb6137d408039f73f013bf411827f7ab65000003dd219425f77f400039f67fc027e825f582 [.br [4] 0 2 [162470467,196758275,113621123,80800195] 0x3f24d6cb5e81ac9359fd2e14caf58da5ea134bd632cf907724d6fb4a85bc8b577926b7fa4c228a17ffd921b2df806daf40da5ea01b4eaf7936a6b24d6b6bd02f24d6b4b953da5c2 [],.br [4] 0 2 [228010563,226835139,260078469,83411395,82497859] 0x3f74868a5eb1add219bfac14cff08dafe01dc935b2cf907f24c6ebea05bdca177ba4377f4823801ffdd925b2df8065af40dafe001a0fef7bb426b748697fc02f7486b5f8135f582 []]) (by decide +kernel)⟩
def e138 : PLift (Excluded (lightStep [2,3,5,6,1,8,7,4])) := ⟨verify noneChecked _ (.br [4,6] 0 1 [25069635,27356035] 0x242f78ff20d7f004da15d9f04fae88f6692245f7f24da243f7042f705a75d7f00dbf002d3a7245f7dbd08afc2010bdc80bfcc0fbfd9b0a6fc201e8e7fba00069f4039fb7f40156c9400bfc069f73f800168f7fba00029ff7f402ff00002ff []) (by decide +kernel)⟩
def e139 : PLift (Excluded (lightStep [2,3,6,5,8,7,1,4])) := ⟨verify noneChecked _ (.br [3,5] 0 1 [23766339,28660867] 0x7b7828ff10d7f005db05f0eac05a3ddb70204c7df24eafb68204abd0da5515b35d7f00dbf0004c7ddb5421b62b6de0884afc4e8d7dba826fc1377c015ec47e9a88078fb7b5004ecd404aff7bc004ecd456c7777c00068ff7b5002d8e812bf []) (by decide +kernel)⟩
def e140 : PLift (Excluded (lightStep [2,3,1,6,5,8,7,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [33358147,28120387,18266693,15385925,4288067,1145411] 0x813fc568ac674b4129ef65d20051ff7dc027ec04039f456cac013ff7dc00129ec435f4168ec574b4029ff7ec0006be804ff []) (by decide +kernel)⟩
def e141 : PLift (Excluded (lightStep [2,3,1,7,8,5,6,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [28120387,21412419,16433475,1142339] 0x813fc568ac229efa9f4325950051ff7dc027ec04039f456cac013ff7dc00555afe9b10229ec574b4029ff7ec0006be804ff []) (by decide +kernel)⟩
def e142 : PLift (Excluded (lightStep [2,3,1,5,6,8,7,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b2b5535b513ab65377413a974b7d408039f72b153ab553f921bc935bbb61377411564b77f400039f67fc0256aa5f582 []) (by decide +kernel)⟩
def e143 : PLift (Excluded (lightStep [2,3,1,5,7,6,8,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b3b513936b34b55377413b970b7d408039f73b113bb513f921bbb6137741357491464f77f400039f67fc0276a25f582 []) (by decide +kernel)⟩
def e144 : PLift (Excluded (lightStep [2,3,1,5,7,8,6,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b235b3535336b51377413a17ab7d408039f7231b3a35b3f921b7741353533ab6915e4577f400039f67fc0246b65f582 []) (by decide +kernel)⟩
def e145 : PLift (Excluded (lightStep [2,3,1,5,8,6,7,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b135735b513474d3774139176b7d408039f71317393573f921b5745377413bb6116e4977f400039f67fc0226ae5f582 []) (by decide +kernel)⟩
def e146 : PLift (Excluded (lightStep [2,3,1,5,8,7,6,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b335339d64b6b51377413b172b7d408039f733133b3533f921b77413d133bbb6114e4d77f400039f67fc0266a65f582 []) (by decide +kernel)⟩
def e147 : PLift (Excluded (lightStep [2,3,1,6,5,7,8,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b2b5538b6d36f41367453b970b7d408039f72b153ab553e925bab6536f413f5219564b77f400039f67fc0256aa5f582 []) (by decide +kernel)⟩
def e148 : PLift (Excluded (lightStep [2,3,1,6,7,5,8,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b135d3574536f413917cbb970b7d408039f7131d3935d3d12db57453f521b6f4116e4377f400039f67fc0226ba5f582 []) (by decide +kernel)⟩
def e149 : PLift (Excluded (lightStep [2,3,1,6,7,8,5,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [24023619,9498051] 0x1fd60b37491625b76f413b568bb36937d408039f737093b7491827f7f5219425f76f4114a5777f400039f67fc026e925f582 []) (by decide +kernel)⟩
def e150 : PLift (Excluded (lightStep [2,3,1,6,8,5,7,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b374534b5936f41367493b36537d408039f737053b7453e929b6f4136b513574914a5b77f400039f67fc026e8a5f582 []) (by decide +kernel)⟩
def e151 : PLift (Excluded (lightStep [2,3,1,6,8,7,5,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [15917379,17604291] 0x1fd60b274b3574936f413a56aba36b37d408039f7270b3a74b1827f7f521b6f411425f55a5577f400039f67fc024e965f582 []) (by decide +kernel)⟩
def e152 : PLift (Excluded (lightStep [2,3,1,7,5,6,8,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b0b5b35f4134f493474b3b970b7d408039f70b1b38b5b3c92bb5f413474b35b511764577f400039f67fc0216b65f582 []) (by decide +kernel)⟩
def e153 : PLift (Excluded (lightStep [2,3,1,7,5,8,6,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b2f4935f4134b55357453b174b7d408039f72f093af493d925b574535f41353551525777f400039f67fc025e925f582 []) (by decide +kernel)⟩
def e154 : PLift (Excluded (lightStep [2,3,1,7,6,5,8,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [16433475,17088195] 0x1fd60b1b5935f413897ab57493b970b7d408039f71b1939b593d929b5f4135b513ed219664777f400039f67fc0236b25f582 []) (by decide +kernel)⟩
def e155 : PLift (Excluded (lightStep [2,3,1,7,6,8,5,4])) := ⟨verify noneChecked _ (.br [10] 0 1 [15917379,17604291] 0x1fd60b174d35f4134f453b568b936d37d408039f7170d3974d1827f7d525b5f413574916a5377f400039f67fc022e9a5f582 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c65 : PLift (Block (repChunk 65)) := ⟨block_sound (addChecked e134.down (addChecked e142.down (addChecked e143.down (addChecked e144.down (addChecked e145.down (addChecked e146.down (addChecked e147.down (addChecked e140.down (addChecked e148.down (addChecked e149.down (addChecked e150.down (addChecked e151.down (addChecked e152.down (addChecked e153.down (addChecked e154.down (addChecked e155.down (addChecked e141.down (addChecked e135.down (addChecked e136.down (addChecked e137.down (addChecked e133.down (addChecked e138.down (addChecked e139.down noneChecked))))))))))))))))))))))) _ 0x7ba83ad45a6d2f7486da4bad25eea0eb5151b6bdd2083e7eb49000036d45a6ca41e7fba23dd100000d75210fcc87e623f311f9f9b0bad45e6c221e7a0f9fad25e6c2eb5179b094797a6caeb4979b09079fe6c241e78000087cfee84f7427ba13dd09ee84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.done 6,.done 7,.done 8,.done 9,.done 10,.done 11,.done 12,.done 13,.done 14,.done 15,.done 16,.done 17,.br [10] 0 1 [25068099,8453571] 0x1fd60b3f4139972bcd29bb562bbb6137d408039f73f013bf411827f7dd21bb562bd9319425f77f400039f67fc027e825f582 [],.br [10] 0 1 [16433475,17088195] 0x1fd60b3f4139176bc935bd525bbb6137d408039f73f013bf411827f7d525bdd21bd1359425f77f400039f67fc027e825f582 [],.br [10] 0 1 [16433475,17088195] 0x1fd60b3f413897abad62bd529bbb6137d408039f73f013bf411827f7dd21bd931bc9399425f77f400039f67fc027e825f582 [],.done 18,.done 19,.done 20,.done 21,.br [10] 0 1 [24552515,8969155] 0x1e569b3f423956ab6f41367493bb623654981b9673f023bf423a96abb562bc52b95a5677f403674901b9667fc027e84595a6 [],.done 22] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c66 : PLift (Block (repChunk 66)) := ⟨block_sound noneChecked _ 0xadef5a882b7bd69241f3f5a482b7bd6a20adef5a4b4d95d6920adeeda902b7bd68af542faa17d50bea85f7417ba0bdd05ee82f7417ba0bdd05ee82f7417ba0bdd05ee82f7417ba0bdd05ee8202fd817ec0bf605fbf75008f3f5d51ee9021f394e9fdd40a3cb975a7ba4087ce23e7a75610f3edd4843cff7447ba2107e683f351e9b4e4d674693b3f75008f3c0001ee90db4969b4bdd4156aab3697ba42ed2423e7d7526da8a4dadae94f7447ba2107e683f321f990fcca7660000 [.br [] 0 2 [32851075,21928515,12296451] 0x0 [],.br [3,5] 0 1 [28534019,23893187] 0x24abdcdf08e578adbf009df1017b15c962a04c7de95aacde0804abdea78a15b35ddf00dbf0004c7ddb5429be1012af5dde0b3fc025fc1076c57a5e48268f75dc08231f66f4933f80022af4d2b773f80056c775fc00231f75d50a7f8057782 []] (by decide +kernel)⟩
def c67 : PLift (Block (repChunk 67)) := ⟨block_sound noneChecked _ 0xeb51117748bba45edeb4910fe7ad4443f921fc88fe447f223f911fc817ec0bf605fb02fd82e7c0bbfb6a8f54890f9c0bde0b9f02efedaa3d52243e702f7a36cc879f76a421e7faa27d51283f3d554daa948bae05f702fb82e7c0bbe55adf548eba480bde0b9f02efd5aabd522a3e502f7eda908bb64db3db4a7aa27d513aaa5db5210fcc87e605f702fb82e7c0bbf76a8f548a0f9c0bde0b9f02efddaa107ce05efdb526da909b67ea8922ed9176c87e605f7 [.br [10] 0 1 [24814147,8707523] 0x1e26cf3f413926d76f40b6744bbb613605cf6644f3f013bf413624ccc1befb2697c22de2784f7f4036744a7fc027e82589b3 []] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c68 : PLift (Block (repChunk 68)) := ⟨block_sound noneChecked _ 0x2e7c0bbfeea0000072ac40bde0b9f02ef856dc8f9dee8802f7fba82ed29e6c8f74811f9b5553aaa941f9a9757953205f702fb82e7c0bbfeea0000072ac40bde0b9f02ef856dfdd1005eff7505da53cd91ee90bb4a236cd07e683f342edf2a640bee05f705cf8177eed5047ce41f3817bc173e05dfbb5420f9c2b7683cf0add80003dd09ee84f742017dfdd4025dddb517ba436d2425edf750097749b73b68af3626da8bcd89ee880000136e48fe425f5 [.br [10] 0 1 [15917635,17604035] 0x1fd6133f4239d6536e4141b967725177d410039ef3f023bf4236a494c9bd7dd231425ef7f400039ec1b9667fc027e845f584 [],.br [10] 0 1 [16434243,17087427] 0x1fd6233f4439d6a36e4240b9cfbb6437d420039df3f043bf440c5bafdd261425df7f400039dc059df6d5227fc027e885f588 [],.br [] 0 2 [19699395,26553155,32135299,22275331] 0x0 [],.br [] 0 2 [22791427,28650051,21280195,27941507] 0x0 []] (by decide +kernel)⟩
def c69 : PLift (Block (repChunk 69)) := ⟨block_sound noneChecked _ 0x173e05dff75000002956a05ef05cf8177c2b6fee8802f7fba804bb7e6c8f74821f984bd76aa9eb5208fcc47e605f702fb82e7c0bbfaea2d7516ba480bde0b9f02ef956d75d1405ef0addf5a902b762db3f7427ba13dd0805f7f75008f3f6d45ee9022f6956b7dd41d6a426dcfba436d1423e7f36275a93cd89b692f7447ba210fe487f222fa917d4ab6a8db941fca0fe507f3b6a2db4969b4887f243f921fc90fe487f243f9d5528976d0bbbaa951ad9897ac0bf605fb02fd817ec0bf605fb [.br [] 0 4 [24372227,22791427,33359939,30746947,19183301,25844613] 0x0 []] (by decide +kernel)⟩
def c70 : PLift (Block (repChunk 70)) := ⟨block_sound noneChecked _ 0x5cf8177fdd4025d711f3817bc173e05df0adbf5aa3dd1005eff75008f3fcd91ee90000000003555392b9d5548975c0bee05f7 [.br [] 0 4 [24887811,33358917,18131907,19649283,21281475,25329029] 0x0 [],.br [] 0 6 [33358915,28120387,28648771,18131911,20693763,30039175,23327237] 0x0 []] (by decide +kernel)⟩
def c71 : PLift (Block (repChunk 71)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def e156 : PLift (Excluded (expandState (lightStep [2,1,4,3,8,7,6,5]) true 3 6)) := ⟨verify noneChecked _ (.br [5,7] 0 1 [250462275,162682755] 0x24abbb975c1032aee835dd1f1ae19f1584a2dba26d972442fa23a298a812eeceda526f1ac180577476eb827cd60204abbbb69c9012dececa22eb75c10255dd40d5f415dd1259bab96dc10366ea934df5996e69b4dc9269b9a10647f24abfa03714c926feed312df75d084537d76db826d3724059baa03714c166e9ef22aeb6dc102cdd503754514df5 []) (by decide +kernel)⟩
def e157 : PLift (Excluded (expandState (lightStep [2,1,4,3,8,7,6,5]) true 3 15)) := ⟨verify noneChecked _ (.br [5,7] 0 1 [183357507,227694467] 0x242bfa6857f430afe831df1e1ae584b57766dba26dd704427a63a3982810efcede506e1ac580477c76eb8274d622042bfbb79c1010dfcece20e975c90215fd60d57411df1251beb14dcd0346fa9b0df599ee29b5dc10d66ea92edb5342bfa0271ccd06feed710de7dd086437d72db826d7704051bea0271cc146f9ef628e97dc1028df50275c590df5 []) (by decide +kernel)⟩
def e158 : PLift (Excluded (expandState (lightStep [2,1,4,3,8,7,6,5]) true 10 15)) := ⟨verify noneChecked _ (.br [5] 0 2 [228136643,227357891,260077445,83280195,81978179] 0x3d79098a7e61a5e425bf6c14cff10dafe01d4e4a7e8ca4f4e80b0138e7d7e4076bc84f7ec82edf213d7b40b2df806d7f00051bea0251dc142fbef6a8a97fc02d79090255d75ed82 []) (by decide +kernel)⟩
def e159 : PLift (Excluded (expandState (lightStep [2,1,6,7,8,3,4,5]) true 2 8)) := ⟨verify noneChecked _ (.br [1] 0 1 [218005827,100761411] 0x11256f1805fe1495bc7017fa1266cc0fc10290ff75ef400a33bd0256db07ec04093b6a1276c0805fe288ff4095b68e05ffc1fc00290ff4092b7e1fd00100bfc1256f87f800c02ff []) (by decide +kernel)⟩
def e160 : PLift (Excluded (expandState (lightStep [2,1,6,7,8,3,4,5]) true 11 17)) := ⟨verify noneChecked _ (.br [1] 0 1 [201523011,117407747] 0x1d236d5a4cd9c7f8001017f9d236dc8fc10090ff77ef400233bd1256db37ec076fe802d276c0005fe088ff4495b68605ffc9fc00090ff4692b7edfd0097f800d236db7f800002ff []) (by decide +kernel)⟩
def e161 : PLift (Excluded (expandState (lightStep [2,1,6,7,8,3,4,5]) false 2 0)) := ⟨verify noneChecked _ (.br [1] 0 1 [83788099,33652547] 0x124ade292b78c05fe8933660fc10121fee7bd00119de8256db0fd80824eda893b60805fe111fe8256da302ffe1fc00121fe824adf8fe800495be3fc00402ff []) (by decide +kernel)⟩
def e162 : PLift (Excluded (expandState (lightStep [2,1,6,7,8,3,4,5]) false 11 9)) := ⟨verify noneChecked _ (.br [1] 0 1 [67305283,50298883] 0x1a46dbcff000405fe691b6e8fc10121feefbd00119de8256db2fd80ebfa00a93b60005fe111fe8256da302ffe9fc00121fe8a4adfafe80148db6bfc00002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e163 : PLift (Excluded (lightStep [2,1,6,7,8,3,4,5])) := ⟨verify (addChecked e161.down (addChecked e159.down (addChecked e162.down (addChecked e160.down noneChecked)))) _ (.br [1,2,3,4,5,6,7,10,11,12,13,14,15,16] 1 1 [9488067] 0x65e8ac7f08c7e08e7f089fb108fe1117a28d17b400002f7a10517b72e8480000145ed7df801246f1256f505ededb90248df77e00cd6b4cd6b5415bc4d6b73294ae721135adcf710cf710cf61000000bdaa29ee2000000813fc00000817fc013ff7ec000000004ff6d8931266d1276d400ff9ff0024cdb3624cc97b4c97b5454bc497b73684aef01125edcf710cf710cf61000000bdaa29ee2000000813fe3fc40817fc013ff7ec0012be804ff6de82cff00cfe00eff0097b189fe0137a08d17b400002f7a10517b72e8480000145ed9246f1246f1256f00000edb90248de0000080bfd499b149db000bff7f402ff00002ff [.done 0,.done 1,.br [] 0 3 [123214277,122763587,59463427,59139973,69594691,69271237] 0x0 [],.br [] 0 7 [253238731,257239365,208456387,208263747,126314249,130184071,203488971] 0x0 [],.br [] 0 10 [125536265,83726407,77436485,122858115,30294915,29844227,27682183] 0x0 [],.br [] 0 14 [259753997,215782085,211654213,254979203,217428039,95307145,96953095] 0x0 [],.done 2,.done 3,.br [] 0 8 [125536261,121277573,83660997,81629763,79017027,61818115,63398663] 0x0 [],.br [] 0 10 [259688581,211654215,257141251,254979205,217428035,215265987,133120267] 0x0 [],.br [] 0 3 [123214277,118828355,73529923,69271237,25908995,25585541] 0x0 [],.br [] 0 1 [257755459,203488963,92436355] 0x0 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e164 : PLift (Excluded (lightStep [2,1,4,3,8,7,6,5])) := ⟨verify (addChecked e156.down (addChecked e157.down (addChecked e158.down noneChecked))) _ (.br [1,3,10] 0 1 [24806723,8845635] 0x1ba22c459d79b64800003b66277b40bb962b7e40445dd5003ff7b408000035e427bb609455da7fc008b3ace88b204ff30df5c7612000000247f9ef04df70051d71205ff004ff215fd0000028df51157ddf700dfb00bec04013fc80bfd459d064db400000495dc84ff4069ee7ec0545dd000bfc84ff400000a17df3f800455df7f402ff00002ff [.br [5] 0 2 [196940867,161576835,114208899,80925507] 0x12c5d7cb7a021b175c9217fccbd31da7a4334f4c48b2bbf8aa0b01bca44917ff69c949243ff2085fe494ff76de80ed3d21059fa8035958162ebef28abb6f4042c5d7035d51042ff [],.br [5] 0 2 [261952579,226588547,116040323,83280195] 0x1285f78a7a621a17dcd017fccfd11dafa026b175c972dbf0ea0b013ce46817ff6bc849a03ff3005fe684ff72de80ed7d01051fe80259d8142fbef688b97f404285f7025dd1802ff [],.done 0,.done 1,.br [5] 0 2 [162346179,195065731,115314691,80925507] 0x3d3929cb7e01a4e4a5fd6c14cbf30da7e4134fcc3f4cc4fca80b01b8a7f6e40769c94ffac82fd7213f6b40b6df806d3f20059baa03515c162ebef2aaab6fc02d3929035557dad82 [],.done 2]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e165 : PLift (Excluded (lightStep [2,1,6,7,8,4,3,5])) := ⟨verify noneChecked _ (.br [1,6,13,14] 0 1 [23767363,26167043] 0x7df801342f000001752ddd7400247fec9d11352f515adddf000343f000001752d9ff00ecbd02685f77e00cd6b73bc429fe232b84b79c804d5b73214f3b8404d6b67fc037bc02bfe032b84bb3e433294a7788135ad204ff1146f1a575cb612df70053d0dcd0531156f004ff1356ddf7001257dcb6120247fdfb0004afa013fc80bfd4d8b31f82090ff40697e7ec077f4014dcb000bfc4cdb4856ff3f80090ff44d4bf7f402ff00002ff [.br [3] 0 1 [113214467,171998659] 0x11f525cafe0017d4941ead291b42fcafe0134fc300fa92ec2e1a05bb2a0b17d769e8511b52f03ab4bb0b86b61b0d10b43fdafe01b4fc20161faec2a5ab5fc001f52546d0bc1d5a5 [],.br [3] 0 1 [117407747,171998659] 0x11752dcafe0015d4b41aad691b42fdafe0136fc100ba96ecae1204bb3a0917f76de8111b52f02ab5bb2b84b65b0910b43fcafe01b6fc00121feecaa52b5fc001752d46d0bc155ad []]) (by decide +kernel)⟩
def e166 : PLift (Excluded (lightStep [2,1,7,6,8,4,3,5])) := ⟨verify noneChecked _ (.br [4,5,13,14] 0 1 [28649795,22207107] 0x7df801342f1b52d1f525dd7400247fec9d11352f595a5ddf000247f9ff0097f08fde80ecbd02685f77e00ed6973bc431b84b0b86b79c806d5971216f3b8406d6967fc016b494ad6b793e606cd971296a77881b5a5214bf8ff101b5350f4335bd055a565f48cb215bf014bfdef00df7000343f0b437215bfdeb4016a6a052fce56b73fc016d4966fc20a7674a17f75f40b3f800656b71b84b1d8486d4b75fc033f8031a94a7f80195ad []) (by decide +kernel)⟩
def e167 : PLift (Excluded (lightStep [2,1,4,3,6,7,8,5])) := ⟨verify noneChecked _ (.br [1,3,10] 0 1 [23766339,9886019] 0x1b232c4d8d79b688159d7b370b7b40bb172b7e4044dcd5003ff7b40bbb608159d7b37094d4da7fc009b1acc8cb204ff32db51955d24df50247f9ef04df70053d31205ff004ff215fd1157d24df51353ddf700dfb00bec04013fc80bfd4d8d31f881159d04ccf484ff4069ee7ec054dcd000bfc84ff73f801159d3379004d4df7f402ff00002ff []) (by decide +kernel)⟩
def e168 : PLift (Excluded (lightStep [2,1,4,3,6,8,7,5])) := ⟨verify noneChecked _ (.br [1,3,10] 0 1 [16171331,17481027] 0x1a236c5d8942d8d4159d7a374b7b40ba176b7e4045dc95003ff7b408159d7bb60ba37495d49a7fc00bb12c88db204ff36da5c76221556d0247f9ef04df70057d21205ff004ff215fd0a46f1157d1752ddf700dfb00bec04013fc80bfd5d89064d772f8405ccb484ff4069ee7ec055dc9000bfc84ff72f8433f803279405d49f7f402ff00002ff []) (by decide +kernel)⟩
def e169 : PLift (Excluded (lightStep [2,1,4,3,7,6,8,5])) := ⟨verify noneChecked _ (.br [1,3,10] 0 1 [16171331,17481027] 0x1923ac6d854259d74e4a7b370b7b40b917ab7e4046dc55003ff7b408259d76e427937896d45a7fc00db0ac48eb204ff3ad9528df50e44f0247f9ef04df7005bd11205ff004ff215fd1157d1353d1b51ddf700dfb00bec04013fc80bfd6d8506955f2f8804ccf484ff4069ee7ec056dc5000bfc84ff73f80337903179806d45f7f402ff00002ff []) (by decide +kernel)⟩
def e170 : PLift (Excluded (lightStep [2,1,4,3,7,8,6,5])) := ⟨verify noneChecked _ (.br [1,3,10] 0 1 [15130947,18521411] 0x1aa2ac55954259d7ab68ba66a77b40ba96ab7e40455d55003ff7b40b6e424259d7ab6895555a7fc00ab2aca8ab204ff34dd51956dcb6220247f9ef04df70055d51205ff004ff215fd24df51157d1555ddf700dfb00bec04013fc80bfd559531f84054d745955c84ff4069ee7ec0555d5000bfc84ff4917df3f8032f8805555f7f402ff00002ff []) (by decide +kernel)⟩
def e171 : PLift (Excluded (lightStep [2,1,4,3,8,6,7,5])) := ⟨verify noneChecked _ (.br [1,3,10] 0 1 [16171331,17481027] 0x1ba22c459d79374b4e4a7b66277b40bb962b7e40445dd5003ff7b40b5e42756527bb609455da7fc008b3ace88b204ff30df5c56520e44f0247f9ef04df70051d71205ff004ff215fd0a46f2adb51157ddf700dfb00bec04013fc80bfd459d06ccb454db4495dc84ff4069ee7ec0545dd000bfc84ff454db4a96df3f800455df7f402ff00002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c72 : PLift (Block (repChunk 72)) := ⟨block_sound (addChecked e167.down (addChecked e168.down (addChecked e169.down (addChecked e170.down (addChecked e171.down (addChecked e164.down (addChecked e163.down (addChecked e165.down (addChecked e166.down noneChecked))))))))) _ 0x256d55b2a00002ad6800000000ad9536cc91774ab6aa5ad0ade937342b7a4dcd46f2ab6942b7a00000ade800011bca4de50adea37342b7a8dcd2ada93794000000000000000000000000002fe817f40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.br [1] 0 1 [23767363,9819715] 0x80bfccaeb71b91092fb42a96c84ff40a9be7ec077f40145d7000bfc84ff73f800817fc149eca177c4557f7f402ff00002ff [],.br [1] 0 1 [24807747,8779331] 0x80bfcc2fb71f821159701a96c84ff7e9a927ec077f4023d04c00bfc84ff4149ec817ff3f80092f773d8437f402ff00002ff [],.done 6,.done 7,.br [4,6,10] 0 1 [14076227,11184771] 0x1a235c5d8a42d8b76f40ba27572215f785877e4045dca5003ffa365bf230fb76095d4ab7f4027fc00bb14c88d7204ff1546b0946f165790247f9ef20df70057d091556b004ff17569df7001257d0247f16b69dfb0004afa013fdd7e123fc235fc017d4843d0af4bc502f06c291efd7a10352af4bc505d4e75fc036fc032f8134ad507a94d5f84 [],.done 8] (by decide +kernel)⟩
def e172 : PLift (Excluded (expandState (lightStep [2,3,4,1,8,7,6,5]) true 10 2)) := ⟨verify noneChecked _ (.br [3] 0 1 [217563203,101268867] 0x3df5021824ffa7d4083057e870bf50f15da0000037eb414de7060834fbf7c4076fa81251b71dfec049c6bc400000068bf5d9ec041049ffefa8069f5021049fedf502b7d80840afd [.br [5] 0 4 [1202935557,1438127555,650883331,1370371139,818213573,584945795] 0x86cbd511169e426cbd55fc92bb472ea8dac92b8864afd415692404da594136927ef9682f369c1b4f26aadfc82b76f24ae2192ff4844afd21aafd4045a79013696406cbd5ddcb2b37f24acdac92b808b4f206cbd50765e8dbc92b809b6a2844afd [],.br [5] 0 3 [1737578371,1736668933,1971860933,888324931,1906054339,820306629] 0x868bf55136924268bf55fd923b476e88dad9238c60afd41469a4049a7931b2f5486ebb5e379c1b4f668adfd82376f648e3182ff4c40afd31aaf54445a7901269e4068bf5dddb2337f648cdad92388834f2068bf50745f8dbd92380936e2c40afd []]) (by decide +kernel)⟩
def e173 : PLift (Excluded (expandState (lightStep [2,3,4,1,8,7,6,5]) true 10 12)) := ⟨verify noneChecked _ (.br [3] 0 1 [217301315,101530755] 0x3dfd001834fba7f4003017f8703f70f05de0000037ef404def040834fbf7c4076fe80251373dffc009c4bcc000000683f7d9fc001049ffefa8069fd001069f6dfd00b7f800402ff [.br [5] 0 4 [1203197445,1437349059,652054659,1369978307,819123011,817951683,583774467] 0x86c3d711149ec26c3d75fcb2b34726aadacb2b08642ff415492c04d25b413492fef9e80f36bc137724aedfc82b76f2cac2190ffc8442ff21a8fdc04527b013496c06c3d7d3cbaa37f24acdacb2b008a4f606c3d70761e9dbcb2b009a6a68442ff [],.br [5] 0 1 [887415491,1669560067,1905792451] 0x8683f7513492c2683f75fdb23347668adadb230c602ff41449ac04927b31b0f5c86e3b7e37bc1377648edfd82376f6c8c3180ffcc402ff31a8f5c44527b01249ec0683f7d3dba237f648cdadb2308824f60683f70741f9dbdb2300926e6c402ff []]) (by decide +kernel)⟩
def e174 : PLift (Excluded (lightStep [2,3,4,1,8,7,6,5])) := ⟨verify (addChecked e172.down (addChecked e173.down noneChecked)) _ (.br [10] 0 1 [25068611,8453059] 0x1fb6133f4239b65000003b76237b41000000059ef3f023bf421847ec00003db231445ef7f40000000059ee7fc027e845ed84 [.done 0,.br [5] 0 6 [163517507,163124677,196237061,195458563,114143367,81056451,79885125] 0x3f2caccb7e01acb2b1fd6c24cbf30da7e4134fcc3f4ec47dad04de4d544d1bdf796567fac842881fffd32336df806d3f200d87afbcbaa09a37beb2cacb6fc02f2cacb4f8a3dad84 [],.done 1,.br [5] 0 1 [227096003,261248771,82109123] 0x3f6c8c8a7e61adb231bf6c24cff10dafe01dcb2b3f866675ed04decd146c1bdf7b64677ec843801ffdd32b32df806d7f000d07efbdba20d837beb6c8c97fc02f6c8cb5f8235ed84 []]) (by decide +kernel)⟩
def e175 : PLift (Excluded (lightStep [2,3,1,8,7,6,4,5])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1f568b3f413956a800003b76137158b7d4080b9773f013bf41375489827f400003d52994a5777f4000b9767fc027e825d5a2 [.br [4] 0 2 [163384003,195066755,114796547,80402755] 0x3f14b6cb7e01ac52d9fcad14cbf18da7e2134fc63f4ec27d8562fb6a05bc4ad778a5b7f94a22881fff6548bfaa436dbf00da7e201b0faf78b5a6b14b6b6fc02f14b6b4f853d95a2 [],.br [4] 0 1 [227879619,260078467,82497859] 0x3f54a68a7e31ad5299bead14cff08dafe01dc52dbf8a5316d1dbebea05bd4a977aa5377d4a23801fe5b476fbaa4b65bf00dafe001a0fef7ab526b54a697fc02f54a6b5f8135d5a2 []]) (by decide +kernel)⟩
def e176 : PLift (Excluded (lightStep [2,3,4,1,6,7,8,5])) := ⟨verify noneChecked _ (.br [10] 0 1 [24028227,9493443] 0x1fb61337523976a36f423b37137b41000000059ef37123b7523f3233b76236f4214c4ef7f40000000059ee7fc026ea45ed84 [.br [3] 0 1 [217563203,101268867] 0x3df5021824ffa7d4083057e872bb5d8ec44192fd77eb414de7060834fbf7c4076fa81253b31dfec0418afd767b01064bf5d9ac841049ffefa8069f5021049fedf502b7d80840afd [],.br [3] 0 1 [217301315,101530755] 0x3dfd001834fba7f4003017f8723b7d8fc40190fdf7ef404def040834fbf7c4076fe80253333dffc00188fdf67f000643f7d9bc801049ffefa8069fd001069f6dfd00b7f800402ff []]) (by decide +kernel)⟩
def e177 : PLift (Excluded (lightStep [2,3,4,1,7,8,6,5])) := ⟨verify noneChecked _ (.br [10] 0 1 [22975555,10546115] 0x1fb6132f4a35f423ab693a76a37b41000000059ef2f0a3af4a1847efeb2335f4215456f7f40000000059ee7fc025e945ed84 [.br [3] 0 1 [217563203,101268867] 0x3df5021824ffa7d4083057e874bd5d8ec241d2b777eb414de7060834fbf7c4076fa81255b51dfec049d6b44325faecf602d96c441049ffefa8069f5021049fedf502b7d80840afd [],.br [3] 0 1 [217301315,101530755] 0x3dfd001834fba7f4003017f8743d7d8fc201d0b7f7ef404def040834fbf7c4076fe80255353dffc009d4b4c321fbecfe00d97c401049ffefa8069fd001069f6dfd00b7f800402ff []]) (by decide +kernel)⟩
def e178 : PLift (Excluded (lightStep [2,3,4,1,8,6,7,5])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068611,8453059] 0x1fb6133f42393753cb2b3b76237b41000000059ef3f023bf421847efdb233d3331445ef7f40000000059ee7fc027e845ed84 [.br [3] 0 1 [217563203,101268867] 0x3df5021824ffa7d4083057e870bf50f555bbc5acb7eb414de7060834fbf7c4076fa81251b71dfec049c6bc77ab4906abb5d9ec041049ffefa8069f5021049fedf502b7d80840afd [],.br [3] 0 1 [217301315,101530755] 0x3dfd001834fba7f4003017f8703f70f455fbc7ac37ef404def040834fbf7c4076fe80251373dffc009c4bcf7af4806a3b7d9fc001049ffefa8069fd001069f6dfd00b7f800402ff []]) (by decide +kernel)⟩
def e179 : PLift (Excluded (lightStep [2,3,1,6,8,7,4,5])) := ⟨verify noneChecked _ (.br [5,7] 0 1 [30888451,11064771] 0x36bd1caf28d6f20c9e0cddf009ef4017b51c922dc942ecae2816bd1def00cde04ddf0017353c962cc942ebbc085af45d7e223fc435fc017ad043a9574bca02a9d4291df6f413d7a2032b545adc75fc036fc032f820291df4d4a875a8d5f88 []) (by decide +kernel)⟩
def e180 : PLift (Excluded (lightStep [2,3,1,7,8,4,6,5])) := ⟨verify noneChecked _ (.br [4,14] 0 1 [27748867,15258051] 0x7df8012a6d1ab69d9f4017b4902a7d0247fc945612b6d55b89ddf009ff0002a7d06a5d1732b0247ff94a60d6b377e01aba933fc025fc2076d272b89056d645556f5f4133f80062fa71b8532f81056d675fc033f8005556f1d05a7f804aea4 []) (by decide +kernel)⟩
def e181 : PLift (Excluded (lightStep [2,3,4,1,7,6,8,5])) := ⟨verify noneChecked _ (.br [6,7] 0 1 [16171587,25779587] 0x212fb8ff40c5e28d1f30ddf005b313de702215fbf4cac213fb012fbddf00d5f202a3d7def00215fbded04abc5004bece4ecf3fc02179a26fc8317920a4fcc269d4455ef5f4233f80064ecf179235fc033f800249dc455ef1b1327f80193b3 []) (by decide +kernel)⟩
def e182 : PLift (Excluded (lightStep [2,3,1,6,7,8,4,5])) := ⟨verify noneChecked _ (.br [7] 0 4 [32457219,26037891,18340869,15778245,4741059,2775875] 0xcaf673bc83178532b89377c027bd004ed67348973509b3b8804af677bc03378132b89377c004cd6f358933509aef0212bd9 []) (by decide +kernel)⟩
def e183 : PLift (Excluded (lightStep [2,3,4,1,6,8,7,5])) := ⟨verify noneChecked _ (.br [6] 0 2 [30811715,30418883,10546117,26037379,25906435] 0x1d7e423fc835fc02079e347d402c9ac169d4291bf6f423d7a4034aaf278635fc036fc032f840149dc291bf4b5528f2c55f90 []) (by decide +kernel)⟩
def e184 : PLift (Excluded (lightStep [2,3,1,7,6,8,4,5])) := ⟨verify noneChecked _ (.br [7] 0 2 [28134019,24629251,13813059,548803] 0xeaf273bc831b89347c6377c027bd006ed27148d7150db3b8806af277bc031b89377c0357c406cd2f158d3150daaf0a1abc9 []) (by decide +kernel)⟩
def e185 : PLift (Excluded (lightStep [2,3,1,7,8,6,4,5])) := ⟨verify noneChecked _ (.br [10] 0 1 [22456899,11064771] 0x1f568b2f4535f413a56cba76537158b7d4080b9772f053af45375489827f7e529b5f4115a5377f4000b9767fc025e8a5d5a2 []) (by decide +kernel)⟩
def e186 : PLift (Excluded (lightStep [2,3,1,8,4,6,7,5])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1d176b3f413937534d4ab5552b5156b7d4082f8973f013bf4137544b5d42b5552bd13596e4977f4002f8967fc027e82545da []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c73 : PLift (Block (repChunk 73)) := ⟨block_sound (addChecked e182.down (addChecked e179.down (addChecked e184.down (addChecked e180.down (addChecked e185.down (addChecked e186.down (addChecked e175.down (addChecked e176.down (addChecked e183.down (addChecked e181.down (addChecked e177.down (addChecked e178.down (addChecked e174.down noneChecked))))))))))))) _ 0x4e7fad456ea8eb4920f9fad24139feb515baa3ad2483e7eb4973b135d49cec4d74a75a2bbd09de84ef4277a13bd09de84ef5010f3ebd51de9041f3a8e9fbd41aea4a76a77a4107ce43e7e7626ba939d8883cfef4477a2000000000000000000000000000000000000000000000000000000000000000022f6517d2aba9000012f640000aba935d892fa417f20bf905fc82fe417f20bf9 [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.br [10] 0 1 [24027715,9493955] 0x1d966b3f4139b6534d4abd525b5946b7d408279973f013bf411a47af6d44b5d42bd9259665977f400279967fc027e825659a [],.br [10] 0 1 [25068099,8453571] 0x1f564b3f4139b6934d4ab6554b694cb7d4080b9b73f013bf4137544b4556b5552bd52994a5b77f4000b9b67fc027e825d592 [],.br [10] 0 1 [24552003,8969667] 0x1d56ab3f413956ab87673b7613515ab7d4082b9573f013bf413554a9827f797633d52996a5577f4002b9567fc027e82555aa [],.br [10] 0 1 [24027715,9493955] 0x1e96cb3f413896ebab6936554b694cb7d408179373f013bf4137548b6d449827f7c92d9565377f400179367fc027e825a5b2 [],.done 6,.done 7,.done 8,.done 9,.done 10,.done 11,.done 12] (by decide +kernel)⟩
def e187 : PLift (Excluded (expandState (lightStep [2,4,3,1,8,7,6,5]) true 10 11)) := ⟨verify noneChecked _ (.br [3] 0 1 [217432259,101399811] 0x3dfd00182cfda7f4003017f8703f70f05de0000037ef4045eb059bee081059fb6fe802d1772dffc00bc5bc8000000683f7d9fc003059f82093fe9fd001059fadfd00b7f800402ff [.br [5] 0 4 [1605899587,1605121091,1236752003,1235449731,652185605,817951685] 0x86c3d713159e826c3d75dca2b7472aa9d8ca2b48642ff43559280cd65a433592bef9e80f16ac174f26aa06b1f4f6728ad2190ffc8442ff21a8fdc0c567a033596806c3d703b3f4b4f2ea8d8ca2b418acf406c3d70761e9d9ca2b419aea48442ff [],.br [5] 0 2 [2139632965,1771525763,1770223491,821085123,820306627] 0x8683f753359282683f75dda237476a89d8da234c602ff43459a80c967a31b0f5c86e3b7e17ac174f668a06a1fcf67688d3180ffcc402ff31a8f5c4c567a03259e80683f703a3fcb4f6e88d8da234982cf40683f70741f9d9da234192ee4c402ff []]) (by decide +kernel)⟩
def e188 : PLift (Excluded (lightStep [2,4,3,1,8,7,6,5])) := ⟨verify (addChecked e187.down noneChecked) _ (.br [10] 0 1 [25068611,8453059] 0x1fa6173f4239a65400003b76237a4177d410000033f023bf421857e800003da235455eb7f4037c414059ee7fc027e845e985 [.br [5] 0 2 [162215235,196368003,114274307,80794563] 0x3f28adcb7e01aca2b5fd4c2ccbf30da7e4134fcc3f4ec47da905de4d55bcaaa779456ffa8852881fffd22376df806d3f200d87ae1b3f4b797546b28adb6fc02f28adb4f8a3da985 [],.done 0,.br [5] 0 1 [227488835,261117827,81847235] 0x3f688d8a7e61ada235bf4c2ccff10dafe01dca2b7f8466f5e905decd15bdaa277b446f7e8853801ffdd22b72df806d7f000d07ee1a3fcb7b7446b688d97fc02f688db5f8235e985 []]) (by decide +kernel)⟩
def e189 : PLift (Excluded (lightStep [2,4,3,1,7,6,8,5])) := ⟨verify noneChecked _ (.br [6,7] 0 1 [16040643,25910531] 0x216fa8ff40c5e28d1f30ddf005b712de505deb01f48ad217fa016faddf00d5f202a3d7deb01def00de905abc5005be8e5ecb3fc02179a26fc8317920a5fc8269d4259db5f4233f80065ecb179235fc033f8035d424249df1a1367f80197b2 []) (by decide +kernel)⟩
def e190 : PLift (Excluded (lightStep [2,4,3,1,7,8,6,5])) := ⟨verify noneChecked _ (.br [10,11] 0 1 [22975555,10546115] 0x204ff1565609676eaba10247fdeb0101e7a15756004ffdeb01faa8909676eaba10167e9ff004127bdfb002acac013fdfa6172f4a35f423aa697a76a37a4177d4132f0a3af4a1857ebea2375f4215556b7f4037c414059ee7fc025e945e985 []) (by decide +kernel)⟩
def e191 : PLift (Excluded (lightStep [2,4,3,1,8,6,7,5])) := ⟨verify noneChecked _ (.br [10,11] 0 1 [25068611,8453059] 0x204ff11676e4bd1d2b510247fdeb0101e7a11776004ffdeb010a46ff4ac9eeb810167e9ff004127bdfb0022cec013fdfa6173f42392757ca2b7b76237a4177d4133f023bf421857ebda237d2335455eb7f4037c414059ee7fc027e845e985 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c74 : PLift (Block (repChunk 74)) := ⟨block_sound (addChecked e189.down (addChecked e190.down (addChecked e191.down (addChecked e188.down noneChecked)))) _ 0xef5010f3ebd51de9041f3a8e9fbd41aaa5a56af7a4107ce43e7e562eaa97958a83cfef4400000000000000000000002b7a00000adef5a4917d2aba90ade92f642b7bd69242f592fa42b7a45db0adea56b7ad1405fb02fd817ec0bf605fb09cff7a43bd41aea821f3ebaa0273f5e94e7646baa3bd11de88ef5010f3f9d91de90b74a53b5107e683f3ab555ba92dd294ed409cff7a43bd400000cb5969ac8273f56aae76422f37bd11de88ef506ba939d91de9045f2eba5107e7aea421f990fcedd29ae94 [.br [10] 0 1 [15132739,18388931] 0x1fb6432d4ab5d44b6f4836554b7b4436d488059bf2d0abad4abf32c1565977f4036d48b5d44b6f480059be7fc025a955ed90 [],.br [10] 0 1 [18390723,15130947] 0x1fb60b3f4139b62b6d48b6554b7b40817934059f73f013bf4137548b6d448c1befdb219445f77f400179367fc027e825ed82 [],.br [6] 0 1 [30418883,10546115,26168323] 0x1d7e423fc835fc02079e347d402d9a8169d4159db6f423d7a4035aab278635fc036fc032f8436d424149df4a5568f2c55f90 [],.done 0,.done 1,.done 2,.done 3] (by decide +kernel)⟩
def c75 : PLift (Block (repChunk 75)) := ⟨block_sound noneChecked _ 0x77a0bbd05de82ef4177a0bbd05de82ef4177a0bbd0415bbef41056efbd0405fb02fd817ec0bf6179e02eff7a808bafcad102f785e780bbe25b7e94cf7a200bdfdea021e7f2b27bd2085eb52d5a0fcf5553cac922eb817dc0bee179e02eff7a80979bcad102f785e780bbe25b7e94cf7a200bdfdea022edf2b27bd208fe222f5eaa9507e7cac921f9817dc0bee179e02eff3b0b5d45ae9202f785e780bbfcec247e320f9c0bde25bbd751096efa51bde84ef4277a13bd0805f7 [] (by decide +kernel)⟩
def c76 : PLift (Block (repChunk 76)) := ⟨block_sound noneChecked _ 0xed508177c273e0bcf0ad7817bfb54205dfb75276a442b6e05ef09cfa374d2b5685dbed4482f9d07e683f30adbeaaa40bee05f7ed508177c273e0bcf0ad7817bfb54205dfb752056dc273e8bcb4ad5f6a2507e683f30adba176c0bee05f7ed508177f9d85da91d749017bfb54205dfe7616ba2b9d85aea2e76176a242b77a6a60add817dc273fd6a212de956b507cfd69209cff5a884b7b9a8b12dea0f3c4b7a55b5ed42f6a17b50a0bf3 [] (by decide +kernel)⟩
def c77 : PLift (Block (repChunk 77)) := ⟨block_sound noneChecked _ 0xad528177c273e0bcf0ad7817bf9d8805dfe762056dc273fd6a412dda1f9bbd09de840adbf7a100bee05f712d78177fbd41aea2d749017bc573605df12dbeaa57bd1005efef506ba88ab6a87e60adde9a982b77d69402fb84e7fbd21dea022ee917b74d64139feb5273b23ad29de88ef4477a808bbbcec8ef48000010fe5aaa522fa917d417e60bf341fca0fe75d2483f9cb596ba8887f243f921fc90fe487f243f90addeaa942b764be942f6eaa540bf605fb02fd817ec0bf605fb [.br [] 0 1 [27683971,17349571,5330755] 0x0 []] (by decide +kernel)⟩
def c78 : PLift (Block (repChunk 78)) := ⟨block_sound noneChecked _ 0xe7640177c273e0bcf0ad7817bc4b5e05dfef50000002b6e05ef09cff7a43bd400000000002f9f15b39a990adbeaaa40bee05f7 [.br [] 0 2 [29164867,22325955,23327235,25845123] 0x0 [],.br [] 0 2 [18388931,17609667,29523077,3492675,2191171] 0x0 [],.br [] 0 6 [23585283,24364549,33359941,27864387,13545603,10391941] 0x0 []] (by decide +kernel)⟩
def c79 : PLift (Block (repChunk 79)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def e192 : PLift (Excluded (expandState (lightStep [2,1,5,4,3,8,7,6]) true 5 0)) := ⟨verify noneChecked _ (.br [1] 0 2 [190555203,213751811,82232131] 0x11237dc3fa00148df43017ffedc820b46ba0515bc311fe84327bc9ec2107ec04093b6a1276c0805fe188ff4142f781237d0c0bfe184ff4092b7e9fd00a7f4001237d87f800402ff []) (by decide +kernel)⟩
def e193 : PLift (Excluded (expandState (lightStep [2,1,5,4,3,8,7,6]) true 5 3)) := ⟨verify noneChecked _ (.br [4] 0 1 [217810947,100957123] 0x113579125ada14d5e430a7d9315fd2b5a9a1151ecb16f6a93565027ad284f58421b3c8615fb0829f618d7e7ebb80013579025adbfb5e0030afde9eb0404b5b41357910d5e4414fb []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e194 : PLift (Excluded (lightStep [2,1,5,4,3,8,7,6])) := ⟨verify (addChecked e192.down (addChecked e193.down noneChecked)) _ (.br [1,5] 0 1 [15647043,9680387] 0xcff00cff005a54d00000625ed000009f7101257dedd82cfe00eff0000000d7f001257d00000edf80000009fe000000080bfd499b068d74515bc88ff40c9ef3d8427ec077f40149db000bfc88ff4a17bc817fc84ff4495bf7f402ff00002ff [.br [1] 0 2 [125272579,77184067,15647043] 0x39fc0187f000c05fe893360b46ba0a2b78c47fa2193de9ec210fd80824eda893b60805fe311fe850bdfa7f000c0bfe309fe824adf8fe8053f8023fc00402ff [],.done 0,.done 1,.br [6] 0 1 [180330499,104886211] 0x3d3f4012cadba4fd01b9fe048bf6003ca5a879434b32f680f42bf36e204a97f769ca8f73ec0fd7e000595b769fa011657d05ab5a0390bc162d7ef1ad20595b6d3f400394b753fc0 [],.br [4] 0 1 [150702595,101480899] 0x11257d324afa1495f43027f91347b3b5a921111fcf16f4a13565025ada84b5942133e8605ff0809fe1897f485a3d81257d025adbdb5e10302ffe9fb0024b5a41257d1095f4404ff [],.br [6] 0 1 [245342211,106975171] 0x3d7f0053ca1ba5fc01f9fc048ff20034adbd4fd00f12f680b46be3ee204311ff6bc88ff3e80edfe002595b76bf8010c47f052bda0291bc142f7ef5a922495b6d7f000295b7d3f80 []]) (by decide +kernel)⟩
def e195 : PLift (Excluded (lightStep [2,1,5,4,3,7,8,6])) := ⟨verify noneChecked _ (.br [1,6,15] 0 1 [14534723,8578883] 0x1efe032fd00794b400003a3f1235948111ffa770b2f901496b76fc027fc00111ff2b90ba7f023694a5fa05bf803a5adcff0097f201656d0b46bd77101257d0a66dcfe001a5ad1656dd7f001257d295ed0a46fc5a529fe00696b480bfd598b31f88088ff40c9ef2d9427ec077f40159cb000bfc88ff72f900817fc84ff4594bf7f402ff00002ff [.br [6] 0 4 [260059079,189982343,190571523,61614531,235751747,36195779,35998533] 0x19e52d154bda3794b45d2d6ecff009afe402794b4152f688b46bdaee202495f755cc8ecfe00ddfe003595b76bf8009257d052bda2291bf67f00645a520a97b49e52db3fc009a5ad []]) (by decide +kernel)⟩
def e196 : PLift (Excluded (lightStep [2,1,4,5,3,7,8,6])) := ⟨verify noneChecked _ (.br [1,10,12] 0 1 [15385923,18004803] 0x1f5e232dd435dc43a5f2375c205f494000032d943add401b19f5dc41594d77dc005f4967fc03a4f625ba85d788690db16e250ae65e95cadd50aded02df90116f25400ffdd50a0ae65e95cacb053ded0256d269ff002dc4b2436c80bfd5b8931f8805acd48afd45d4ae7ec055bc9000bfc8afd73f8032f900817fc594bc5b49f7f402ff00002ff [.br [1] 0 2 [152484675,145151811,189001219,185334787,85113667,82494787] 0x102a773054ee10a9dc1017fad6e24d8fc41befa00315fa8213fd0054ef37ec076fe802d6f240005fe18afd767f006cbe400c17fa084ff46b693edfd0035ac9402a77b7f800002ff []]) (by decide +kernel)⟩
def e197 : PLift (Excluded (lightStep [2,1,4,5,3,8,7,6])) := ⟨verify noneChecked _ (.br [1,10,12] 0 1 [13296963,20093763] 0x1f5e233dc4395ea3ade4375c204f594000033d843bdc41897d42b19d495d77dc004f5967fc03b4e627b885d7886d09b12e65e55aaeb991dd50aded02df90112f65400ffdd50ad7911ed58acf013ded0252d669ff0025ccb3426c80bfd4b9906ad54515bc8afd44d5ae7ec054bd9000bfc8afd4a17bf3f800817fc495bc4b59f7f402ff00002ff [.br [1] 0 4 [159287619,152484679,186899973,189001221,81971011,76215623] 0x102a773054ee10a9dc1017fad2e640705bfbefa00315fa8213fd0054ef37ec076fe802d2f640005fe18afd4542f7ecfe000c17fa084ff4696b3edfd0034ad9402a77b7f800002ff []]) (by decide +kernel)⟩
def e198 : PLift (Excluded (lightStep [2,1,4,3,7,8,5,6])) := ⟨verify noneChecked _ (.br [5,7] 0 1 [28644675,23777923] 0x355d5cdf20695b5dbf009df4017555e97a85351ddb909cde20155d5ddf00dbf00cd62245437245f7caa2a9be4055754e57573fc025fc4075555bd614555d75dc21111bfae6273f80065754555d75fc00a37d65bcc33f8031a8aa7f80195d5 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c80 : PLift (Block (repChunk 80)) := ⟨block_sound (addChecked e198.down (addChecked e196.down (addChecked e197.down (addChecked e195.down (addChecked e194.down noneChecked))))) _ 0xa5b50000296b44b7a55ad12dea57544b7a000012dea5754ab6a25bd0000096f54b5a000000000b6742bba4d9d4aeaa37942bda2d9d0aee956d53b928de50af6936751b9a000046e680000000000000afa857d40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd [.done 0,.done 1,.done 2,.br [1] 0 1 [13493315,20093763] 0x80bfcc2f771f84052d745ad544d56fe5b227ec077f4023d08c00bfc189dc817ff3f8005157c4957f3d8837f402ff00002ff [],.done 3,.done 4,.br [1,5] 0 1 [13558083,11769347] 0x204ff8ff101ad550447fcd60a0bc53df7005256d0267d205ff004ffcd60ad77081257ddf7000ac57dfb0004afa013fc80bfd499b0e2b5c3295c88ff40c9ecc2bbe7ec077f40149db000bfc5ad571d8633f8033d840495bf7f402ff00002ff [],.br [1,5] 0 1 [15647043,9680387] 0x204ff8ff101a5750447f0647b0743bdf7005256d0267d205ff004ff0647bdf7001257d0447f0743bdfb0004afa013fc80bfd499b31f823efa0088ff7e3b101696e7ec077f40149db000bfc189ec149ef3f800515bc495bf7f402ff00002ff [],.br [] 0 2 [12969539,29102531,19127811,5908867] 0x0 []] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e199 : PLift (Excluded (lightStep [2,3,1,5,4,8,7,6])) := ⟨verify noneChecked _ (.br [1,2,3,4] 0 1 [33358147,17299459] 0x20afd31be9c6e2404a7d9df08def0053b61df301ce41620bfd00afd22bf929be912b79df502bdc0802bf64a9b44a9b797e8152da777c014ed8582fe44b5b67f4104adb40000377c002a9b7b7e03b5648953680000202ff52a691a35bfbe80223fb032779f70212f6adfd0052b69002ff223fb97712cfe00dfd00bfc0000bfc813fc4a9ac6956c111ff358504d5af7dc027ec044bda44adac013ff35850a37b4495ef7ec009535804ff [.br [1,4] 0 1 [49201731,102054211] 0x1def00c7bc0031be90c6fa746e241129f61df0804eda513b6100b9eb4e416182ff411be908afe429be904ade75ef00084fef4e416af78057b810237d2496b68a5ada3027f8254d60d2ad8888ffa6b0a026ad78fb80225ed0097b48256d62027fe9ac29bab4a024af6096b68256d78fd8004b5b4254d6404ff [],.br [1,4] 0 1 [116310595,236271939] 0x6bde00246fa70f7800b1be91637d391b8902253ec1df080276d284ed840173d64e4161c17fa046fa4515fc8a9be90256f397bc00509fde4e416046fa65ef0000ade491be9225ada3013fc296b68e04ff0254d606956c2223fe4d614026ad787dc01097b4012f690256d61013ff26b0a6f5694024af604b5b4095b5e1fb001013fc12d6d04a9acc04ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e200 : PLift (Excluded (lightStep [2,3,4,5,1,8,7,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [25069635,8452035] 0x1f76233f443976a3af643774200000000000099df3f043bf441887dfd7261485df7f4000000000000099de7fc027e885dd88 [.br [1] 0 1 [183289155,101923587] 0x102e75cbee0010b9d41067e830dedfcab500131f7eea84103677cbee0137cc0c0173a820dfd0019fa08b7d7faa4c012d75fbea0040d9df6fb806df302b7dc0002e7500b5d400cfd [],.br [4] 0 1 [217038915,101792643] 0x3ded041844ffa7b4103097d8713eb0f25b7beba126e78604327bfbca044099ff6f682253363dfdc089ccb8c349f5ecee040844fff7b4008133fe9ed041089feded04b7b810412fb [],.br [11] 0 1 [183289155,102054531] 0x102677cbe6021099dc1027f8305effca3520111ffee884903e75dbe6020099dc102ff8004ff044beffd4264092bbfdf101207ceb97cc066ff806dfb00b7cc04026770095dc004ff [],.br [4] 0 1 [216515139,102316419] 0x3dfd001864f7a7f4003017f8703ef0f05bfbefa026ef8404327bfbca0440d9ef6fe80252367dffc009c8b9c341f7ecfe000844fff7b40081b3de9fd0010c9eedfd00b7f800402ff []]) (by decide +kernel)⟩
def e201 : PLift (Excluded (lightStep [2,3,5,4,1,8,7,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [25069635,8452035] 0x1f562b3f443956abaf6437542b7b420000000b9d73f043bf4418a7d7d52694a5d77f40379428000000b9d67fc027e885d58a [.br [1,4] 0 1 [192710979,210235971] 0x6bfa003089ff0fe800e02ff1e07de3e0b7f3df404dd70a8bde1010a9f48133fe5fd004a56cb9ff801395728e83efc9fc0010a9f42113fe1fd001089fe5fd0097f800c02ff205cea30a9dc2173a8a04ff160bdff956a04223ffdd5081874e797dc012173a002e75140bfe2013fc116faff5498025aeb97dc002153be5fb0010a9dc02e7500b5d4804ff [],.br [4] 0 1 [216777027,102054531] 0x3dfd001854fba7f4003017f8703ef0f05bfbefa022eb854def080854fbf7c4076fe802d2b65dffc00bcab94341f7ecfe001854fa1089ffefa8069fd0010a9f6dfd00b7f800402ff []]) (by decide +kernel)⟩
def e202 : PLift (Excluded (lightStep [2,3,4,1,8,7,5,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068611,8453059] 0x1eb6933f4238b6d3af623635937b410000001596f3f023bf4236b491847efcb2b15456f7f400000001596e7fc027e845ada4 [.br [3] 0 1 [215470147,103361923] 0x3df50218a4bfa7d4083057e870bf50f15dbbeda0b7cb514de70608b4bbf7c4076fa81255b51dfec05be5a8938d78868bf5d9ec0411497fefa8069f50211497edf502b7d80840afd [],.br [3] 0 1 [215208259,103623811] 0x3dfd0018b4bba7f4003017f8703f70f05dfbefa037cf504def0408b4bbf7c4076fe80255353dffc01be7a81389798683f7d9fc0011497fefa8069fd00116976dfd00b7f800402ff []]) (by decide +kernel)⟩
def e203 : PLift (Excluded (lightStep [2,3,1,5,4,7,8,6])) := ⟨verify noneChecked _ (.br [1,4,6,13] 0 1 [14076483,27601219] 0x7cf88caf50d6f10e8fc8dcf0817b291752be8dd4cae50eaf5007a6556b319ff0003277e85da95ea173e20eaea73fc025fc807aca45ada44ade42b9abd525b3f8006aea45ada75fc002a9b73f8031515a7f801aba920afd35ba91ab5904a7d9df0857b21df301ca45620bfd00afd22bf916b39def00213fbdf502bdc0802bf4813fc5a8ac2a9ac111ff259537dc027ec045bca45acac013fc897ec594ec5b4b45acaf7ec00b515804ff []) (by decide +kernel)⟩
def e204 : PLift (Excluded (lightStep [2,3,4,1,7,8,5,6])) := ⟨verify noneChecked _ (.br [5,7] 0 1 [28710467,23712131] 0x353d3cdf20c5e28dbf009df4017353ca62a16557cac2ccde20153d3ddf00dbf0016357cae2816557cac2cb7c1054f4dafa233fc025fc4074d4f2792054dcf198a8515df5f4233f80064f4c54dcf5fc033f8031b8a0515df1b0b27f804be88 []) (by decide +kernel)⟩
def e205 : PLift (Excluded (lightStep [2,3,4,1,8,5,7,6])) := ⟨verify noneChecked _ (.br [7] 0 4 [23971973,13685699,28136579,10934851,26952963,5396291,1199939] 0xacb2f37c425fd036fc013c82c1c96f51cc81917f6b493378402cb2f6fc0377c0357c801897f53cc01917f534d2af140b2cb []) (by decide +kernel)⟩
def e206 : PLift (Excluded (lightStep [2,3,1,7,8,4,5,6])) := ⟨verify noneChecked _ (.br [4] 0 1 [27278275,30368259,9492931] 0x1afa133fc025fc2072da7279131b85052de4515ef5f4133f80062fa72f8131b85052de75fc033f800515ef1d05a7f804be84 []) (by decide +kernel)⟩
def e207 : PLift (Excluded (lightStep [2,3,1,7,8,5,4,6])) := ⟨verify noneChecked _ (.br [4] 0 1 [27278275,31277699,8583491] 0x1afa133fc025fc207aca7178532b91052de4515ef5f4133f8006aea72f81052de45ace75fc033f800515ef1515a7f804be84 []) (by decide +kernel)⟩
def e208 : PLift (Excluded (lightStep [2,3,1,8,4,5,7,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [22979139,10542531] 0x1d56ab3f413976934d52b554ab936b37d4082b9573f013bf413a76935d42b936b3d52996a5577f4002b9567fc027e82555aa []) (by decide +kernel)⟩
def e209 : PLift (Excluded (lightStep [2,3,1,8,4,7,5,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [24027715,9493955] 0x1c96eb3f4138b6d3cd25b6554b5946b7d408379173f013bf4136d44bab6535d42bc92d9765177f400379167fc027e82525ba []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c81 : PLift (Block (repChunk 81)) := ⟨block_sound (addChecked e203.down (addChecked e199.down (addChecked e206.down (addChecked e207.down (addChecked e208.down (addChecked e209.down (addChecked e204.down (addChecked e205.down (addChecked e202.down (addChecked e200.down (addChecked e201.down noneChecked))))))))))) _ 0x15ceefa437d4093cbcb6926f14573b86e6cf6269a6b7d11be88df5020f3f2d95be9000006ba9127a653b3d74a04fcc473fbe90df5057aa107cf5ea811cfeba933d91ae94df446fa237d4083cfcf646fa400000000000000000127a613f3000000000000000000000000000000000055d4a2f6517d2cbb115dca6f2457729bc900000000017f20bf905fc82fe417f20bf9 [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.br [10] 0 1 [25068099,8453571] 0x1d56ab3f413956abcd29b554ab936b37d4082b9573f013bf4136d48b97633594abd52996a5577f4002b9567fc027e82555aa [],.br [10] 0 1 [25068099,8453571] 0x1ed68b3f41397653495ab415eb6958b7d408139773f013bf4136d48b6954b5552bd5299525777f400139767fc027e825b5a2 [],.br [10] 0 1 [25068099,8453571] 0x1ed64b3f4138d66baf6136554bab6537d408139b73f013bf4136d44bab651827f7cd259525b77f400139b67fc027e825b592 [],.br [10] 0 1 [25068099,8453571] 0x1e574b3f4138576baf6136554b7158b7d4081b8b73f013bf413a7653695498a6f7c53595a4b77f4001b8b67fc027e82595d2 [],.done 6,.done 7,.done 8,.done 9,.done 10] (by decide +kernel)⟩
def e210 : PLift (Excluded (lightStep [2,4,3,5,1,8,7,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [25069635,8452035] 0x1f76233f443976a3af64377420000000f9c4099df3f043bf441887dfd7261485df7f40000000099dc0d9ce7fc027e885dd88 [.br [4] 0 1 [217038915,101792643] 0x3de9051844ffa7a41430b7d0717ea0f2db5beaa166e58684367a0854f7f7a4076f482a53762dfd40a9cdb8834bf56cea050844fe10b9ebef68069e9051089fede905b7a814416fa [],.br [4] 0 1 [216384195,102447363] 0x3dfd00186cf5a7f4003017f8703ef0f05bfbefa026ef8404367a0854f7f7a4076fe80252367dffc009c8b9c341f7ecfe000844fe10b9ebef68069fd0010d9eadfd00b7f800402ff []]) (by decide +kernel)⟩
def e211 : PLift (Excluded (lightStep [2,4,3,1,7,8,5,6])) := ⟨verify noneChecked _ (.br [5,14] 0 1 [24104963,27277251] 0x37792cdf20c5e28d9f401775216b5316557c886dcde20177929ff00ddf00d9f401635716557c8e68c886db3c905de49afa233fc025fc4075d4855dc852dcc515df5f4233f80065f4b2f82055dcb5fc033f8035d4271b8a31a0b67f804be88 []) (by decide +kernel)⟩
def e212 : PLift (Excluded (lightStep [2,4,3,1,8,7,5,6])) := ⟨verify noneChecked _ (.br [10,11] 0 1 [25068611,8453059] 0x204ff15656e2bb10447f0645fdeb0105e5a15756004ffdab21deb01f2aa9eaba10565e9ff004525bdfb002acac013fdea6973f4238a6d7af623625977a4177d4133f023bf4236a495857ebca2b55556b7f4037c4141596e7fc027e845a9a5 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c82 : PLift (Block (repChunk 82)) := ⟨block_sound (addChecked e211.down (addChecked e212.down (addChecked e210.down noneChecked))) _ 0x473fbe90df5057aa107cf5ea811cfeaa973d91aa95df446fa237d4083cfcf640000000000000000005fc82bba15dddb51057b517d215ed0aee85774977215eddb45057b427f213f909fc84fe427f205fb02fd817ec0bf605fbcf6404f3c473e13cfdf446fa20a72fbe90df5057a935d5013e711cfefa437d400000975a04f9d07e683f349e9d5aaa5d695ea4db5104f3c473e13cfcb696da4b6d45b6a2cf626da4b1d9813e711cfeba926d4c0000db4504f9f7d09be84df426fa137d09be84 [.br [10] 0 1 [15648835,17872835] 0x1f76433f4838d69baf683774435355355548099bf3f083bf483c52d9485bf7f40353553d52cb57540099be7fc027e905dd90 [],.br [10] 0 1 [13559875,19961795] 0x1f76431d49b5f4838d69b77443d32d35d488099bf1d09b9d49be72c16a5a77f403d32d35d48b5f480099be7fc023a935dd90 [],.done 0,.br [7] 0 6 [24102919,13685701,28005637,10803907,27214851,5527235,1068997] 0xadb2b37c425fd036fc013d8281d96b69c881917f6a497378402db2b6fc0377c0357c801897f6ac8753cc3524d6af140b6ca [],.done 1,.done 2] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c83 : PLift (Block (repChunk 83)) := ⟨block_sound noneChecked _ 0x12de800004b7b5aa5d75124f644b7a53b912deeba28a772a5b509fc84fe427f213f902fd817ec0bf605fb17c70177c473e17ce12d7817bc8b5e05dfdf5022f344b6e05ef11cfefa437d4085db42f585f9b5553aaa912dba5f480bee05f717c70177c473e17ce12d7817bc973a05df2adae8a6c4b6e05ef11cfeba888b77ae92d94685f9b7d09be8412dbefa100bee05f722d78177f7d4085d741f3817bf3d8805df22dbeca677d1005efdf5020f3f259a000012dd800004b7605f7 [.br [] 0 1 [25851523,17874371,6638403] 0x0 [],.br [10,11,12] 0 1 [25069635,8452035] 0x82bdc4a9af95e90129df75c100f9c84adac02bdc8b7cfd5a504b5cd099eb7dc000f9ca7fc037d42016b980af7204ff12e6ae53a50447fdd305deb0112f6a004ffdd305f5295ed38502e7a9ff00deb0142a73dfb0025cd4013fdf46373f443946b7af643744377a4273f043bf4418b7cbd42754b5cb7f4037c4277a4240b9ce7fc027e885d18d [],.br [10] 0 1 [15647043,17874627] 0x1f760b3f4139762b6b50b774081d8b769548099f73f013bf413a6654159b4c1befd7219485f77f4037350a7fc027e825dd82 []] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e213 : PLift (Excluded (lightStep [2,5,4,3,1,8,7,6])) := ⟨verify noneChecked _ (.br [10] 0 1 [25069635,8452035] 0x1f66273f443966a7af643764240d9d77d420000033f043bf441897dbd6265495db7f401091fb7a424099de7fc027e885d989 [.br [4] 0 1 [216907971,101923587] 0x3dfd00184cfda7f4003017f8703ef0f05bfbefa022ed848000009bee101099fb6fe802d2766dffc00bc9b98341f7ecfe00184cfc0000002113fe9fd001099fadfd00b7f800402ff [.br [3] 0 1 [1727759363,805600707] 0x8c367c130b9d82c367c0f0d1f10c3e70d47bc082a14fd0ac57b4878adf0a151f7c5d309530d9c80c3e740f0d1f3e5e9010a857f42814fdd172c0c868befd1b2e0c0c367c030b9d8842a7fd17ac08185cec0c367ca2f7810b0d1f3dbec002814fd [],.br [3] 0 1 [1190888707,806124739] 0x8c267e33099f82c267e0f091f90c2e72d47fc002a04ff0ac17bcc78add0a111ff85d30b430d9c80c2e760f091f888367d0a817fc2804ffd176c04c68bedd1b6e040c267e030b9d8c42a7dd17ec00985ce80c267ea2ff800b091f9106afa2804ff []]]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c84 : PLift (Block (repChunk 84)) := ⟨block_sound (addChecked e213.down noneChecked) _ 0x13cf0177c8b6e0bcfdf44017bc4f3c05dfdf5025f2b6d5005efdb546fa437d4085dbd55482f9f359283f326cba5f480bee05f713cf0177ca73a0bcfc569817bc4f3c05dfcf616aa54ab6a05ef22ddeda908b77aa952ada82f9f7d09be84df426fa100bee05f713cf0177f7d4085d7cd68817bc4f3c05df22dbefa237d4083cfcd64800036d488bd325d9817dc6f3815dddf50257572da415ed1bce05774ab6bbe88df5020f3f1596000016dca5f485b720bf3 [.br [10,11] 0 1 [25069635,8452035] 0x204ff1266ee5ba10447fddb010367603e741276e004ffddb01f5a91edb810267e03e749ff0043275dfb0024cdc013fdf262f3f443926afaf6437242f7b4237942b3f043bf4418d7d3d226d4d5d37f4037942b7a4240d9d67fc027e885c98b [],.done 0] (by decide +kernel)⟩
def c85 : PLift (Block (repChunk 85)) := ⟨block_sound noneChecked _ 0x1baa102efe7b08179e55ad02f7eea840bbf9ec2cb656aa942bb79ec216d9896ef1d8c13f302fbeea840bbe239fdd48896bc0bdfbaa102efe5b284b6e239fd751156d7751215db0aed84fcc0bee45bd09e788e7c279f96d2db490ae6f6d4445bd2ada88e7d2baa45bd4aeaeea17750a2bb305f9efa0b7d05be82df416fa0b7d0425bbdf41096ef7d0435b3df410b66c2bb7be82df416fa080bf605fb02fd817ec0bf605fb [] (by decide +kernel)⟩
def c86 : PLift (Block (repChunk 86)) := ⟨block_sound noneChecked _ 0xdd508177f55520bcf09f3817bf754205df11cfeea4427ce05ef15cb84f3c473e13cf15d382f9c4b6e35a716cb8575c0bee05f7 [] (by decide +kernel)⟩
def c87 : PLift (Block (repChunk 87)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e214 : PLift (Excluded (lightStep [2,1,6,5,4,3,8,7])) := ⟨verify noneChecked _ (.br [1,7] 0 1 [14598467,10608195] 0x345dd8ff40d7f005c51d0e45b00000cb622245fddbd028fe40145ddd7f00245fd000002a5dddbf00cba2218aba5177480bfd519706157c90ff4189ec000033d8827ec077f40151d7000bff3f800817fc0000088ff45157f7f402ff00002ff [.br [3] 0 4 [200148293,105930179,112632963,151649413,68255043,83330051] 0x1233f5cbda0218cfd419bea0337d4d8989736b4376e684cdcd0df9cc404857ff664159213ff026fa80adf508a9be9215ffdbda03b73424119faecc82bb7b404233f5b7302c137d4 [],.br [3] 0 1 [266732867,102267331,218233987] 0x1223fd8b9a1a188ff4193ee0327dcd8b88736f4176ee809a33f52477da6817ff66c119a03ff024fb80a9f70ca1be9a05ffcbda03b77404111feecd82397f404223fdb7700c127dc [],.br [3] 0 2 [195567043,156165251,102069571,83069955] 0x12b5d5cade801ad7541daca83b595d89c9534bd336a7a44d4f4cf94c445554f7624359295df036b2a0ad757eb7801255fddade81b53d20159daec4a6ab5bd002b5d5b539281b595 [],.br [3] 0 1 [262217027,102527427,222489731] 0x12a5dd8a9e981a97741d2ce83a59dd8bc8534fd136afa01ab5d5257b9a7514f762c319a85df034b3a0a9777abf801a45fdcade81b57d00151deec5a6295fd002a5ddb579081a59d []]) (by decide +kernel)⟩
def e215 : PLift (Excluded (lightStep [2,1,4,3,6,5,8,7])) := ⟨verify noneChecked _ (.br [1,3,5,16] 0 1 [10151235,11392067] 0x77f80c7f401d555e5fa01d535e67a40847fba8abc7e4055595d7f009ff00e3fc0454578aa6a8fe815fe00cd754cd7566fc4377c015d516a9ed0857f77b40a378c04d754957d4555d777c037bc03328a82aba935d5204ff5545324df5a97ac9ef04df70055d51aa9ad205ff004ff24df514d751555ddf700dfb00bec04013fc80bfd559522a8ac189bc84ff6a96ae7ec077f40155d5000bfecaaaf3f80054d745555f7f402ff00002ff []) (by decide +kernel)⟩
def e216 : PLift (Excluded (lightStep [2,1,4,5,3,8,6,7])) := ⟨verify noneChecked _ (.br [3,10,15] 0 1 [10152259,5526979] 0xfb6172fc834fd007b51743d9345da03117f2f8807b6167fc036fc034fd003117f45da03097f049ea5f901ed85650bb1ae45e7991dd50aded02e51b9df9011af45400ffd7911dd50ae55aacf0135ad46dfd009ff0035c8b142ecc57b46913c655b777c027bc106f5146b5346953c457b757c8377c006d5546b5377bc006953f3a8485aaa915ed []) (by decide +kernel)⟩
def e217 : PLift (Excluded (lightStep [2,1,4,5,6,3,8,7])) := ⟨verify noneChecked _ (.br [1,7] 0 1 [14338371,10868291] 0x34dcd8ff40d7f005cd0dd9f08255ed0cc4f24deddb5128fe4014dcdd7f0028ddddbf00255eddb710cb23219a9a5373480bfd539306157c92fb45955c84ff4129be7ec077f40153d3000bff3f800817fc5157c84ff45353f7f402ff00002ff []) (by decide +kernel)⟩
def e218 : PLift (Excluded (lightStep [2,1,4,6,5,3,8,7])) := ⟨verify noneChecked _ (.br [1,16] 0 1 [9628483,11392067] 0x77f80c7f401dd491ad4d1955de77a00847fe79a1c7e4055d89d7f009ff000847f0b46be3fc0e27d48a2768fe815fe0080bfd5792096fa4189dc5556c169ae7ec077f40157d2000bfc96fa73f800817fc149ec5157c5752f7f402ff00002ff []) (by decide +kernel)⟩
def e219 : PLift (Excluded (lightStep [2,1,5,6,3,4,8,7])) := ⟨verify noneChecked _ (.br [3,5] 0 1 [32310595,18543747] 0x7b78854c47c6e42db708625eddef009f71015d55ea5aa54d47515cd255f515575df700def0004a778ea32bdc056de21aba8a3bc938ff036fc0277c105d5558f784555777740a3b891093cf6fc00595d45557777c0088ff676c3032bacaea2 []) (by decide +kernel)⟩
def e220 : PLift (Excluded (lightStep [2,1,5,6,4,3,8,7])) := ⟨verify noneChecked _ (.br [1,16] 0 1 [9889091,11131459] 0x77f80c7f401d5551a55de2fc8e77a00847fe79a1c7e4055595d7f009ff000847fc6e421a55de2fc88aa6a8fe815fe0080bfd5595094fd45956c149df3d8827ec077f40155d5000bfc94fd73f800817fc84ff45157c5555f7f402ff00002ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c88 : PLift (Block (repChunk 88)) := ⟨block_sound (addChecked e215.down (addChecked e216.down (addChecked e217.down (addChecked e218.down (addChecked e219.down (addChecked e220.down (addChecked e214.down noneChecked))))))) _ 0x22de916f48b7a000022de800008b7a45bd0000156b4ab5a6d8d12eea56b52b5a55b50000156d40000a5ad12eeab654000015dd26ce8b734ab5a15ed2ecc857751b3a00002ada857b49b3a000046ce80000000055b50000017f40bfa05fd02fe817f40bfa05fd02fe817f40bfa05fd [.done 0,.done 1,.done 2,.br [1] 0 1 [24807747,8779331] 0x80bfcc2fb462db4b965f3782084ff4229be7ec077f4023d04c00bfca975c289dc817ff3f80084ff73d8437f402ff00002ff [],.done 3,.br [] 0 2 [22987907,31791427,12296707] 0x0 [],.done 4,.done 5,.br [1,16] 0 1 [10412355,10608195] 0x77f80c7f401c55de17d40b46be77a00847fe79a1c7e405459dd7f009ff000847f0b46bc5652e3fc08ba628fe815fe0080bfd5197090ff41a9ac149ef3d8827ec077f40151d7000bfc90ff73f800817fc149ec8afb45157f7f402ff00002ff [],.done 6,.br [1] 0 1 [22455619,11131459] 0x80bfcd4ed7dfa0090ff4189ee6b50c229be7ec077f40151db000bfc90ff4229bc817ff3f80088ff4515bf7f402ff00002ff []] (by decide +kernel)⟩
def e221 : PLift (Excluded (lightStep [2,3,1,8,4,5,6,7])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1dd62b3f4139f6134d528000039b6337d408239d73f013bf4135d428000039b633dd219625d77f400239d67fc027e825758a [.br [7] 0 5 [215990339,257084677,128930307,128277125,207177155,78173635,25068099] 0x3d552acb7e01a554a83556a87abd1dabe41367d836cf907d451afe690db54ca76aa9506abd50955abb6fc03eaa857db502dabe401a8f6f6ab9469552ab6fc02d552ab578904aad5 [],.br [7] 0 5 [129974789,129452547,214423619,255909253,92046019,79349059,206132675] 0x3d750acb3e41a5d4283457a878bf1dafe0136fd036cf907d451afe294db5cc276ba85068bf50915ebb6fc03eaa857d9522dafe001a0fef6bb8469750ab67c82d750ab5f81048af5 []]) (by decide +kernel)⟩
def e222 : PLift (Excluded (lightStep [2,3,1,5,4,8,6,7])) := ⟨verify noneChecked _ (.br [1,4,15] 0 1 [9890371,6115651] 0xfae272fc834fd007ad2743da0329743117f4d54b2f8807ae267fc036fc034fd0347d803097f051da5f901eb8920afd31be908a7d9df08def005bb41df301ce41620bfd00afd0ca5d22bf91ab59def00213fbdf502bdc0802bf4813fc6a92c211ff358506d52f7dc027ec046bd246ad2c013fc3117f358506956c6b5346ad2f7ec00d525804ff []) (by decide +kernel)⟩
def e223 : PLift (Excluded (lightStep [2,3,4,1,8,6,5,7])) := ⟨verify noneChecked _ (.br [15,16] 0 1 [29312003,8453059] 0x77f801d22bd5f400927be27d20847fe7d881d32b452abd7f000927b0d23b9ff00f7e80e2fd00847fe2dd43a4575fe00b4aaf2fc4367c80349af49d48311bf4b5532f84034aae7fc012c8af6fc038fe40309bf4bd40311bf4b5525f880d2ab []) (by decide +kernel)⟩
def e224 : PLift (Excluded (lightStep [2,3,4,1,8,5,6,7])) := ⟨verify noneChecked _ (.br [4] 0 1 [11979331,13218179] 0x33fc033fc0164d8f4fd0397e4184fcf99e48655ae7f4233f803bfc035fc0397e40249ef3f8039be40655af9b6527f8000000 [.br [] 0 6 [125665413,100598789,123445507,97465347,10672965,9759427] 0x0 []]) (by decide +kernel)⟩
def e225 : PLift (Excluded (lightStep [2,3,1,8,4,6,5,7])) := ⟨verify noneChecked _ (.br [10] 0 1 [25068099,8453571] 0x1dd62b3f4139f6134956b6554b9b6337d408239d73f013bf4135d42b7544b8b733dd219625d77f400239d67fc027e825758a []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c89 : PLift (Block (repChunk 89)) := ⟨block_sound (addChecked e222.down (addChecked e221.down (addChecked e225.down (addChecked e224.down (addChecked e223.down noneChecked))))) _ 0xb71a5b8d21cf8af36fd117e88b3595fa42fd40000021cfdfa42fd4093b3b74a08fcedd4823cf21cf88f3efd117e8829cddfa42fd415ea821cfdfa42fd400000000014ecc000000000000000000000000025dcaaea497726bb12dcc8af653732000005fc82fe417f20bf9 [.done 0,.done 1,.done 2,.br [10] 0 1 [22979139,10542531] 0x1d56ab3f4139f613455ab97633714cb7d4082b9573f013bf413554ab97633dd21bd52996a5577f4002b9567fc027e82555aa [],.br [10] 0 1 [25068099,8453571] 0x1c97ab3f4139f613495ab5552b6958b7d408378573f013bf4138b6b35952b5552bc9399764577f400378567fc027e82525ea [],.br [10] 0 1 [25068099,8453571] 0x1c576b3f4139f6134556b6554b714cb7d4083b8973f013bf4138f6337544b5552bc53597a4977f4003b8967fc027e82515da [],.br [10] 0 1 [25068099,8453571] 0x1cd72b3f4139f6134d52b6554b8b7337d408338d73f013bf4138f633dd21b5552bcd319724d77f400338d67fc027e82535ca [],.done 3,.done 4,.br [10] 0 1 [14599235,18922435] 0x1ef6233f4439f6436f4236552bcb36369528119df3f043bf443cf263c9369505df7f4036552b6b520119de7fc027e885bd88 []] (by decide +kernel)⟩
def c90 : PLift (Block (repChunk 90)) := ⟨block_sound noneChecked _ 0xb55288f3c873f7e882bcd5fa42fd40439fbf50000002bba15dd45dc956b42bba15dd22dd94ee427f213f902fd817eeed4413cfab5504f3c47cf7692bb515da88873f769211f394e5c479e439f11e794e9efd097e84bf425fa10973a13cf51cd84f3efd117e8825cedfa42fd416ea835ccdfa42fd4156aaaf4a28ecc47e66bb1 [.br [10,11] 0 1 [25068611,8453059] 0x204ff1d6260847f0c46fd8b61deb010de2a1d726004ff0c46fdeb01dab41e2bd10d62e9ff004d22bdfb003ac4c013fdca7573f4239f6234a557625977a4177d4133f023bf4238f66352557ca335754ab7f4037c414358ae7fc027e84529d5 []] (by decide +kernel)⟩
def c91 : PLift (Block (repChunk 91)) := ⟨block_sound noneChecked _ 0x25ed12ee897b447f223f911fc88fe427f213f902fd817ed173a05df2bcb05f3847ce4f8e02ef90e7c47ce579611e790e7c8b6f7e842fc60177ca73a17ce1ae6817bd0b5e05dfbf50156d4a73a25dbbf50116eceb3223f327c70177c873e45af42d78177efd4045b721cfdfa804bb623f3 [.br [] 0 2 [23053315,27675523,19445443,30488899] 0x0 []] (by decide +kernel)⟩
def c92 : PLift (Block (repChunk 92)) := ⟨block_sound noneChecked _ 0x2bcb0177caf2c0bcf22db9be180bbe439f22d792e5eed48439f22db9365ed55205df42db82f3efd1005ef2bcd0177efd4176a82bcd5fa42fd4045bb0000116ed173605df21cf916bd0b5e05dfbf50116dc873f7ea045d9916dcb71a15dd21cf956b4973615ddbf5010e7efd402dd9 [.br [] 0 1 [20229315,25327491,4807491] 0x0 []] (by decide +kernel)⟩
def c93 : PLift (Block (repChunk 93)) := ⟨block_sound noneChecked _ 0x23cf0177d0b6f7e8823cf0177efd40579abf505ba508f3c05df3bc60d7348f3c05dfbf5056aa6fd4015dbbb5219e70df317ea033ce5fa808b7a45bd11fc88fe457b245bd [] (by decide +kernel)⟩
def c94 : PLift (Block (repChunk 94)) := ⟨block_sound noneChecked _ 0x29cd8000097366b932dc590e7ca72e439f23cf0177caf2c479e02efa56ad0b7685bb [.br [3,5] 0 1 [26961155,23893187] 0x292bdcef02c6e429bf10ddf00575450be520947d0b655cee02092bd0d47515575ddf00def000a477d6d4216aaa24af4813ff1d50c211fc331d42997a7bc137dc01575475e5071d10c013fc331d4219f8555777dc00211ff7ec02bd20804ff []] (by decide +kernel)⟩
def c95 : PLift (Block (repChunk 95)) := ⟨block_sound noneChecked _ 0x4b97 [] (by decide +kernel)⟩
def c96 : PLift (Block (repChunk 96)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def e226 : PLift (Excluded (expandState (lightStep [3,2,1,7,8,6,5,4]) true 12 10)) := ⟨verify noneChecked _ (.br [1] 0 1 [217891139,101137923] 0x14047f8bf207c7fc001027f8345eb050bf60d13bc0000018187f9bee03b7ec00e033e95476b0009fe5d1bac000000245fb050bf67515b72fe806dfb0097fc004047f5519ac004ff [.br [5] 0 4 [1057529541,1000420805,1507807747,1503098371,749524291,753201475,1104311173] 0x8265dbcb76c042265db25091fc1a6dda27897f48224ff9b36cc76c1a2ddb66c866c9a35260e1ffcdd701dae4a977398a720897fc8024ff20957ef6ddb01db268976d9b21049bf680265dbdae4a96dbb6020265db4512fea1091fedb344a8024ff [],.br [5] 0 2 [2076389955,1870673859,1837913987,2038920707,817415619,821092803] 0x8245fb8b268d42245fb35011fc1a4dfa37817f4c204ff9b3ec476c3a0ddb6ec04c265db209d6ef8df701daeca1773b88730817fcc004ff309576f2ddb01db2e8176dbb010493fe80245fbdaeca165bf6020245fb6502feb1011fedb740ac004ff []]) (by decide +kernel)⟩
def e227 : PLift (Excluded (expandState (lightStep [3,2,1,7,8,6,5,4]) true 12 2)) := ⟨verify noneChecked _ (.br [1] 0 1 [150847811,101072643] 0x14067dcbfa01e7f4001037e8347e9050ff20d1bb400000101a7f9bea07b7e40a6fc81920bff000dfbe7f400000000247f9050ff25515bf6fe806df902b7f4004067d5015fc006fd [.br [5] 0 2 [1067529411,989904835,1574851075,686674243,1167226755] 0x8267d9cb7640c2267d925099f41a6fd825897fc8226fd9b364cf6c182fdb6648e6c9837240e9ffcdd503dae429f7b98a52089ff48026fd2095fe76dd903db2609f6d9923dce6a940267d9dae429edbb2060267d94112ffa1099f6db304e8026fd [],.br [5] 0 1 [2143433283,1770870659,884008387] 0x8247f98b260dc2247f935019f41a4ff835817fcc206fd9b3e44f6c380fdb6e40cc267d9209dee78df503daec21f7bb8853081ff4c006fd3095f672dd903db2e01f6db903dceea140247f9daec21e5bf2060247f96102ffb1019f6db700ec006fd []]) (by decide +kernel)⟩
def e228 : PLift (Excluded (expandState (lightStep [3,2,1,8,5,6,7,4]) true 3 7)) := ⟨verify noneChecked _ (.br [16] 0 1 [180084803,100941699] 0x386e4ce0dc9907fc0193766686f48c87c48000003637221d9933d4c793c5f51343724767f4099dc1991f810000006c6e44e2fe81d1f9003ca5bea67c891f91286e4ca1bd2306ecc [.br [6] 0 1 [1716545475,821004291] 0x1e45e14c92f813445e145557c43444e1cd057c41464e9cd713c63645e1499278d3649e14fb0b91029b963d1d4a57464d9cd0d3a6030a8efd31387364be04fb0b913455f10d0d3a602aa5ebd1d5a52c97c09645e14a6270e5157c428abc29444e9c [],.br [4] 0 1 [1421076547,844895107] 0x1ec6e44c9378134c6e44575bd0364ee04d25bd01576fc0983fc236c6e44fb0395364de04931b9301619fbdfb8e0779ed04d5dbb037eef00db3b813ec0e54c93781379ef00df3b8001314ffdef9a12c9bc096c6e44b67702535bd029adc89556fc0 []]) (by decide +kernel)⟩
def e229 : PLift (Excluded (expandState (lightStep [3,2,1,8,5,6,7,4]) true 3 13)) := ⟨verify noneChecked _ (.br [4] 0 1 [246669379,105651075] 0x356f4088dc9985bd00d445fc8ff08c8dc8800000366f02756f403c13f79d8b178fe821a89bf31117f93b810000006cde04cade81d3f80054adde766c493f81256f4095b911888bf [.br [16] 0 1 [1690027075,839139203] 0x1e42e64c31f813442e645c0b9b3442e64926fc801fc993d80bda34c3e24fb17813702e6c0db666f6223e907f2a4f602e68077264e64ae2cd31f813ec5e04d90b993592f60d70b9800fd497d889fa298fc09642e64a61732580b9b2c05ed01dc993 [],.br [5] 0 1 [1424740419,842278787] 0x1ecde04c90b9334cde045e37833644e4cde1393003a9b3da37c23ec1e24d90b932644e5cdb13930153973dab4e2403aab3da3782001a9b3f92b813242e4cdb37813794f4801aa6dc0724f7db15932c85c996cde04b627265a37832d1be1001a9b3 []]) (by decide +kernel)⟩
def e230 : PLift (Excluded (expandState (lightStep [3,2,1,8,6,7,5,4]) true 3 7)) := ⟨verify noneChecked _ (.br [13] 0 1 [83091523,100941699] 0x6cee04c9dc0943f911377427cef00000001b039736672209197bfdc7039bb6131f7402109bbd9dc0913f81362726000000a3fe818fba0098a7ffee780b3b81000000f3bc024ee84 [.br [] 0 14 [1022476489,1022787847,685746185,682538247,307776451,304830021,310313477,302849669] 0x0 [],.br [14] 0 1 [1961091139,839655299] 0x1acce44893f8130cce446e33933b0ce4ce4179b1a64eacea33d23245e24d9078b32cce44178a6ef36d3c1cc77513a8ce48cdb7d024c6e2cc937813641e2ceb3391331df40cd379005b24bfccf5b1248bc592cce44926f226a33933519e91a44eac [],.br [6] 0 1 [1424221251,844893059] 0x1c4fe04e13f8120c4e6c657fc0344ee04e07fc01a6ce8cef33c22647e24c90787364de04e3339303619fbd7b8e0759ed04e8f3a235eef00d33b813245e0cd93781359ef00d73b8003314ffd6f9a1249bc1944fe04a67702617fc03799e11a4ce8c []]) (by decide +kernel)⟩
def e231 : PLift (Excluded (expandState (lightStep [3,2,1,8,6,7,5,4]) true 3 13)) := ⟨verify noneChecked _ (.br [7] 0 1 [83607619,101457795] 0x6cee04c9dc09e3b810184fdd4ff4000000190b8b266f226cee04523277ef8a141857d8609ff0213f793b81321716000000f3de001827fcb0afdecf604b3b81000000e7b810109fb [.br [] 0 14 [1022476489,1022787847,685746185,682538247,106449859,103503429,108986885,101523077] 0x0 [],.br [14] 0 1 [1693179971,839139203] 0x18cde44893b913844e6c663793324ce44ee138b0c3a9d3e237d23244e64d9039b32cce44158e6ef3ec3c1ce73510c6a9d7cfb3d02646e2cc933913640e6ce33791339cf40cf339005334bfcef1b12489cd90cde449667226237933729c58c1a9d3 [],.br [6] 0 1 [1156310083,844376963] 0x1e4ee04e93b81344ee046d7bc02244e6ce87bc00c329f3e537d22646e64c90397364ce44ed7bc003e09fbd5bce0751fd04318a7df56ff00d93b813244e4cd93391351ff00d53f8003b04ffd4fda12499c9964ee04a27f02697bc034bdc08c129f3 []]) (by decide +kernel)⟩
def e232 : PLift (Excluded (expandState (lightStep [3,2,1,8,6,7,5,4]) true 3 1)) := ⟨verify noneChecked _ (.br [2] 0 1 [217760323,101006979] 0x3cfa01c9f809a3e804982ff9305fff0b859f4f440000006bea812c17f713e81b67c02ccf807d7f4021837f8000007d7d00faba41b3e80767e027cfa00b3f012cfa01a7e805105ff [.br [7] 0 3 [2113290755,1775586179,528253251,724292739,546036803] 0x86add6cb3a01c26add67f3a8041baed4fa3a80403afd0ff3b400c68ddedb0a0be2cd847db120bd01bf1004ebb541baed401abf5001afd0db3a01f6c282f218b7fbecea0101ab7581eabd1db140bed9d00e06add6430afffb3a807d3d40201afd0 [],.br [4] 0 6 [1065124165,2074824837,1669675845,729530499,726919299,752781827,754360835] 0x1bd5d208b160bf1d5d204f5648c4aa7d9ca5648cd305ff9a3e42f2c5827db2e01fbd5d20eafaa04c60dfecbd429f3559233d81fe4d105ff31837fb2cd807db2e01f2d5923cf5748042a7d9cbd429e59f00f3d5d202153eccb5648e5ab04ed105ff []]) (by decide +kernel)⟩
def e233 : PLift (Excluded (expandState (lightStep [3,2,1,8,6,7,5,4]) true 3 11)) := ⟨verify noneChecked _ (.br [2] 0 1 [150651587,101137923] 0x3cfe00e9fc01a3f801f7940fef281e0b85bfcca44000006bee80f9e40333e81b67e024cfc06d7fc001827fc000007f7281fea543b3f80367e0274fe0093f016cfe00a7f803cf281 [.br [7] 0 3 [990813507,1844790019,1979138051,682284739,257542275] 0x86a9d7cb3b01826a9d77f3b8001baad5fa3b80003abd1fd3b404c689dfdb0b0ba2cdc46db130b901bb1107abf4013aed501aaf5401abd1db3b01b6c2c2e218a7ffecee0001aa75c16afd1db150bad9d80c06a9d7f5f140fb3b803d3dc0001abd1 [],.br [4] 0 3 [1062783363,2139191427,2055403715,1671770949,685427395,914227971] 0x1bf52a18b170bb1f52a14f5748b2750a7ca57489bef2819a3f42b2c5c26db2f01bbf52a1eafba00c609ffcbd429f3d5922e6fc21cd901ff31827ff2cdc06db2f01b2d5d22cfd4a844aa7d9cbd529a59f80d3f52a197a853cb5748a5ab84dbcf281 []]) (by decide +kernel)⟩
def e234 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 1) true 10 6)) := ⟨verify noneChecked _ (.br [7] 0 12 [2041857927,2043956099,1844920841,1057856583,728420743,458999939,257722691,820760645,278645829] 0x832edacb3a814232eda7e7a4141b2cde25c5bec032ddafb3a4149796f330d3b6a2cda45db32895013d1a04cb37c032eda018b778012ddadb3a814832efafd5a40fccea03018b7781e29dbdb34896d9d40a032eda418b7dfa7a417d9d20a012dda []) (by decide +kernel)⟩
def e235 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 6) true 14 4)) := ⟨verify noneChecked _ (.br [5] 0 1 [1984582467,817210499] 0x1c47e0cc92f8124c1e3c755fc03445e0cf05fc03fc9f00ff27c02247e14d90f833cc9e24f92391036a9f3d794e27595d0cff278035e5f08f32b8934c5e0cd92f813595f08d71782033a4f7d6d5a32c97c09447e0ca62f06715fc03f93e00000000 [.br [] 0 10 [5531516803,8578302217,8218546819,5532229127,5891271811,284803269,284418119] 0x0 []]) (by decide +kernel)⟩
def e236 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 6) true 14 16)) := ⟨verify noneChecked _ (.br [5] 0 1 [1447712579,821403779] 0x1c4fe04e13f8124c9e34741f83344de04e07fc03c07f08f01fc22647e14d92f8138c9e2ce9239303629fbd7b4e0759dd04f01f8235edf00f61b8334cde04d92f81359df00d7378003324ffd6f5a12497c1944fe04a66f02701f83380fe10000000 [.br [] 0 2 [8041432323,6068582915,821674179] 0x0 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e237 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 7) true 13 16)) := ⟨verify noneChecked _ (.br [4] 0 1 [846873411,616937603] 0x3647e04c91f81284fe0c4d5fc03156f40c85fc005288ff983fc23647e04890f870000000a33b93078983fc9dca17f96d0414a27fc5088fffb1b810000000d92f813257f0014a27fc4a85fbc9dda12c8fc08000000f63702495fc024afc085088ff [.br [] 0 7 [8154803147,5475694535,8156049987,8130046211,5448776841,2450153289,2428093635,2427229571,2452559363] 0x0 [],.br [5] 0 1 [11582198595,6520419459] 0x3d927893248bc19a649e247e25f027e12f813d09bc18f355f00fa257026e4279b174d1d59bbc8f289322f1a6c9078b26483c79b8c8e6c064bca9eeee0ab774d1b59ba38ea8ddf47947d32b813648bc19b649e24ddcc7946e8e3aa01aceba7bbe87a8b245e0cb649e24b249e2cf44be04f4cae04f255f00bbc8f28ba48eac [],.br [5] 0 1 [15876117315,6521463939] 0x3d92f8122483c79a64be047f647227eb23913e991c88fbd8f40fdac7a06e42f93174d5d19bbcaf089323f0a6c90f833ac93c49b8cae4c064acb9eeee8a3774d5b19ba3ae88ddf57847532b893248bc19b64be04ddcd7846e8eba201acabe7bbea7889247e0cb64be04b24be0cf6c8e44f649e44fad8f40bbcaf08ba4ae8c []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e238 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 7) true 13 4)) := ⟨verify noneChecked _ (.br [16] 0 1 [842680131,612744323] 0x3647e04c91f813c47e045c1f833506e4c887fc001789f3d81fc23243e140000003cc6e440f664cf62738905e2bcf607e0805627ceacee0c000000264be0cd91f813d17f40f51f9000f84f7d89de22c8fc08000000e23f22581f832c0fe101589f3 [.br [] 0 5 [8154803143,5475694537,5473664707,8129067013,841504707,839540547,814521731,815762437] 0x0 [],.br [5] 0 1 [9434715971,6524612739] 0x399278b3249bc09e24de047625f066c927893f88bc08f705e0cfa827266f4279917cd1d49bfc8f209922f1a6c9278926493c69bcc8e64044bcadefee0a977cd1b49be38ea0dff47907932b833649bc09b649e24dfcc7906f8e3a8012cebb7bfe87a0b24de04a649e2cb649e24e44be0cfc45e44f605e0cbfc8f20be48ea4 [],.br [5] 0 1 [13728634691,6525657219] 0x3992f8322493c69c24fe0477647266c92f813c991c98efd8f40f7ac7a06f42f9117cd5d09bfcaf009923f0a6c92f8138c93c59bccae44044acbdefee8a177cd5b09be3ae80dff57807132b8b3249bc09b64be04dfcd7806f8eba0012cabf7bfea780924fe04a64be0cb64be04e6c8e4ce649e4ceed8f40bfcaf00be4ae84 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e239 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 13) true 7 4)) := ⟨verify noneChecked _ (.br [16] 0 1 [641353539,814070915] 0x3646e44c91b91284ee4c5c1b933e46e04887bd001f89b3d81bd23242e540000003706e4c0d665cf6263c907e2acf606e4807626ce8cfe0c000000264ae4cd91b913f96f00ff1b8000f94b7d899f22c8dc88000000f63702581b932c0de901d89b3 [.br [] 0 20 [8130185673,5449178185,5452498179,5477566091,8132722701,2431901765,2456171275,2430052357,2430972035] 0x0 [],.br [5] 0 1 [9233389379,6725939331] 0x399239b32499c89e24ce4477257066c9239937891cc8f704e4cff227026fe23890106d3b7bd49f60992273a6c9239926491ce9f704e4c04b3cedeffa0e84106d5b608669df040b4edf992b8336499c89b648e64de8cfb00219a77c126e9bfbec9624b24ce44a648e6cb648e64e64ae0cfec4e04f604e4cbf98e2408169db [],.br [5] 0 1 [13527308099,6726983811] 0x3992b9322491ce9c24ee447664f266c92b9137895c88edd9f40f3247266fe2b81010693f7bd4bf40992372a6c92b9138c91cd9e6c8e4c04b2cfdeffa8e0410695f608649ff040a4fdf192b8b32499c89b64ae44de8dfa0021927fc126a9ffbecb604924ee44a64ae4cb64ae44e4c9e4ce6c8e4cecd9f40bf9ae0408149fb []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e240 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 13) true 7 16)) := ⟨verify noneChecked _ (.br [4] 0 1 [645546819,818264195] 0x3646e44c91b913c46e444d5bd02a4ee0cc85bd005a88bf983bd23646e44890b970000000cd5bd0070987fc9d8b17d17d4416a26fc5888bff31f810000000d92b913256f4016a26fc4a95bbc9d9b12c8dc88000000e23f22495bd024adc885888bf [.br [] 0 2 [5450091715,8132722691,845558531] 0x0 [],.br [5] 0 1 [11380872003,6721746051] 0x3d9239932489c99a648e647f257027e92b8137091cd8f354f40f5267066ee238b0186d3a7b949f68932273a6c9039b26481cf9f354f4006b3ce9eefa0ea4186d5a60c669d7060b4e9fd92b8136489c99b648e64dc8cfb40319a75c1a6e9afbac962cb244e4cb648e64b248e6cf64ae04f44be04f254f40bb98e2c0c169d3 [],.br [5] 0 1 [15674790723,6722790531] 0x3d92b9122481cf9a64ae447e64f227e3279137095c98f9d9f40fb247226ee2b83018693e7b94bf48932372a6c90b933ac91cc9f6c8e4406b2cf9eefa8e2418695e60c649f7060a4f9f592b8932489c99b64ae44dc8dfa4031927dc1a6a9efbacb60c9246e4cb64ae44b24ae4cf4c9e44f6c8e44f8d9f40bb9ae0c0c149f3 []]) (by decide +kernel)⟩
def e241 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 14) true 6 16)) := ⟨verify noneChecked _ (.br [5] 0 1 [1180325699,820359299] 0x1e4de04e93781344de047c17832649e34e877c03e05f08f817c22645e34d927893f05e0ce1239b03e09fbd5bce0751fd04f81782356ff00fc1b83364de04d92789351ff00d53f8003b04ffd4fda12493c5964de04a27f027817833c0be10000000 [.br [] 0 18 [6403009289,7706940675,8016168587,6094297099,7171514759,1155061187,1154741317,620478541] 0x0 []]) (by decide +kernel)⟩
def e242 : PLift (Excluded (expandState (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 14) true 6 4)) := ⟨verify noneChecked _ (.br [5] 0 1 [1717195587,816166019] 0x1e45e0cc927893445e0c7d57c02641e3cf857c03e55e04f52fc82245e34d9078b3f55f00f1239903e89f3d59ce27517d0cf52f883567f08fb2b813645e0cd927893517f08d51f8203b84f7d4dda32c93c49645e0ca23f067957c03cabc08000000 [.br [] 0 6 [5866008451,8553038469,5557427205,6634840067,1691611203,83542341] 0x0 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e243 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 11)) := ⟨verify noneChecked _ (.br [10] 0 1 [150651587,101072643] 0x39fd04c9f00de3e019df8c2ecfd04f0f01c000000000006eed84f3e20bb3e01b67e026efd040615f6000000000007d790299fc05b3f01267f027ef182b3e01a9fd04b3f4139f185 [.br [4] 0 4 [1336498565,996116547,1404832579,1587853571,683866819,911436355,685156995] 0x1fd3912cb2f8135d39125f4fc43673295da4fc41fbb1859a2fc636c3e149b0f873bd1932fbab610834afbdbcca577d3912feec217feb90220d2beffd5902db2f8136d3f10dfcca440ac5ebdbcda52d97c097d3912b7994adb4fc42da7c29f9b185 [],.br [7] 0 3 [2111064835,1777812099,795398531,457147459,881581123] 0x832adbcb3b810232adb7e7b4101b28dffeb86140329dbfb3b413f8680e30d2b6e2cde44db3389101391b078b768032adb018a77c0129dbdb3b810832afbff5a40bccee02018a77c162ddbdb35892d9dc08032adbf770c2fa7b413d9da080129db [],.br [7] 0 3 [1572099843,1240945283,996116547,794347907,884720707] 0x830afb30c2bec230afb6e7b4901b08ffeeb86940309fbeb3b493b8682e20dab6e6cde44db3b81101193b07837e8030afb01827fc0109fbdb3b810c30afbef5a48b8cee2201827fc160dfbdb3d81259dc48030afbd770d2ea7b49359da480109fb [],.br [4] 0 2 [1872316803,1870756227,1938561859,1939090243,685961925] 0x1fd79028b0f8735d79025f5fc03677285da5fc01bbf1859a3fc236c7e04ef4e44bfd1922ebbb610c30afbdbdca177d7902eefc217bef90230c2befbd5912cb2f8136d7f00dfdca040a85fbdbdda1259fc097d7902b7b942db5fc02dafc09b9f185 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e244 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 6)) := ⟨verify (addChecked e235.down (addChecked e236.down noneChecked)) _ (.br [14] 0 1 [82563139,100941699] 0x6cde04c9bc0943f893e6f807cdf00000001b2789326722000000fda702000003e6f0000000099dc49b3781227f02000000a3fe400000009927ffed780b3781000000f37c0000000 [.br [] 0 22 [1057918215,1059366275,700257925,704066067,1064271885,1057336451,282642895,280740937] 0x0 [],.br [] 0 32 [687591501,1022263569,683447687,1016040465,685095055,307776451,309486409,305227467,310313485] 0x0 [],.br [7] 0 4 [1554565059,1556794179,1198838659,1192681219,2116764741,1708480645] 0x1ccec2613827fcae09ff773b88364ec06de3b0180b0bf924ca7ff786c0e219a77e64dc46d93b019091b39f2f8a844b0afb0382ff4090bf9db3b018ae09ffdf5b40bccee2003827fc932affd93d0181c13ff4cec26b67603733b88393dc40090bf9 [],.done 0,.br [] 0 22 [1775647491,2137817483,1774130709,2135918599,2137497607,821739849,814935363,819062989] 0x0 [],.br [7] 0 4 [2095628995,2089471555,1733614213,1579894085,1173836035,1167416707] 0x1ccee2412c2becab0afb767b49364ee04de3b8100b09fbf33b493786e0c20dab6e64de44d93b81109193b24cbbf40b0afb03827fc0909fbdb3b810ab0afbdf5bc038cee2203827fca316dbd93d8101615f74cee24b67702727b49399da480909fb [],.br [7] 0 1 [1718768451,815631491] 0x1ccee2452464ef84fe042d8676f64ee04de3b8104b09fb28c676f786e0ceb2789264de44d93b810e1195bf3388944b0afb13827fc4909fbdb3b810b619fbdf5bc038eefa013827fcd324ffc93d81249fc094cee24b67702298676f79be004909fb [],.done 1]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e245 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 14)) := ⟨verify (addChecked e242.down (addChecked e241.down noneChecked)) _ (.br [6] 0 1 [83607619,101986179] 0x6cde04c9bc09e37813cef0254ff2000000132f89366f0244ce64000001ef4a140000054fe20000001b3b81326f02000000f3be00000000b12fdfbd684b3781000000e7781000000 [.br [] 0 22 [723426567,724874627,1034749573,1038557715,729780237,722844803,81316303,79414345] 0x0 [],.br [] 0 32 [687591501,1022263569,683447687,1016040465,685095055,106449859,108159817,103900875,108986893] 0x0 [],.br [7] 0 2 [1463207683,1224266691,1976912003,1780177987] 0x1ecec06138a77f4cec067f3b803f4ee00dc3b0980b2bd92ec277f706c2e299277e4cdc46d933099093b19faf8a044b2adb038af74092bd9db3b0188e29ffdd5b48becee00038a77c8615ffd9350981c53bf6cec06b276137b3b803d3dc00092bd9 [],.done 0,.br [] 0 18 [2110655235,1803325833,2108622353,1801426949,1803005959,620413255,613608771,617736395] 0x0 [],.br [7] 0 2 [2002045571,1761268291,1438074115,1243176387] 0x1ecee0412cab6f4cee047e7b413f1ed04dc3b8900b29dbfb3b413706e2c28d2b6e4cde44d93389109391bfbb86140b2adb038a77c0929dbdb3b8108b2afbdd5bc83acee02038a77c8316fbd9358901655b76cee04b277127a7b413d9da080929db [],.br [7] 0 1 [1987199811,814587011] 0x1ecee04524e46f4cee0425867ec9e19fbdc3b8904b29db20c67ef706e2ce32f8924cde44d933890c1197bfb388144b2adb138a77c4929dbdb3b8109e19fbdd5bc83aeef80138a77cc1157bc93589249bc496cee04b2771221867ef73bc084929db [],.done 1]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e246 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 1)) := ⟨verify (addChecked e234.down noneChecked) _ (.br [10] 0 1 [217760323,100941699] 0x39f90589fc09c3e01cb037decf9052f0de6000000000006ee985e3ea0b93e01b67c02eef905061df40000000000075790399f407b3e0178fe8279f90493e01e9f905b3e415406fb [.br [4] 0 3 [1337788739,995354755,1403788099,460578947,751737347] 0x1f53913cb2e8175539135f4ec440ac5ebda4ec449646fb9a2ec676c3a159b0e877b51933fbaa614834efadbcca577539132591fec9446fb20d3bebf55903db2e8176d3b1104b17bc02c5ebdbcca56d9740b7539130162f5db4ec46da742a9446fb [],.done 0,.br [7] 0 3 [1504991107,1058901059,995870851,754631235,1106727171] 0x830efa30c3be8230efa6e7a4941b0cfe35c5b6c030dfaeb3a494d796d320dbb6a6cda45db3a815011d3a04c33fc030efa01837f8010dfadb3a814c30efaed5a48f8cea2301837f81e09fbdb3c81659d44a030efa618b6dea7a49759d24a010dfa [],.br [4] 0 3 [1805339011,1065189443,996405379,1939606339,753316355] 0x1f579038b0e8775579035f5ec040a85fbda5ec04d606fb9a3ec276c7a05ed4e44ff51923ebba614c30efadbdca177579033581fecd406fb30c3bebb55913cb2e8176d7b0104a17fc0285fbdbdca1659f40b7579030142fddb5ec06daf40ad406fb []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e247 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 13)) := ⟨verify (addChecked e239.down (addChecked e240.down noneChecked)) _ (.br [7] 0 1 [108675907,76389507] 0x6cee04c9dc09e3b810184fdd4ff4000000000000266f226cee04523277ef8a141857d8609ff0213f793b81000000000000f3de001827fcb0afdecf604b3b81000000e7b810109fb [.br [] 0 56 [683206083,1022607461,680262731,1017550095,1016433799,687841325,102387529,105651105,104662673] 0x0 [],.done 0,.br [6] 0 1 [1718248259,815115395] 0x1e4ae14c93391344ae14d12f852648e74fe338108329fbf537d03a46e14892b993648e549b239d03e49ebd5ace4751bd14218a7ff56bf10d92b85364ce44f92b81351bf10d52f8403b44efd4eda52c99c8964ae14a25f0a0000003f39c088129fb [.br [] 0 6 [4775278019,4779847941,7123995653,6593036483,643386051,108986885] 0x0 []],.br [6] 0 1 [1181379395,817210499] 0x1e4ee04e93b81344ee04d13f81264ce64ee33850c329ebe537d43e42e14992b99364ce449b339903e09fbd5bce0751fd04318a7bf56ff00d93b81364ce44e93b81351ff00d53f8003b04ffd4fda12499ca964ee04a27f020000003739c28c129eb [.br [] 0 8 [5316718853,7125845059,7125959811,4773624837,6591252741,645481159,645857795] 0x0 []],.done 1]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e248 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 7)) := ⟨verify (addChecked e238.down (addChecked e237.down noneChecked)) _ (.br [13] 0 1 [108159811,75873411] 0x6cee04c9dc0943f911377427cef000000000000036672209197bfdc7039bb6131f7402109bbd9dc0913f81000000000000a3fe818fba0098a7ffee780b3b81000000f3bc024ee84 [.br [] 0 56 [683206083,1022607461,680262731,1017550095,1016433799,687841325,303714121,306977697,305989265] 0x0 [],.done 0,.br [6] 0 1 [1986159427,815631491] 0x1c4be14c9378124c8e74d32b85344ae14f437911e6ce84ff33c03847e14892f893649e14f3339103659ebd7a8e4759ad14f8f3a035eaf10d32b85364de04f12f81359af10d72b8403354efd6e9a52c9bc0944be14a6570a0000003f99e01e4ce84 [.br [] 0 12 [4708693445,5248104455,7194396871,4713197699,6659752003,6659932421,310248197,306120201] 0x0 []],.br [6] 0 1 [1449290563,817726595] 0x1c4fe04e13f8124cce64d33b81344ee04e437951a6ce94ef33c43c43e14992f89364de04e3339503619fbd7b8e0759ed04e8f3a435eef00d33b81364de04e13f81359ef00d73b8003314ffd6f9a1249bc2944fe04a677020000003799e21a4ce94 [.br [] 0 2 [5250199555,7192610051,307841731] 0x0 []],.done 1]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e249 : PLift (Excluded (expandState (lightStep [3,2,1,8,7,6,5,4]) true 3 5)) := ⟨verify noneChecked _ (.br [4] 0 1 [180078659,105134979] 0x3d3f10c97c09a4fc4369f0a48bf18d87c2930f873a8f980000002c93f7bcca57cde8248be18fd7e00000003eaf806cbe04da7e21f2f800162f5ef3694b2f812d3f10b4f85000000 [.br [] 0 32 [932588293,932125197,867959689,625261955,867508873,562005023,81381583,14872915] 0x0 [],.br [6] 0 12 [1588126151,1588322375,882044227,1281976009,1282287365,907292555,642935619,618113035] 0x1fd4f40cb0b8735d4f407f4bc43644e4cde1393092a8ffff2bc03784e4c990b9b36c0e5c9b039f09659fbfbc8a57f9ad04ff2b80090a8ffdb0b8736c4e4cdf53d03ed2f10ff2b80082d5ebfbc9a52d85c397d4f40b627267b4bc43da5c2890a8ff [],.br [6] 0 10 [2124669003,907562951,1818388291,1818503049,882740357,618252483,618563845,643762693] 0x1fd5f008b039f35d5f006f4fc43645e0cde17831ff4f80ef2fc03785e0c990f8b36c1e1cef53d0090b87febcca57dacd8cffd3a00d0a8bfcb0b8736c5e0cdf57c03ad3f10ffd3a00c2c5ebebcda52587c397d5f00b62f066b4fc435a7c29fd4f80 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e250 : PLift (Excluded (lightStep [3,2,1,7,8,6,5,4])) := ⟨verify (addChecked e227.down (addChecked e226.down noneChecked)) _ (.br [12] 0 1 [16498755,32707] 0x823fcd27aca27ec0000000000061ff7cc0400000827fc023fe7fc000000000000a27eeafe4000001011ff7dc000000008ff [.br [] 0 11 [119148361,121650127,89934723,89021187,84762251,85421577,15982661,10548691] 0x0 [],.done 0,.br [4] 0 6 [196741955,195050443,232153861,231559817,77121987,75692359,76671173] 0x1a89fbc97c083a27edd5f4264ff00987c39b0f85324f1219996b1513f78dca172be8264fe00cdfe01c1f85362f0a6cbe04cafe0193f800542fde37684b2f810a89fb93fc038be84 [],.br [7] 0 1 [250855491,101457795] 0x39df20cbde0090e07c3146f9359eb2533f7c6fc822efa06dcf202830fff78c043b5658629df0851bfb7bc03cef801299fbf55f2018a77ca0a3fe9d720b7bc029df20000000428df [.br [] 0 2 [654671491,889724867,588541827,350417221,823725763] 0x0 []],.done 1,.br [7] 0 1 [183750723,102502275] 0x39ff00e3fe009060fc3047f9b59cbf03c59e67c826efa06def003830bfd78c843a5758609ff0811ffb7bc038ff80789e24e55f601827fce0a2fe9f70097bc829ff00000000408ff [.br [] 0 4 [894962629,890834627,351396035,587562627,587628295,827005507,278984135] 0x0 []],.br [4] 0 4 [260643523,261171909,260062147,167658243,163334019,223205507,218561795,81981765] 0x1289fbc87c281a27ec9e4f5ecff009afe11b0f85324f1219197b0513f7adca176be826cfe00ddfe01c3f81362f0a64be04dafe01b3f800142fdeb7684b0f850289fbb3fc011c9eb []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e251 : PLift (Excluded (lightStep [3,2,1,8,5,7,6,4])) := ⟨verify noneChecked _ (.br [3] 0 1 [16498755,8699267] 0x33fc033fc02139734bd4357c4000001827ec000027f4133f803bfc000000357c435fc0353d433f80000003bde027f8000000 [.br [] 0 6 [125796357,100467333,98439939,117947395,14274755,10677573] 0x0 [],.br [2] 0 1 [217760323,101006979] 0x3cfa01c9f809a3e804982ff9305fff098b9acaaa75a54cebea812c17f713e81b67c02ccf807d7f4021837fb5d548eb6a89fa9aa1b3e80767e027cfa00b3f012cfa01a7e805105ff [],.br [6] 0 6 [178972997,80931141,103165699,81045891,141371015,101803717,178233347] 0x355f10c89c39857c401b4d5e0df0888fc49b039726073e6c8e5412b2d79d4a541b5558669af02d357b1387325f026c8e54cabe2019a6bc552f5ec9654b1387255f10957850169ab [],.br [2] 0 1 [150651587,101137923] 0x3cfe00e9fc01a3f801f7940fef281e098bbacbaa35a74c6bee80f9e40333e81b67e024cfc06d7fc001827ff5d7486b6e88fe85a3b3f80367e0274fe0093f016cfe00a7f803cf281 [],.br [4,5] 0 1 [245557571,106762883] 0x7afe019139334bf8003a9b3e8fe11b1f8122073e4cde14d89c982665cf7b94283aab30d536e06a6cf237066cbe04dafe001aa6dc142fdec564cb13932d7f00b5f8101a9b36a9ea11139730a7a81aa8af91fe11913953257226cde04ea9ea07827ef3a16af1fd0435535e62a2bf277026cde04ca9ea1d3f80055ad5e746d493f81254f509539518a8af []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e252 : PLift (Excluded (lightStep [3,2,1,8,6,5,7,4])) := ⟨verify noneChecked _ (.br [3] 0 1 [16498755,8699267] 0x33fc033fc020b9b22f83357c8000001827ec000027f4133f803bfc00000035fc035bd034bd833f80000003bde027f8000000 [.br [] 0 6 [125796357,100467333,99486467,117947395,15321283,9631045] 0x0 [],.br [2] 0 1 [217760323,101006979] 0x3cfa01c9f809a3e804982ff9305fff058d81b36d8336d76bea812c17f713e81b67c02ccf807d7f4021837f8366db06adb6fa5ac1b3e80767e027cfa00b3f012cfa01a7e805105ff [],.br [15,16] 0 1 [180019523,101006979] 0x705cd9c0b9b20ff80322eecd05ed1b039d3637221dd913d447d3c5f51341734767f40995c5991f813637226c2e64e2fe81d1f9003ea4bea27e891f91282e6ca0bda302eec617c1990b8b381f2603c9b3c17e119278536172609d953c567120f2acc364db81c9b3d85c5913f8126273664be049adec01b26dc7a27bec364cb0b8b20be0c82fc201c9b3 [],.br [2] 0 1 [150651587,101137923] 0x3cfe00e9fc01a3f801f7940fef281e058da1b26dc334d7ebee80f9e40333e81b67e024cfc06d7fc001827fc364db86a9b7fe45c3b3f80367e0274fe0093f016cfe00a7f803cf281 [],.br [5] 0 2 [103307203,206596037,243527747,243577219,103749123] 0x356f40881cf985bd001d4d9e0af48c8dc8932f85366f02756f401372a79d8b141d55986a9b703536793b813217266cde04cade801aa6dc54addec564c93f81256f4095b9101a9b3 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e253 : PLift (Excluded (lightStep [3,2,1,6,7,8,5,4])) := ⟨verify noneChecked _ (.br [12] 0 1 [16498755,32707] 0x823fcca76e9fe40927ec00000061ff7cc0400000827fc023fe7fc0000002bfe00927eeb7e8000001011ff7dc000000008ff [.br [] 0 11 [122296137,119552975,90985347,86924035,84762251,88569353,15982661,9498067] 0x0 [],.br [1] 0 1 [150847811,101072643] 0x14067dcbfa01e7f4001037e8327d92b0ade091fe41936e901a7f9bea07b7e40a6fc81920bff000dfbe7f400113fc95057f048ff254957f6fe806df902b7f4004067d5015fc006fd [],.br [7] 0 1 [250855491,101457795] 0x38de24cbde0094e46c394edf0ff20f4df21b2b8922efa06cce242830fff78c043956d8e09ff0a53b7b7bc03d77c06cae24f3be003827fca0a3fe8d624b7bc028de24e77810529db [],.br [1] 0 1 [217891139,101137923] 0x14047f8bf207c7fc001027f8325db3b0ada0917ec1926f98187f9bee03b7ec00e033e95275b0009fe5c9b6c112fd9d057d048bf67495772fe806dfb0097fc004047f54996c004ff [],.br [7] 0 1 [117407747,168845251] 0x39ff00e3fe009060fc3047ff8df20e0fc29b2b8926efa06def003a32b7d388947956d8609ff0811ffb7bc0387f026cae24e3fe001827fcb926fe9f70093b8929ff00e37c80408ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e254 : PLift (Excluded (lightStep [3,2,1,6,8,7,5,4])) := ⟨verify noneChecked _ (.br [12] 0 1 [16498755,32707] 0x823fcda74caa76c927ec00000061ff7cc0400000827fc023fe7fc0000000927eebfe02a7ea000001011ff7dc000000008ff [.br [] 0 5 [118103875,121714373,117456837,84762247,88373125,16302531,11725129] 0x0 [],.br [1] 0 1 [150847811,101072643] 0x14067dcbfa01e7f4001037e8367d1054fb2091fe41b36a901a7f9bea07b7e40a6fc81920bff000dfbe7f400113fc8247f92a0afe55955f6fe806df902b7f4004067d5015fc006fd [],.br [7] 0 1 [250855491,101457795] 0x389e2ccbde0095e44c3b4e9f0bf28d85c684967ee2efa06c8e2c2830fff78c043b5698e09ff0ad3a7b7bc03697946cae24f3be003827fca0a3fe8962cb7bc0289e2ce77810569d3 [],.br [1] 0 1 [217891139,101137923] 0x14047f8bf207c7fc001027f8365d3054bb60917ec1b26b98187f9bee03b7ec00e033e9567530009fe5d9b4c112fd8245fb3a0afa7595572fe806dfb0097fc004047f55994c004ff [],.br [7] 0 1 [117407747,168845251] 0x39ff00e3fe009060fc3047ff89f28d85c69c2f8326efa06def003ab2a7d288b47b5698609ff0811ffb7bc03697946cae24e3fe001827fcbb26be9f70092b8b29ff00e27ca0408ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e255 : PLift (Excluded (lightStep [3,2,1,7,8,5,6,4])) := ⟨verify noneChecked _ (.br [12] 0 1 [16498755,32707] 0x823fcd66aca27ec000005e52c061ff7cc0400000827fc023fe7fc00565ac00000a27eeabf4000001011ff7dc000000008ff [.br [] 0 2 [118501315,121846339,84180869,12240195,15323331] 0x0 [],.br [1] 0 1 [150847811,101072643] 0x14067dcbfa01e7f4001037e8357a9050ff20d5ab4133ec901a7f9bea07b7e40a6fc81920bff000dfbe7f400123fc8257b9050ff25554bf6fe806df902b7f4004067d5015fc006fd [],.br [13] 0 1 [250855491,100941699] 0x18187f8bfe003061fd3f7c019186fc85c9996bd036472a08187fe944aa6d6aaf3f7402549abcbde01b23950c0c3fe4ae44e55fa19fba00eaa95f6e79092b9508187f6461be5ef80 [],.br [1] 0 1 [217891139,101137923] 0x14047f8bf207c7fc001027f8355ab050bf60d52bc132ed98187f9bee03b7ec00e033e95572b0009ffc7fc00122fd8255bb050bf67554b72fe806dfb0097fc004047f5558ac004ff [],.br [7] 0 1 [117407747,169893827] 0x39ff00e3fe00b564ac3047f9b19ebd8dc2936fd032471a6def003a32d7d38854d8d758609ff0811ff92b8536f7806c6e14e3fe001827fce8ab5e9f70093b8529ff00c7f810408ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e256 : PLift (Excluded (lightStep [3,2,1,7,6,8,5,4])) := ⟨verify noneChecked _ (.br [12] 0 1 [16498755,32707] 0x823fcea72ca27ecb27ac00000061ff7cc0400000827fc023fe7fc0000000a27ecaa76e97ec000001011ff7dc000000008ff [.br [] 0 1 [117456835,86407939,14271683] 0x0 [],.br [1] 0 1 [150847811,101072643] 0x14067dcbfa01e7f4001037e83a7c9050ff20f9b141936e901a7f9bea07b7e40a6fc81920bff000dfbe7f400153f48287f9048ff256953f6fe806df902b7f4004067d5015fc006fd [],.br [7] 0 1 [250855491,101457795] 0x385e34cbde0096e42c3d4e5f0ff20d8dc49b4bca22efa06c4e342830fff78c043d5658e09ff0b5397b7bc03637126cae24f2be203827fca0a3fe85634b7bc0285e34e578505a9cb [],.br [1] 0 1 [217891139,101137923] 0x14047f8bf207c7fc001027f83a5cb050bf60f931c1926f98187f9bee03b7ec00e033e95a74b0009fe5e9b2c152f58285fb048bf67695372fe806dfb0097fc004047f56992c004ff [],.br [7] 0 1 [117407747,168845251] 0x39ff00e3fe009060fc3047ff8df20d8dc49b4bca26efa06def003b3297d188d47d5658609ff0811ffb7bc03637126cae24e2fe201827fcb926fe9f70091b8d29ff00e37c80408ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e257 : PLift (Excluded (lightStep [3,2,1,8,7,6,5,4])) := ⟨verify (addChecked e246.down (addChecked e249.down (addChecked e244.down (addChecked e248.down (addChecked e243.down (addChecked e247.down (addChecked e245.down noneChecked))))))) _ (.br [3] 0 1 [16498755,8699267] 0x33fc033fc021f830000000000000001827ec000027f4133f803bfc000000000000000035fc033f80000003bde027f8000000 [.br [] 0 40 [100402065,124686613,99553809,95888905,121472135,123185167,8453573,10210391,15851727] 0x0 [],.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.done 6,.br [4] 0 1 [245090371,107230083] 0x3d7f00887c39a5fc036bf0248ff08d8fc09d4fc43e8f900000003c13f7bdca178fe8248fe08edfe00000003aaf8864be04dafe01d3f800142fdef768493f812d7f00b5f81000000 [.br [] 0 4 [934683395,935133827,628597763,83542339,558865411,13228227] 0x0 [],.br [6] 0 2 [1521215555,909141955,1215049603,620208131] 0x1f54f50cb1b833554f507f5bc03f56f00dc139709aa8effd3bc03704e5c9b0b9b36c4e4c9b139b09e19fbfbd8a17f1ed04fd3b80098a8efdb1b8336c4e4cdd53d43ed6f00fd3b8008295fbfbd9a12d8dc19754f50b2272e7b5bc03dadc0898a8ef [],.br [6] 0 2 [2057562179,909658053,1751150531,2057676931,1751527171] 0x1f55f108b139b3555f106f5fc03b57f00dc17871f74f90ed3fc03705e1c9b0f8b36c5e0ced53d4098b86febdca17d2cd9cfdd3a40d8a8afcb1b8336c5e0cdd57c43ad7f00fdd3a40c285fbebdda1258fc19755f10b22f0e6b5fc035afc09f54f90 []]]) (by decide +kernel)⟩
def e258 : PLift (Excluded (lightStep [3,2,1,8,6,7,5,4])) := ⟨verify (addChecked e232.down (addChecked e230.down (addChecked e233.down (addChecked e231.down noneChecked)))) _ (.br [3] 0 1 [16498755,8699267] 0x33fc033fc02178b34fc400000000001827ec000027f4133f803bfc0000000000035fc0357c833f80000003bde027f8000000 [.br [] 0 12 [125665415,100533001,98503173,118332549,125280259,14338371,13691331,10744905] 0x0 [],.done 0,.br [16] 0 1 [180080707,100941699] 0x385e2ce0bc5907fc0342f94685f28c87c29b17893827361e89dbd4a753c5f49342f14767f20bbde0133783323f026c5e24e2fe41d1f8803d26bea57a891f89285e2ca17ca000000 [.br [] 0 6 [603914759,890084483,891729157,284803267,282839107,282126787] 0x0 []],.done 1,.done 2,.done 3,.br [4] 0 1 [246140995,106179459] 0x355f2088bc59857c832af1248ff08c8bc49b2f813aaf9058ce4c3c13f79d4a978fe8248fe08edfe01d5bc8326f026cbe04cabe41d3f800552ede756a493f81255f2095789000000 [.br [] 0 10 [629113863,628917637,865016329,866530051,83542339,82960583,80931139] 0x0 []]]) (by decide +kernel)⟩
def e259 : PLift (Excluded (lightStep [3,2,1,5,6,8,7,4])) := ⟨verify noneChecked _ (.br [6,7] 0 1 [16498755,25448323] 0x208ff8bf5097f40cae1400000def005592bfe285aadd4209ff008ffcee0400000def00209ff215fbdf700bdc08023fcb22be3fc835fc020b9d367c234bd414656fc8b565b590b26bc322bf5fc036fc034bd432f840b56af4dd42972a0c8af [.br [13] 0 1 [183747651,100941699] 0x3dcf08c91ca9a73c215e7c46c8f58da9e91f6bc032472a043877dd07b28daa8f6472c2169a3db9e11b43d63e67026c8e5493be11af3a201ba53ee87d8b23952dcf08b23d629cf88 [],.br [13] 0 1 [183747651,101989251] 0x3def00c91ca9a7bc015f7c06caf50dade81f63c236472a04187fdd47a28d2aaf657282149abdbde01b4bd43e6702648e5493fe01afba001aa57eea7d0b23952def00b2bd429ef80 []]) (by decide +kernel)⟩
def e260 : PLift (Excluded (lightStep [3,2,1,8,5,6,7,4])) := ⟨verify (addChecked e228.down (addChecked e229.down noneChecked)) _ (.br [3] 0 1 [16498755,8699267] 0x33fc033fc021b9334fc823783000001827ec000027f4133f803bfc00000035fc02378335bd033f80000003bde027f8000000 [.br [] 0 12 [125665415,100533001,99551749,122525829,121086979,15386947,10546627,9696329] 0x0 [],.br [2] 0 1 [217760323,101006979] 0x3cfa01c9f809a3e804982ff9305fff0d899acaaa4356db6bea812c17f713e81b67c02ccf807d7f4021837fb5b54486adb6fada81b3e80767e027cfa00b3f012cfa01a7e805105ff [],.done 0,.br [2] 0 1 [150651587,101137923] 0x3cfe00e9fc01a3f801f7940fef281e0d89bacbaa0354dbebee80f9e40333e81b67e024cfc06d7fc001827ff5b74406a9b7fec583b3f80367e0274fe0093f016cfe00a7f803cf281 [],.done 1]) (by decide +kernel)⟩
def e261 : PLift (Excluded (lightStep [3,2,1,5,8,7,6,4])) := ⟨verify noneChecked _ (.br [12] 0 1 [16498755,32707] 0x823fcce6cc665ac966ec4e5cc061ff7cc0400000827fc023fe7fc008a7ec261dc465eeb3f2000001011ff7dc000000008ff [.br [] 0 3 [121780035,121649091,117522115,86273925,88569347,12306499,10017221] 0x0 [],.br [1] 0 1 [150847811,101072643] 0x14067dcbfa01e7f4001037e8337b1070dda095ee4113fc8336b59bea07b7e40a6fc81920bff000dfa085fe4113fc82b7b12236f654d4df6fe806df902b7f4004067d5015fc006fd [],.br [1] 0 1 [217891139,101137923] 0x14047f8bf207c7fc001027f8335b30709de0956ec112fd8334b79bee03b7ec00e033e9537330009fe0857ec112fd82b5b32e4d7674d4d72fe806dfb0097fc004047f54d8cc004ff []]) (by decide +kernel)⟩
def e262 : PLift (Excluded (lightStep [3,2,1,5,8,6,7,4])) := ⟨verify noneChecked _ (.br [5,13,14] 0 1 [32850563,9631043] 0x1b3a3337c2313933039704e5cff4a177741337823b7c2333833039721b95377c0337820897eff5a126f844ce8c7ef80c4f58d6f40d2f500187fe43d97aaa3c4e585a9a3def00d2f50c4e549ff00fee803b4a7e47d889eb17be00aa2de3fc43139336fc008a7eff4a1777410aa6dc2a2df338336fc000000377c0337820897ef55d22a7260a8b7 [.br [6] 0 2 [102789059,183272835,39021123,245334019] 0x35bf00c85ca986fc017274e6c5f18c2fe013039f36072e652f500372c79d4a57726ce6c5e18dcbe31b138732df806c2e54cabe21b17860552f5ee5798b0b9525bf00b17c62c4e9c []]) (by decide +kernel)⟩
def e263 : PLift (Excluded (lightStep [3,2,6,7,8,1,5,4])) := ⟨verify noneChecked _ (.br [12] 0 1 [16498755,32707] 0x823fccaf34eab54d2bb48a77c061ff7cc04c2bbc827fc023fe7fc02b764800000cab74d2bb6f7a81011ff7dc000000008ff [.br [] 0 7 [123877705,117456839,85806733,88374147,13161411,15851715,10548677,8582983] 0x0 [],.br [] 0 6 [191404483,185114563,265495111,186695107,155044997,229528837,156756483,230978435] 0x0 []]) (by decide +kernel)⟩
def e264 : PLift (Excluded (lightStep [3,2,1,6,8,5,7,4])) := ⟨verify noneChecked _ (.br [4,7] 0 1 [16498755,27548547] 0x208ff8bf4897f40d2f28d4f30def004982ffa2a532aeb209ff008ffd6f10def00daf20209ff255dbdf700b5c48023fcd26ef3fc0257ca26fc2357c832b9105656fd4a97574933f800526ef5fc035bd0357c833f800a976f2d9127f80149bb []) (by decide +kernel)⟩
def e265 : PLift (Excluded (lightStep [3,2,1,7,5,8,6,4])) := ⟨verify noneChecked _ (.br [5,7] 0 1 [16498755,26498947] 0x208ff8df50c6e149bf40d4f18def0045837f629534adb209ff008ffdaf08def00d6f10209ff295ebdf700adc28023fd8bab33fc0253d634bd2277c4353d207654fdca175f4133f8007a64f57c232b9135fc033f800a17ef059b27f8042eac []) (by decide +kernel)⟩
def e266 : PLift (Excluded (lightStep [3,2,6,8,7,1,5,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [31797571,11195715,22841923,1273411] 0x813ff2f4535f4426ec0c8977fab6527dc077ec027648f2f050013fc8577c000037f40357490d1bb7774837ec025e8a004ff [.br [] 0 4 [218812293,179500099,99422531,94713155,173939203,49651843,38890179] 0x0 []]) (by decide +kernel)⟩
def e267 : PLift (Excluded (lightStep [3,2,1,5,7,8,6,4])) := ⟨verify noneChecked _ (.br [5] 0 2 [27612803,27678467,13690309,25899587,25703363] 0x1bba133fc025fc43039b357c2353d20465efd0b37535333f8004a6ef3b813239335fc0353d233f800ad6cf359127f804ee84 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c97 : PLift (Block (repChunk 97)) := ⟨block_sound (addChecked e259.down (addChecked e267.down (addChecked e262.down (addChecked e261.down (addChecked e253.down (addChecked e264.down (addChecked e254.down (addChecked e265.down (addChecked e256.down (addChecked e255.down (addChecked e250.down (addChecked e260.down (addChecked e251.down (addChecked e252.down (addChecked e258.down (addChecked e257.down (addChecked e263.down (addChecked e266.down noneChecked)))))))))))))))))) _ 0x7ba400000a9ab000000002dd51ee880000126ec000049bb0000126bedd28a9abd7524bab1932e49b7f7427ba13dd08000000000000000000000000000000000000000000000000000000000000000000000000 [.done 0,.done 1,.done 2,.done 3,.br [6] 0 2 [29959877,11725123,10546627,26495875,25579267] 0x1dbe423fc835fc020b9d343d625bd80261bfeca176f413dba415266f2b8535fc025bd836fc03dba40917efeda12972a56f90 [],.done 4,.done 5,.done 6,.done 7,.done 8,.done 9,.done 10,.done 11,.done 12,.done 13,.done 14,.done 15,.br [] 0 1 [19191683,30030147,1142467] 0x0 [],.br [1] 0 2 [23957827,11790403,31196739,163651] 0x813ff374930f0736f410c937c8d6ee7dc077ec02260bf37090013fc92fcc897ef2f0336f4137f403270b37ec02de06004ff [],.br [7] 0 2 [16498755,22467843,27609731,548803] 0x823ff2b4a8aa76c927ee77d037bc01060ffe8a94c2bdf2b0a8023ff7bc00927ef2b8936b4889a76c9576f7dc02d712008ff [],.br [1] 0 2 [23957827,13886019,27004483,2260291] 0x813fcc17bf5f420b1f94c937fdb2627dc077ec02564ae3688c013fca2f9ca9f975f4237f400b1f97574a37ec02be0c004ff [],.done 16,.br [1] 0 2 [30746947,8584003,19699267,8078403] 0x813ff3f420a17bf4f450a975fdb2627dc077ec02464df3f020013fca2f9ca97aca17df7f4035f443474d37ec02be0c004ff [],.done 17] (by decide +kernel)⟩
def e268 : PLift (Excluded (lightStep [3,2,8,1,7,6,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [12240195,27604291,25002307,12843075,27004483,163651,23892547,5466691] 0x813ff3f410a17dcb17ac00003db2327dc077ec025e42f3f010013fca2fcc00000917dca17ef7f4035f4237ec02be06004ff [.br [7] 0 2 [229983619,257346051,107565763,76209475] 0x12abd3cbd6021aaf4c1166f032dda272dea4b57ae2eda0edcb2140783c1ab754157e9022dde0059bdb7ac0492afb9396f9045bbc0ab758155e9edd321b7ac042abd3f5b03002cde [],.br [7] 0 2 [158716291,194403843,79349059,106515139] 0x128bf33517e61a2fcc1067f030dfa372daa4baf4e6eda0edeb0140387c1a37d4147f9020dfe0019fdb7ac04d2aeb9b96d9041bfc0a37d8145f9edf30197ac8428bf3d5b0b000cfe []]) (by decide +kernel)⟩
def e269 : PLift (Excluded (lightStep [3,2,7,8,1,6,5,4])) := ⟨verify noneChecked _ (.br [1] 0 12 [30218571,26553155,12304965,14338375,8584003,19183181,1724229,7562313] 0x813ff3f420e1bd4917bcd9b57bb6227dc077ec026e44f3f020013fcc2bdc897bc000037f400e1bd76f4437ec027e84004ff [.br [] 0 6 [223008135,98371909,93662019,178698757,49406147,171077187,37308099,35993219] 0x0 []]) (by decide +kernel)⟩
def e270 : PLift (Excluded (lightStep [3,2,7,6,8,1,5,4])) := ⟨verify noneChecked _ (.br [1] 0 6 [26023749,27604291,16498755,9099077,24422471,2776387,5466693] 0x813ff3f440e1bb4b974c8977fbb6427dc077ec02564af3f040013fc8577c000037f400e1bb777483574a37ec027e88004ff [.br [] 0 2 [218812291,181596739,94713155,41748611] 0x0 []]) (by decide +kernel)⟩
def e271 : PLift (Excluded (lightStep [3,2,7,8,1,5,6,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [25508675,13822275,19699267,8078403] 0x813ff3f420e1bd4956bc897bfbb6227dc077ec026a54f3f020013fc857bc897bc000037f400e1bd76b5437ec027e84004ff [.br [] 0 4 [223536517,184453123,92617541,44683971,170548803,41747587] 0x0 []]) (by decide +kernel)⟩
def e272 : PLift (Excluded (lightStep [3,2,8,1,5,6,7,4])) := ⟨verify noneChecked _ (.br [1] 0 6 [25002309,25509187,8584519,23890499,28583493,7031363,5984837] 0x813ff3f410a56dcb176c897dca56ee7dc077ec025a52f3f010013fc857dca17ec897dca56ef7f4035b5237ec02b626004ff []) (by decide +kernel)⟩
def e273 : PLift (Excluded (lightStep [3,2,7,1,6,8,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [19249477,16498755,13821251,31196741,679747,2325059] 0x813ff174d35f4134f450c937feb2327dc077ec026e42f170d0013fc92fcc897df5f413574937f4036f4237ec02de06004ff []) (by decide +kernel)⟩
def e274 : PLift (Excluded (lightStep [3,2,7,8,6,1,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [22390085,12304963,15982659,32249923,27540035,679749] 0x813fcd9f17170d36f4408977ff32c27dc077ec02260ee2e82c013fc8577c897bf7f40377483370c3270e37ec02ee18004ff []) (by decide +kernel)⟩
def e275 : PLift (Excluded (lightStep [3,2,8,1,6,7,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [28120387,22391107,16498757,25960003,24420931,163653] 0x813ff3f410a975c917dca976fd32b27dc077ec02564af3f010013fcaaf4c897dc917dca976f7f403574a37ec02ae16004ff []) (by decide +kernel)⟩
def e276 : PLift (Excluded (lightStep [3,2,8,6,7,1,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [25002307,22390083,16498757,25443909,679747,2259779] 0x813fce9f275f4434f4508977fd32d27dc077ec02160de3e80c013fc8577ca97af7f4034f45377483170d37ec02ae1a004ff []) (by decide +kernel)⟩
def e277 : PLift (Excluded (lightStep [3,2,8,7,1,5,6,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [25002309,12304963,15454275,25443909,5401923,163651] 0x813fcd5e975f420956bc897bc956de7dc077ec022a16e3e80c013fc857bc897bc956df7f4036b5432b1637ec02d62c004ff []) (by decide +kernel)⟩
def e278 : PLift (Excluded (lightStep [3,2,8,7,1,6,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [19764037,15454275,15982659,27004483,25443907,5401925] 0x813fcd1f975f420917bc9975feb2627dc077ec022e06e3e80c013fc92f9c897bc917df7f4036f4432f0637ec02de0c004ff []) (by decide +kernel)⟩
def e279 : PLift (Excluded (lightStep [3,2,8,7,6,1,5,4])) := ⟨verify noneChecked _ (.br [1] 0 4 [25002307,18196291,12304963,13886531,32249925,163653] 0x813fcc9f34e13ef6f4408977ff32c27dc077ec02360ce3e80c013fc8577c897bf7f40377480a9f37370c37ec02ee18004ff []) (by decide +kernel)⟩
def e280 : PLift (Excluded (lightStep [3,2,7,1,8,5,6,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [28120387,16498755,22325827,163651] 0x813ff2b5535f410d52bc9976c956ee7dc077ec024a55f2b150013fca2fcc917ec956ef5f4137f4034b5537ec02be06004ff []) (by decide +kernel)⟩
def e281 : PLift (Excluded (lightStep [3,2,7,1,8,6,5,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [29164867,15454275,22325827,163651] 0x813ff2f4535f410d13bc9976fdb2327dc077ec024e45f2f050013fca2fcca97ac917ef5f4137f4034f4537ec02be06004ff []) (by decide +kernel)⟩
def e282 : PLift (Excluded (lightStep [3,2,7,6,1,8,5,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [26553155,13886019,23893059,2776387] 0x813ff374a0e9b576f420c937c8d6de7dc077ec02564af370a0013fccab5c897de5ec0f7f400d9b57574a37ec026e94004ff []) (by decide +kernel)⟩
def e283 : PLift (Excluded (lightStep [3,2,8,1,5,7,6,4])) := ⟨verify noneChecked _ (.br [1] 0 2 [27602243,8584515,22843971,8077891] 0x813ff3f410ad69c956dc897dcad6ae7dc077ec025256f3f010013fc857dc897dca17ecad6af7f403535637ec02a62e004ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c98 : PLift (Block (repChunk 98)) := ⟨block_sound (addChecked e273.down (addChecked e280.down (addChecked e281.down (addChecked e282.down (addChecked e270.down (addChecked e271.down (addChecked e269.down (addChecked e274.down (addChecked e272.down (addChecked e283.down (addChecked e275.down (addChecked e268.down (addChecked e276.down (addChecked e277.down (addChecked e278.down (addChecked e279.down noneChecked)))))))))))))))) _ 0x977795276c9a12f689774ab6baaa5000000003dd05ee82f7417ba0bdd05ee82f7417ba0bdd05ee82f7417ba080001ee900000000000001ee900000126df5d5049aff7447ba20000000000000000000000000000007ba40000000000000000035d49ee8800000000000016e94 [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.done 6,.done 7,.done 8,.done 9,.br [1] 0 2 [25509187,16498755,23890499,1210179] 0x813ff3f410b565c917dca976ca56ee7dc077ec024a5af3f010013fc9575c917dc897dcb566f7f4034b5a37ec029636004ff [],.done 10,.br [1] 0 2 [26553667,16498755,23892547,163651] 0x813ff3f410a17dcb56ac9975fdb2327dc077ec025e42f3f010013fca2fcc917dc956dca17ef7f4035f4237ec02be06004ff [],.done 11,.br [1] 0 2 [28120387,12241219,22325827,4421187] 0x813ff2f453574a36f420b972c8d6de7dc077ec025e44f2f050013fc92f9c897df6f4237f403674a35f4437ec02de0c004ff [],.done 12,.done 13,.done 14,.done 15,.br [3] 0 1 [17481027,8518083,24429699] 0x1fb60bbb228a56f4b26bff2a0f53548069f67ec137f4023f0302aab4827ffdb228897f73f8037f4035354b5554aff005ed82 [],.br [3] 0 1 [17481027,12710339,20237443] 0x1fb60bbb22b9b648956f7f2a0f73508069f67ec137f4023f0300aaf4827fc897f7db22b3f8037f4037350b7550aff005ed82 []] (by decide +kernel)⟩
def c99 : PLift (Block (repChunk 99)) := ⟨block_sound noneChecked _ 0x97744bba45dd12f6897744bba15bbeb429175c8bae85ebeb48f5a27ad1285ebb362f5a440000a5d5eb50a17ac8bb645dbeb44e9b150bae85d742eb9176c8bb645db [.br [3] 0 2 [28056899,13885763,27422083,12646851,25769155,26500227] 0xa93773fc025fc1342d8f57c0b53d0b51d0fb4e84c1bbf3f8002937752c8fa1f0cc13ff3f8035fc0353d0b56c8a7f800a4dd []] (by decide +kernel)⟩
def c100 : PLift (Block (repChunk 100)) := ⟨block_sound noneChecked _ 0xf74475a47ad1295ab0ad780003dd1085eb45d9a17ac2b6e85ebdb48a175fdd09ee8412eefba408bda25ed12ee917740000a5d5 [.br [5] 0 1 [27539267,12710339,26887811] 0x913f63fc435fc0246cccb9754ad6d76dc07c4aacd1bd4917f4113f4b575766c0f5fc00917f4a17df6fc036ec0abf04044fd [],.br [5] 0 1 [8516547,19068547,22840643] 0x813ff3f420e13efad624c9b5f72d04c2bdf7ec027f4433f020013fcc5b5f76c077f400c13ffad624000037ec027e84004ff [.br [] 0 16 [233642059,226835271,179946179,182288773,49473609,84080529,175965323,45525507,35278663] 0x0 []]] (by decide +kernel)⟩
def c101 : PLift (Block (repChunk 101)) := ⟨block_sound noneChecked _ 0x56bc0001ee88bb488976c4bb615b700006da454babae8af7427ba108bda55ad42f6fba210bea85f522fa956d6ed0a45dddb42eda142b7615bb [.br [3,13] 0 1 [15982659,18144643] 0x7ef80ecea4c4a55fae84dcf400187feeb90f48adfee80408bfdef009ff00cce44f4aa5c8a55f4ea4fc6c4b9c897be00c17bcc17be95e966fc13168c4a37bb3e8437f402168d4417bf1a8c5c93af3f8037f403168c4a17bf3e842ff00105ef [],.br [5] 0 1 [19584643,8516547,22324547] 0x813ff3f4239d624b17d4c9b5f52d14c2bdf7ec027f4433f020013fcc5b5f56c177f400c13ffad624000037ec027e84004ff [.br [] 0 6 [227351365,228932163,184139971,182288771,175203523,49473603,84080519,41815045] 0x0 []]] (by decide +kernel)⟩
def c102 : PLift (Block (repChunk 102)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c103 : PLift (Block (repChunk 103)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c104 : PLift (Block (repChunk 104)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e284 : PLift (Excluded (lightStep [3,2,1,7,8,6,4,5])) := ⟨verify noneChecked _ (.br [4,14] 0 1 [28264963,14741955] 0x7df80000001e9530685fdcf400287f00000e9d94fde80408dfddf000287f9ff0000000fde80000009f7200000177e033fc033fc025fc230f8532b890a27efd4a975f4133f803bfc032b8906a5af2f8135fc033f800a17efd5a927f8000000 [.br [] 0 4 [125600131,94309893,125280259,15454275,14741955] 0x0 [],.br [] 0 1 [85467075,117731203,14938179] 0x0 [],.br [2] 0 2 [219848259,256305667,112567427,82432195] 0x3fda81cbfa01af6a05feec07e9c94d8f413fa76437ed40ebcaa12054ff17ec0b6fc80ccb817dff403af2a84106ff7f9c84d9f403b2e8476fe807fda80b7f402fda81b7e807ddd80 [],.br [15] 0 1 [248238147,101986179] 0x18685f8bfe0031a17db4f4a64bf10d87c2821a17f2d79019696bc5276261a96f25f081d49cbcb5e4094a5af2df806c3e1430d0bf7f7a005a277e297b092f8508685f92fc4349e94 [],.br [2] 0 1 [152739523,189196931,77853763] 0x3fde80efbd01af7a01beec0f69c95d8fc11fe4a877ef406bcea0ffa50337ec0b6fe804cbc16dffc01af3a80104fff79c85d9fc01b2f8436fe8077de8097f406fde80b7f8035dd81 [],.br [] 0 1 [223427267,252079875,78173635] 0x0 []]) (by decide +kernel)⟩
def e285 : PLift (Excluded (lightStep [3,2,4,1,8,7,6,5])) := ⟨verify noneChecked _ (.br [1] 0 4 [29035077,21673285,14012739,10873155,1334851,6579779] 0x813fc459d4e13bc000000a9ef7b4127dc077ec01079e045dd4013ff7b41000000a17dc455ef7f400069ef7ec000abd804ff [.br [5] 0 2 [122205635,126433987,196498947,162682755,80081219] 0x12c5d7cb76021b175c9227fccbb31da764334ecc48353d9255fbf36e03bc82bf794569245ff2089fff6b4136dd80ed3b21059fa9bcaaa4162ebef20afb6ec042c5d7b4e8a5044ff [],.br [5] 0 1 [227096003,261510659,115401667] 0x1285f78a76621a17dcd027fccfb11daf6026b175c972db9a15fbe3ee03bd823f7b4469a05ff3009ffd7b4132dd80ed7b01051fe9bdaa24142fbef608f97ec04285f7b5e825804ff []]) (by decide +kernel)⟩
def e286 : PLift (Excluded (lightStep [3,2,1,6,8,7,4,5])) := ⟨verify noneChecked _ (.br [5,7] 0 1 [30888451,11064771] 0x369d3caf28d6f20c9e0cddf009ef4017953c922de8daccae28169d3def00cde04ddf00609bf17553c962cbbc085a74dd7e223fc435fc017a50c3a15f4bca02a1dfc4ab76f413d7a203235c5a5cf5fc036fc032f820917ef4dca074a9d5f88 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c105 : PLift (Block (repChunk 105)) := ⟨block_sound (addChecked e286.down (addChecked e284.down (addChecked e285.down noneChecked))) _ 0x4ef92f36bd2809ef04efa275f5d49de84ef4277a1013ee4bcdef4822f95574baea445f2eba93bd1000000000000000000000000000000093b6000004fd827ec13f609fb [.br [7] 0 4 [30164867,28068739,18340867,18144643,15974467,9686083,6902467,6968131] 0xca76f3bc83178532b89377c027bd004e56f34897b36933b8804a76f7bc03378132b89377c01826fc4d56f35892ef02129db [],.done 0,.br [7] 0 2 [28199683,22402179,15843523,679747] 0xea72f3bc831b89347c6377c027bd006e52f148d7936d33b8806a72f7bc031b89377c0357c41826fc6d52f158d2af0a1a9cb [],.done 1,.br [1] 0 2 [29037123,21671235,11915587,4484675] 0x813fc5d8942d8d4159d40a9ef7b4127dc077ec01079e05dc94013ff7b410159d4455ec5d4af7f400069ef7ec000abd804ff [],.br [1] 0 2 [33227331,18521411,10873155,4486723] 0x813fc55954259d4d137c0a9ef7b4127dc077ec01079e055d54013ff7b410917dc259d45556f7f400069ef7ec000abd804ff [],.br [1] 0 6 [25901639,17481027,16105799,22844483,19704899,7489349,294467] 0x813fc459d4e92bf4b5500a9ef7b4127dc077ec01079e045dd4013ff7b4102a9aca96dc455ef7f400069ef7ec000abd804ff [],.done 2] (by decide +kernel)⟩
def e287 : PLift (Excluded (expandState (lightStep [3,4,2,1,8,7,6,5]) true 4 11)) := ⟨verify noneChecked _ (.br [3] 0 1 [150390083,101399683] 0x3cfe00e9fc01a3f801f75417eea823b26ca0000035ef407cea020236eb33e83367e044cfc0cd7fc003857f4000007f6a82d9fc01b3f02008dbaf4fe00244dd6cfe00a7f803cea82 [.br [5] 0 8 [1539248197,1062523653,1604415877,1320784515,1320006147,1135163077,685167939,683865543,912135685] 0x1ff2aa2cb2f0335f2aa25f4f4936728aeda4f491feaa829a2f4d36c3c2c9b0f0f3eb9e8023957f76f24addbca2bb7d3924f6ea2389941ff23957f76cbc0cdb4f4937f2aa202b1f4f6f2cacd9ca2bad978197f2aa2b794575b4f492da7859fcaa82 [],.br [5] 0 3 [2140492035,1063314307,2055401923,1670977221,686220611,913188355] 0x1ff6a828b0f0f35f6a825f5f41367688eda5f411beea829a3f4536c7c0cefcaa8bff0ac233857f76f648ddbda23b7d7904e6fa238d901ff33857f72cbc0cdb5f4137f6a8202a1fcf6f6c8cd9da23a59f8197f6a82b7b4475b5f412daf819bcea82 []]) (by decide +kernel)⟩
def e288 : PLift (Excluded (expandState (lightStep [3,4,2,1,8,7,6,5]) true 4 7)) := ⟨verify noneChecked _ (.br [14] 0 1 [82174275,101334659] 0x6cde08c9bc1143f92136f447cdf00000001b2792049aba892977fd97059b76231ef402115b5d9bc1113f8200000051ff40c7bd004c93fc494bbfecb82b3782000000f37c024de88 [.br [] 0 20 [1021690185,680917315,680590277,1018071565,687579279,309610309,305221059,308220943] 0x0 [],.br [6] 0 1 [1958863299,842927619] 0x1c47e18c92f8224c1e78755fc03445e18f05fc01e69e88ff27c02247e28d90f863cc9e480dad79436a9e7d792e4b595d18f8e7a035e5f10d31786364be08d657c435c5e100ce93bc36a9e7d6d2a6ac97c11447e18a62f0c715fc03f93e01e49e88 [],.br [6] 0 1 [1422256451,846857859] 0x1c4fe08e13f8224c9e68741f86344de08e07fc00b795e5f01fc42647e28d92f8238c9e580d8d7d43629f7d7b2e0b59dd08f01f8435edf00d33782364be08d677c035cde000cc93fc3629f7d6f2a2a497c3144fe08a66f04701f86380fe20b595e5 []]) (by decide +kernel)⟩
def e289 : PLift (Excluded (expandState (lightStep [3,4,2,1,8,7,6,5]) true 4 14)) := ⟨verify noneChecked _ (.br [7] 0 1 [83214659,102375043] 0x6cde08c9bc11e3782018afad4ff4000000132f92366f04293535d9cc13ef2a2818b7a8615fd022beb9378200000079df000c2bfa5897df677046cea0ab3782000000e77820115f5 [.br [] 0 20 [1021690185,680917315,680590277,1018071565,687579279,108283717,103894467,106894351] 0x0 [],.br [6] 0 1 [1691738435,841625219] 0x1e45e18c927923445e187d57c02641e78f857c008355f5f52fd02245e68d907963f55f000fa57943e89e7d59ae4b517d1821957f7567f10d917863649e48d45fc43547e100ee13bc3e89e7d4daa6ac93c91645e18a23f0c7957c03cabc108155f5 [],.br [6] 0 1 [1154869571,845817475] 0x1e4de08e93782344de087c17862649e68e877c009f95e5f817c42645e68d927923f05e180f857d43e09f7d5bae0b51fd08f81784356ff00d937823649e48d47fc0354fe000ec13fc3e09f7d4faa2a493cb164de08a27f047817863c0be209d95e5 []]) (by decide +kernel)⟩
def e290 : PLift (Excluded (expandState (lightStep [3,4,2,1,8,7,6,5]) true 4 2)) := ⟨verify noneChecked _ (.br [3] 0 1 [218006531,100761027] 0x11157dc9f8101455f4982ff9305fff0f8300000031ef4074ee020236eb13e83008bbaa11771c7fc001857f4000007d7d00022afbb3f02008dbafcfa00b3f0201157d1055f5105ff [.br [5] 0 3 [1061990979,1537700099,1136203459,752522371,192397571] 0x1fd3d201055dc75d3d2004359640ac7d301359649345ff415592401d7514075d07e39e8021957f76724addbca2b818d6592d91fcc9145ff21957f401577100359677d3d2000b1f4f672cacdbca2b802aee37d3d200163e9803596401aea29145ff [],.br [5] 0 9 [2140737731,997638919,2072473861,796753987,1670977223,795451587,729006467,753837063] 0x1fd7d005075d075d7d0004259e40a87f301259e4d305ff41459a4019771ef4f483fd1d4031857f767648ddbda2381896793d81fccd105ff31857f441577100259e77d7d0000a1fcf676c8cdbda238822ee37d7d000143f980259e4012ee2d105ff []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e291 : PLift (Excluded (lightStep [3,4,2,1,7,8,6,5])) := ⟨verify noneChecked _ (.br [5,14] 0 1 [15065411,27940483] 0x7df8000000c1e58d9f400347d0287f00000e9da8fde80414bdddf009ff0000000fde80000000287f9eb420000177e033fc033fc025fc430f8a0a57d4a27dfdaa2b5f4233f803bfc03178a32f8235fc033f800a17dca27dfdaa2a7f8000000 [.br [] 0 8 [125796359,94051461,94248453,124428931,15778755,15065415] 0x0 [],.br [] 0 1 [85016003,118382083,14738371] 0x0 [],.br [6] 0 3 [265102403,260583109,112314821,112511811,197289861,193359619] 0x14147d148bee95d454b027fa1145d03aaca0151f4b32dbf78e8acf4d13beaa28f2bd89605ff2809fe10d1f40aaba80547dff39100917df3d7446faa8a0917dc4147d0155d5404ff [],.br [15] 0 1 [247849283,102375043] 0x359f408bfe01867d01b4f5464bf20d87c51967d00cbaaae6a7a1cd5745d6752325f101d559591bc5196fc0361f14759f40bfbd002d137f357d066aba292f8a259f4092fc8349ea8 [],.br [6] 0 1 [197797571,260402435,45140931] 0x39ff00cf55152279a1df5c14cff20d87c31b6fc03dc5657f8a8adf4d13beaa2bfcc467bea82f75495a77c0365f046dbf00f7d5042917df7d74467aa8abeaa2a9ff00b6f8239eb82 [],.br [] 0 2 [219168709,256857091,252337795,82109251,77720003] 0x0 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e292 : PLift (Excluded (lightStep [3,4,2,1,8,6,7,5])) := ⟨verify noneChecked _ (.br [4] 0 1 [16105795,9091715] 0x33fc033fc02179634fc8000001857d7b9e04000027f4233f803bfc00000035fc0357d033f80000003bbe03bae0a7f8000000 [.br [] 0 16 [100598799,123441291,120498695,92946051,16040777,10611141,8780101] 0x0 [],.br [3] 0 1 [218006531,100761027] 0x11157dc9f8101455f4982ff9305fff0b8b01b56b71ef4074ee020236eb13e83008bbaa11771c7fc001857f436ad6fd5d40022afbb3f02008dbafcfa00b3f0201157d1055f5105ff [],.br [16] 0 1 [179691843,101334659] 0x385e58e0bcb107fc0192f6c685f50c87c51b17920eda92ea47d1d497a5c5f52342f28767f4099bc3191f82362f24717f40e8fc801e92bf527e86a4bd291f92285e58a17d4305ed8 [],.br [3] 0 1 [150390083,101399683] 0x3cfe00e9fc01a3f801f75417eea823b664bac7ac35ef407cea020236eb33e83367e044cfc0cd7fc003857f75af487f4ac2d9fc01b3f02008dbaf4fe00244dd6cfe00a7f803cea82 [],.br [5] 0 1 [245752131,106567299] 0x355f4088bcb1857d00d4a5ec8ff10c8bc91b2f823aafa01e15f5ce8d939d2b2b8fe841a95bd31297b93782365f04655f40e9fc002a96df3a764674aca93f82255f40957921894bd []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e293 : PLift (Excluded (lightStep [3,4,1,2,8,7,6,5])) := ⟨verify noneChecked _ (.br [1] 0 2 [30093635,21804611,11717187,3493187] 0x823fc451df9be40000000a1ff7bc027dc04475d4059ec455dc023ff7bc0000001a37d0465f4051fc455df7dc000cbe808ff [.br [5,7] 0 1 [250331203,162813827] 0x7b5e41975c074d790035dd42268eff93e422dba0ed972142fa29b69c849967b825fd8226aee0577536eb8091397d04bbb848a7ff6d7906ca22bb75c06daf2040e5f415dd42d9ba996dc07cdb80bfaf80996e63b4dc8669b9890687f24b3fa4161ff7915580de54ff5d005537d36db80ed372101bca80b375bcdf806f22abb6dc046cdd4037553daf80 [],.br [5,7] 0 1 [183226435,227825539] 0x7bde01d7bc034f780031df43268aff4bc826dba0edd701427a69b79c04d966b821ff8326aae0477d36eb8099395d043bf868a77f6f7806ce20b975c86def0060e57411df42d1be914dcc78fb80b7ef8099ee23b5dc04f66ea16edb43433fa6061ff7b145809e74efdd007437d32db80ed7701013ce80a37db8ff806f628b97dc0468df40275d35ef80 []]) (by decide +kernel)⟩
def e294 : PLift (Excluded (lightStep [3,4,2,1,8,7,6,5])) := ⟨verify (addChecked e290.down (addChecked e288.down (addChecked e287.down (addChecked e289.down noneChecked)))) _ (.br [4] 0 1 [16105795,9091715] 0x33fc033fc021f8600000000001857d7b9e04000027f4233f803bfc0000000000035fc033f80000003bbe03bae0a7f8000000 [.br [] 0 4 [100271747,121604099,98505731,124690947,15843779,8780099] 0x0 [],.done 0,.br [5] 0 1 [179687747,105526915] 0x3d3f20c97c11a4fc8369f1448bf30d87c5130f8e3a8fb01655f5de4d53bcaaabcde8448be30fd7e01f57c0365f046d3f20f97c000b175f797546f2aaab2f822d3f20b4f8a000000 [.br [] 0 2 [933172227,560965635,15778755] 0x0 []],.done 1,.done 2,.done 3,.br [5] 0 1 [244699459,107619971] 0x3d7f00887c71a5fc036bf0448ff10d8fc11d4fc83e8fa01e15f5decd13bdaa2b8fe8448fe10edfe01d57c8325f046d7f00e9fc000a17df7b7446f6a8a93f822d7f00b5f82000000 [.br [] 0 4 [935003267,934224899,628074499,559847939,83149635,13750723] 0x0 []]]) (by decide +kernel)⟩
def e295 : PLift (Excluded (lightStep [3,4,1,8,7,2,6,5])) := ⟨verify noneChecked _ (.br [1,4,14] 0 1 [28125763,15388995] 0x1f7e03275539765367d001d9340a1ffe2b481d8b72715115a3777c027fc03b76105d4b7f7a03e2b483a96ddf80244df8ff08d7f004d645dad2205c5edbb20f6c86245df044df255dddbf000565dd7f00245dfdbb20afc081137c823fc5592c251bc1517f7bc027dc0417934069f455d2c023ff7bc00169b4051fc465f41593f7dc000cbe808ff []) (by decide +kernel)⟩
def e296 : PLift (Excluded (lightStep [3,2,8,1,6,7,4,5])) := ⟨verify noneChecked _ (.br [5,13] 0 1 [28791299,22066627] 0x2ba95ccd4ad6f20d2d2adcf400ba55d416bf4cacccc4a0ba959ff00def00dcf40d6d22aff800b655d456ab9c902ea55d762b2f42b5fc026fc403a9542a9d7d6a2b6f4232f02832b57574282a9d76fc035f40b5fc00917df4d4aa5e8555d8a []) (by decide +kernel)⟩
def e297 : PLift (Excluded (lightStep [3,4,1,2,7,8,6,5])) := ⟨verify noneChecked _ (.br [1,3] 0 1 [32186691,18275587] 0x204ff15655096751555da9dacded0201a7ddfb009fd0415755004ff215fd05675096751555ddfd00dfb002acaa013fc823fc5515c251dfabe800a1ff7bc027dc0457554059ec5555c023ff7bc01937d0251dc565745555f7dc000cbe808ff []) (by decide +kernel)⟩
def e298 : PLift (Excluded (lightStep [3,4,1,2,8,6,7,5])) := ⟨verify noneChecked _ (.br [1,3] 0 1 [33227075,17235203] 0x204ff116751b52d0d655add8cded0201a7ddfb009fd0411775004ff215fd096750b6351157ddfd00dfb0022cea013fc823fc451df93f434bd400a1ff7bc027dc04475d4059ec455dc023ff7bc002a1bdab6d0465f4455df7dc000cbe808ff []) (by decide +kernel)⟩
def e299 : PLift (Excluded (lightStep [3,4,2,8,1,7,6,5])) := ⟨verify noneChecked _ (.br [1] 0 4 [29166147,22713667,23962179,27929923,12972355,8715075,3296835,5461059] 0x823fc451eca27bfcbaa00a1ff7bc027dc04071f4259ac455ec023ff7bc03eba439b630069f4269b4051ff7dc004ab5808ff []) (by decide +kernel)⟩
def e300 : PLift (Excluded (lightStep [3,2,8,1,7,6,4,5])) := ⟨verify noneChecked _ (.br [1] 0 6 [29164869,22391107,8584519,24937029,27004483,4938307,6517317] 0x813ff3f410a17dcb17afd72300d17e7dc077ec025e42f3f010013fc0d17ca2fcc917dca17ef7f4035f4237ec02be06004ff []) (by decide +kernel)⟩
def e301 : PLift (Excluded (lightStep [3,4,2,7,8,1,6,5])) := ⟨verify noneChecked _ (.br [1] 0 4 [31265349,23767363,19574083,11912515,2452803,12776003,1203779] 0x823fc469b4251ec9277c0a1ff7bc027dc04071f41596c46db4023ff7bc03ab650069f4251ec16974051ff7dc002aad808ff []) (by decide +kernel)⟩
def e302 : PLift (Excluded (lightStep [3,2,7,1,8,6,4,5])) := ⟨verify noneChecked _ (.br [1] 0 4 [22907203,28648771,15454277,29099587,22325827,163653] 0x813ff2f4535f410d13bfd72300d17e7dc077ec024e45f2f050013fc0d17ca2fcc917ef5f4137f4034f4537ec02be06004ff []) (by decide +kernel)⟩
def e303 : PLift (Excluded (lightStep [3,2,7,8,1,6,4,5])) := ⟨verify noneChecked _ (.br [7] 0 2 [32458755,18274051,13683139,2709187] 0x8a37f2b4ab5744b6bc8377c027bd000e17f74c84cab5f2b0a80a37f7bc0377c036b48b57449926bc0d17f75c82ef08028df []) (by decide +kernel)⟩
def e304 : PLift (Excluded (lightStep [3,2,8,1,7,4,6,5])) := ⟨verify noneChecked _ (.br [1] 0 2 [23961923,8584515,29099587,5462595] 0x813ff3f410a17dfcb2b01d0bc9575e7dc077ec025e42f3f010013fc0d17c151bca2fcca17ef7f4035f4237ec02be06004ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c106 : PLift (Block (repChunk 106)) := ⟨block_sound (addChecked e302.down (addChecked e303.down (addChecked e296.down (addChecked e304.down (addChecked e300.down (addChecked e297.down (addChecked e298.down (addChecked e293.down (addChecked e295.down (addChecked e291.down (addChecked e292.down (addChecked e294.down (addChecked e301.down (addChecked e299.down noneChecked)))))))))))))) _ 0x77a4000000000000000002bd5000000000000002b7a00000ade956b50bd6a5ab0ade9176c2b7a85eb0ade9176c2b7a000000000000013be49d70000027bc13bfaea8ef44027bf5d51de9044f5aa6ac0000000000001275c13ee09f704ef80000000009ef04eff7a2093b68be500006ba9113b609f7 [.done 0,.done 1,.br [] 0 8 [29035075,22582725,32057543,21673285,20432393,30824707,25459591] 0x0 [],.done 2,.done 3,.done 4,.br [1] 0 2 [25002307,10744387,30682179,679747] 0x813fcd1f975f420917bfe72600d17e7dc077ec022e06e3e80c013fc0d17c92f9c917df7f4036f4432f0637ec02de0c004ff [],.done 5,.done 6,.done 7,.done 8,.done 9,.done 10,.done 11,.br [1] 0 2 [29166147,22713667,15065411,163395] 0x823fc5516c251ecb275c0a1ff7bc027dc04071f43594c5556c023ff7bc03cb270251ec069f436954051ff7dc004ab5808ff [],.done 12,.br [1] 0 2 [25002563,27929923,8715075,5461059] 0x823fc451ecaa6bf4b5500a1ff7bc027dc04071f42d8ac455ec023ff7bc002a9af93730069f42e8b4051ff7dc005a95808ff [],.done 13,.br [1] 0 2 [23962179,25836867,11912515,5397059] 0x823fc451ec269b49277c0a1ff7bc027dc04071f455d2c455ec023ff7bc03ab650069f41697456d34051ff7dc002da6808ff []] (by decide +kernel)⟩
def c107 : PLift (Block (repChunk 107)) := ⟨block_sound noneChecked _ 0x1de82ef4177a0bbd0409fb04fd9175fbd11de8863e1f7a410bd6a5abb7451175c4b6e45d742f5a96af5d4425af000077a208bb685eb22ed9176c4b6e85ebd7516ba490bae85d722edf7a13bd09de84 [.br [3] 0 1 [13949251,27422083,25769155] 0x1dbe0b3fc025fc1035177a3f0b5bc08261f400000c1bbf3f803bfc002d177abe08c13ff3f8035fc00261f66ec927f8056f82 [.br [] 0 6 [192643269,191801411,215783941,214807043,95896837,94594435] 0x0 []]] (by decide +kernel)⟩
def c108 : PLift (Block (repChunk 108)) := ⟨block_sound noneChecked _ 0x3ad1209ef04fbdba9013de000044f5a17ac13ee85ebd7492175c2b77d68504eff5a448bda09ef04ef91774000156a9 [.br [3] 0 2 [18005317,13226435,8518083,19713155,23389315] 0x1f760bb722bd5a87e6a0c1a9776b4880a9f67ec137f4023f03012b776b488827fc917f73f8037f4001a9776d48aff005dd82 [],.br [5] 0 2 [18003779,21681539,8516549,24421443,19711619] 0x813ff3f420e13ecd3b580000372d040b1fb7ec027f4433f020013ff76c040b1fb7f400c13fcd3b5bb76237ec027e84004ff [.br [] 0 2 [227494659,91919427,183869571] 0x0 []]] (by decide +kernel)⟩
def c109 : PLift (Block (repChunk 109)) := ⟨block_sound noneChecked _ 0x13de0000ef4277a1013efde8412d7dba2bbd1015bb46f5056ec8bda09efef44217d50bea45f504fb896ec13f609fb [.br [4] 0 1 [10613443,14584067] 0x37f8023fc206b56b2f813f7a008577fd5a148377f7f4023f823ff8008577c827ff7f4033f8005b56bd7a13d4a96ff0000000 [.br [] 0 4 [134152195,132055299,92242947,89566467,11066051,10613443] 0x0 []]] (by decide +kernel)⟩
def c110 : PLift (Block (repChunk 110)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c111 : PLift (Block (repChunk 111)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c112 : PLift (Block (repChunk 112)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def e305 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 3 8)) := ⟨verify noneChecked _ (.br [4] 0 12 [228471555,253147401,230494851,232596101,107629381,101219267,103504451,250708169,183484425] 0x35ef001233d787bc0058cf58b19ebc8dc481121fe0ef8401396b4272c79388540153d8e09ff0233d628a7ec54cf581297bcbde003827fc50afde4e6140467ae5ef0000a5ec919eb []) (by decide +kernel)⟩
def e306 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) false 5 0)) := ⟨verify noneChecked _ (.br [4] 0 9 [79337795,97987079,125796357,83462341,119386243,36199367,80144645,78108675] 0x1252f6294bd8633d618cf5e0dc482243fc3be1009cb5a272c7a710a8854f6304ff8233d6314fd8533d6094bde3de00304ff8c2bf7a730a04a5ee3dc08119eb []) (by decide +kernel)⟩
def e307 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) false 14 9)) := ⟨verify noneChecked _ (.br [4] 0 3 [120200003,121647043,85228423,72935875,122235587,68418629,78664645,76575683] 0x1a32d7cf7020411fe18cf5e8dc480243fcbbe11af7802a72c7a710a8854f6104ff8011fe314fd8533d6294bdebde00104ff842bf7afb801465aebdc08008ff []) (by decide +kernel)⟩
def e308 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) false 3 0)) := ⟨verify noneChecked _ (.br [4] 0 6 [100402051,110031107,96408067,120952965,114155651,40520517,114532421] 0x3bde018f7800633d618cf5e8dc482243fc3be1009cb5a272c7a710a8054f6304ff8233d6114fd8533d6094bdebde00304ff842bf7a730a57bc02bdc08119eb []) (by decide +kernel)⟩
def e309 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 5 0)) := ⟨verify noneChecked _ (.br [4] 0 3 [190751043,167184963,145152323,101284547,217680003] 0x11297bc9cc2814a5ec18cf58319ebc0dc481121fe0ef8401396b4272c79388542153d8609ff0233d618a7ec14cf581297bc3de001827fc30afdece614b398501297b10a5ec119eb []) (by decide +kernel)⟩
def e310 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) false 12 9)) := ⟨verify noneChecked _ (.br [4] 0 4 [118504393,86269829,88371077,109736775,115950275,107137347,100792519] 0x33fe00a9cb18c11fe38cf5e8dc482243fcbbe11af7801852f78710a8854f6304ff8811fe314fd8d33d6294bdebde00304ff842bf78fb8047fc02bdc08408ff []) (by decide +kernel)⟩
def e311 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 12 17)) := ⟨verify noneChecked _ (.br [4] 0 1 [259132227,218398595,176714691,235010243] 0x39ff001e33d6b4e58c3047f8719ebc8dc481121fe6ef846def002e33d78388542153d8609ff0811fe18a7ec34cf58d297bdbde001827fc10afde9f7001c67ae9ff00b7b810408ff []) (by decide +kernel)⟩
def e312 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 14 9)) := ⟨verify noneChecked _ (.br [4] 0 1 [184729411,152370051,209209795,143782595] 0x1d196b1413fe5827fc1047f8b19ebc8dc480121fe6ef846def005a72c79388542153d8209ff0011fe38a7ec54cf58d297bdbde002827fc50afdedf7000827fcd196b97b810008ff []) (by decide +kernel)⟩
def e313 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 1 9)) := ⟨verify noneChecked _ (.br [2] 0 1 [117276803,235044419] 0x3dfd00525ed1a7f400d027f992a6bf8f8402535bbaee8264ea112417ff27ec0b6fc80992b6bcff403d77410546f764fa01141bfc24b5bb6fe8075fb0097ec06dfd0097e805804ff []) (by decide +kernel)⟩
def e314 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 2 0)) := ⟨verify noneChecked _ (.br [1] 0 1 [217940227,100826947] 0x112b6bcbf20414adac1037ec6d497034eb3feea00113fc8036758bea0604bda5097b41a03ff000dfa089fe7eba88012779042ff3fb5640095b5edf902b7e40812b6bf7e800006fd []) (by decide +kernel)⟩
def e315 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 3 11)) := ⟨verify noneChecked _ (.br [2] 0 1 [150897283,100892227] 0x11296f3252de14a5bdf6948fed2913342be1525bfe6908e8ee103c17f484b5a4095b5a12b69d7fc006887fc344f7e8fe000c13fe04a5bc095b5f6d59124ada81296fa7f803cd291 []) (by decide +kernel)⟩
def e316 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 5 15)) := ⟨verify noneChecked _ (.br [6] 0 1 [245342211,106975171] 0x3d7f0053d217a5fc01f9fc048ff200352d7d4fd00f14f580b8672190ffb5cc47aaea27f3e80edfe0025a5af6bf800299eb0150de0a27bcd52ddef569424a5aed7f0002a5afd3f80 []) (by decide +kernel)⟩
def e317 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 6 8)) := ⟨verify noneChecked _ (.br [7] 0 1 [182435843,102784963] 0x11696b13539615a5ac5d4e59b696b4b525607a52d0f485e44e341553b7fd48572ae924f3ee003539605a5aff5f800aa9dbcabe404527bc552ede4563406a72c1696b42a7ac9a9cb []) (by decide +kernel)⟩
def e318 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 7 17)) := ⟨verify noneChecked _ (.br [6] 0 1 [115318787,144732099] 0x3dbf00eb7e01a6fc00d54f5ccbf60da7e8134fd809b4f580f82730d2f7b4cd448b535f5be003153d7b6fc0369fa002d9ab01d05e0b26bcc32bdef16d423a4aedbf0003a4ad8a9eb []) (by decide +kernel)⟩
def e319 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 12 10)) := ⟨verify noneChecked _ (.br [1] 0 1 [117407747,201621315] 0x15256b8bf207c7fc001027f95266b034ab66121fc112fd8034779bee03b7ec00e93b495276b0009fe0897ecf42f681257b042bf67495b72fe806dfb0097fc005256b5499ac004ff []) (by decide +kernel)⟩
def e320 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) true 14 16)) := ⟨verify noneChecked _ (.br [7] 0 1 [117407747,171990979] 0x39ff00e3fe0095a4ac394f5f87f209afe81b6fc00eb4a5e8ce140c53f7d248d74ee82787e200a53d7b6fc038ff800629fbd3be007827bc312fde8d61496fc829ff00e1fc80529eb []) (by decide +kernel)⟩
def e321 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) false 1 9)) := ⟨verify noneChecked _ (.br [2] 0 1 [107661891,43365507] 0x3bfa018fe80140bfe495b5f8fa400a6b77bb809a7508f3ec030fd816bf202897b46ff403eee02051bdda7d00841bfc096b76bfa01efd0057f402bf402805ff []) (by decide +kernel)⟩
def e322 : PLift (Excluded (expandState (lightStep [3,2,1,5,4,8,7,6]) false 2 0)) := ⟨verify noneChecked _ (.br [1] 0 1 [83722563,33718083] 0x3bfa018fe80040dfb36a4b834eb3edec0044ff201b3acbea07afc814bf20746a4b800dfa113fc9115de093bc842ff366b48ebfa01afc8157f40100bfe006fd []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e323 : PLift (Excluded (lightStep [3,2,1,5,4,8,7,6])) := ⟨verify (addChecked e321.down (addChecked e313.down (addChecked e322.down (addChecked e314.down (addChecked e308.down (addChecked e305.down (addChecked e315.down (addChecked e306.down (addChecked e309.down (addChecked e316.down (addChecked e317.down (addChecked e318.down (addChecked e310.down (addChecked e319.down (addChecked e311.down (addChecked e307.down (addChecked e312.down (addChecked e320.down noneChecked)))))))))))))))))) _ (.br [1,2,3,4,5,6,7,12,13,14] 1 1 [14925891] 0x329eb329eb000001696bcd215ddd0400000129ebcd614000004a7adf3e233bc4393ea3abe43b0e67b36533b843bbc43b1e6277885cf88208ff000001a95b0487fdf30100000209ff008ffdf70000000023fcca7ac000025fd036fc02acf4777412efb004a7af358500000129eb8a96b8ff20d7f0093f60d7311adda48fe2000000f5694152d6000033fc033fc016a52c000027cc47b76133f803bfc00000027f8000000208ff319ebc6e240487fce21502a7b209ff008ffdf700bdc08023fe4a1bc4a1bf97e81525ac000027f4104a5bc00003b5e40943780000dfe0052a69a5da61496f9fb02dfd0052b69ffe0000000bfc0000000813feb5a546956eade477ec027e40c00000013ff7ec000000004ff [.done 0,.done 1,.done 2,.done 3,.done 4,.done 5,.done 6,.done 7,.done 8,.done 9,.br [7] 0 1 [115326979,35676099] 0x3b7e018df8007539745ff042fe81a9f9023d217a271a0553b7e494aeaba4939f70035397adf805a7f80154edeabe404a4f7854bb7a2b1a56fc01153d61a9cb [],.done 10,.br [6] 0 1 [78342723,47490435] 0x3b7e018df801553d725fb06a7e8129fb019d25607c1390d2f7a99a892d4d7edf001153d7adf806a7e8016cd581d05e164d790caf7b8b6a56fc001d2568a9eb [],.done 11,.done 12,.done 13,.done 14,.done 15,.done 16,.done 17]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c113 : PLift (Block (repChunk 113)) := ⟨block_sound (addChecked e323.down noneChecked) _ 0x277d13af5e9404f78277f7d10000014dd800005377be90af5422f96bd51aea4df4422f340000000000002a6ac537699cb14dd8000013f609fb [.done 0,.br [5,14] 0 1 [24104963,27277251] 0x37b91cdf20c5e28d9f4017b5116957c8a6ac8c6ccde2017b919ff00ddf00d9f4016b551695716557c846eb3c905ee45afa233fc025fc4076d4456dc4525df5c42f5f4233f80066f472f82056dc75fc033f800525dc52dcf190ba7f804be88 [],.br [1] 0 2 [33227331,22717763,2448707,8714819] 0x813fc6d9142a96c129ef534d37b4127dc077ec012f9206dd14013fc1917f5b4537b4106d52f7f4002e92f7ec005aa5804ff [],.br [1] 0 4 [33227333,20614467,12972355,8584003,19704899,359747,5527107] 0x813fc55954e13bc129ec1917f7b4127dc077ec011796055d54013ff6b4937b410a17dc5556f7f4001696f7ec002aad804ff [],.br [] 0 1 [25458563,19963331,4942403] 0x0 [],.br [1] 0 2 [26424899,10671939,24938563,5073219] 0x813ff3f440299743295ca9f340d1ee7dc077ec012b9533f040013fc9177ca17bf7f4035f480a2f3c2a95f7ec02be18004ff []] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e324 : PLift (Excluded (lightStep [3,4,2,1,8,7,5,6])) := ⟨verify noneChecked _ (.br [4] 0 1 [12972355,12225155] 0x33fc033fc021f86000003a7e81857d7a9e84000027f4233f803bfc03a7e80000035fc033f80000003abe83aae8a7f8000000 [.br [] 0 2 [100598787,124690947,9558467] 0x0 [],.br [3] 0 1 [218006531,100761027] 0x11555dc9f810155574982ff9305fff0f8318efa031cf5074ee0202b6ab13e8300abaaa15751c7fc018e7a8030afefd7d0002aabbb3f0200adaafcfa00b3f0201555d115575105ff [],.br [5] 0 1 [180326403,104888259] 0x10d45d12aaea13517494a7ea5544d03aaaa87551724f2418d45dde4d53bcaaa8a2b3a9295fd2129fb92f8200aaba80d45d22aafa2a17df797546f2aaa0555d40d45d035555094fd [],.br [3] 0 1 [148297027,103492739] 0x3cfe00e9fc01a3f801f55517eaaa23ba68baefa035cf507cea0202b6ab33e83367e044cfc0cd7fc01ae7a8070afeff2aa2d9fc01b3f0200adaaf4fe00254d56cfe00a7f803caaa2 [],.br [5] 0 1 [244699459,107619971] 0x3d7f0053aa8ba5fc01f9fc048ff10d8fc1063517724f2410d47dce4d539caaab8fe847f3e803129bb92f8204aabaed7f00fe7d000a17df39754672aaa93f822d7f00b5f823d3f80 []]) (by decide +kernel)⟩
def e325 : PLift (Excluded (lightStep [3,2,7,8,4,1,5,6])) := ⟨verify noneChecked _ (.br [4,6] 0 1 [13297987,12419715] 0x319e7cef08d6d1215967ddf008ee28219efeab8a9fd20cee08119e7ddf00cee08d6d1215967ded10ce6189de104679c823fe3fc231b890121ff6358b7bc0156d17e82cc86f3c827fc023ff6b488129f73b880121fc159777dc02f710008ff []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c114 : PLift (Block (repChunk 114)) := ⟨block_sound (addChecked e325.down (addChecked e324.down noneChecked)) _ 0x15dd000005774000015dd0aee956b50bd615dd0aee916ed0bd625bb12dd8000013bfaea814d7827bc13bf5ea414dbefa4113b689eb000000000536e09f704ef80000535e09ef04ef8a6df5d488be5df426fa10536e09f7 [.done 0,.br [1] 0 2 [28644675,9104707,23376451,5982787] 0x813ff3f410a17dfcf230996dc151be7dc077ec025e42f3f010013fc917dc151bca2fcca17ef7f4035f4237ec02be06004ff [],.br [1] 0 4 [25002307,28644675,9104709,29099587,24416835,4422213] 0x813ff3f410a17dfcf230191bc0d17e7dc077ec025e42f3f010013fc191bc151bcaaecca17ef7f4035f4237ec02be06004ff [],.br [1,3] 0 1 [33227075,17235203] 0x204ff15655685f31555d324dfded02609fbdfb009fd0415755004ff324df05675685f31555ddfd00dfb002acaa013fc823fc5515ce535c121fd9b6d37bc027dc045755583fe05555c023fd937d37bc00e535c565745555f7dc00aa2b808ff [],.done 1,.br [1] 0 2 [25002563,27929923,12972355,1203779] 0x823fc5516ca27bc121fc1a17f7bc027dc04171743592c5556c023ff6bc837bc038b6b016974369341517f7dc006aa5808ff []] (by decide +kernel)⟩
def e326 : PLift (Excluded (expandState (lightStep [3,4,8,7,2,1,5,6]) false 4 9)) := ⟨verify noneChecked _ (.br [1,7] 0 1 [73123139,111958595] 0xa25df18977c355d50d57542a5d7c6fc011751505d55425dd6d2a8a8066570917dc155d5c77c00245f708977f1bf0005955f4aa2a112ef81955c2abaa50aef8c2bbe3047f8e33ba0eaa98890fe13acbe3de008aeaa02baaa30be78c13fe2047fe3de000253b842bbf9d75002aaaf8fb8008577e3dc40408ff []) (by decide +kernel)⟩
def e327 : PLift (Excluded (expandState (lightStep [3,4,8,7,2,1,5,6]) false 13 0)) := ⟨verify noneChecked _ (.br [3,5] 0 1 [112559427,80409731] 0x1cee02c3b8097bd88555914995f5defa0379ca8d3b80804a7797ec435fd00555d177fe000917dc55575d7f4034fe000129df7ba88a770157f802b7b1046a3a89a8ea9575149fe09abf802baaa3acfa001a8eb9d350e6555444b76c9fc099b7116b7e0026a3a8aaabbabf80675d41995550351d49aaab0aea2 []) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e328 : PLift (Excluded (lightStep [3,4,8,7,2,1,5,6])) := ⟨verify (addChecked e326.down (addChecked e327.down noneChecked)) _ (.br [1,2,3,4,5,6,7,10,12,13,14,16] 1 1 [10668611] 0x284f7c7f041d555d7b08c7e04084f7d7b088fe08213dcdd654dd65767d03229a8996dc5d657229a832ab97595cef02cef02eaf82eab8acee02eef02eab8a9de0400000823fcc6774121fc57554827fc023ff7dc02f310808ff317cd156551574ddf91015755117cdce8322acaa45f34d5754d57576fc032a8a8917dc557572a8a832ab955d59547515475eaf82bbaa815575eef02eab8a2a8ea00001ef62155917efa027ec4155d17ff803eea22ff005bd88204ffaaeaa1555ddfb00bbe88004ffdfb0000000013fdaba8a3fc1175547caaaa3f813db88bcaaa86aaacaea2cff00cff00baea2ebb88cfe00eff00ebb889fe0000000823fcc6774121fc57554827fc023ff7dc02f710008ff [.br [1] 0 1 [83591491,33849155] 0x12aaae2aaab8c11fe18ceee0dc482243f8c53bf8f78022baa80aeaa8635ba304ff8811fe314efe3de000adaa8c2bbe14cee82aaaf8fb8005555e3dc40408ff [],.done 0,.br [7] 0 1 [116375555,34627523] 0x3bbe018ef8006abaa1aaea854baf8df8022ea2a0baaa8453bfa55156bba40322fb82ababaef806f3950112efe95c440b2ab8453bfa5515577c000caae155d5 [],.done 1]) (by decide +kernel)⟩
def c115 : PLift (Block (repChunk 115)) := ⟨block_sound (addChecked e328.down noneChecked) _ 0xaee857744b7a15dd0aee896f4537a09fb0000096df7d2045b712dbeba884b5e000012dbeba8b7d09be8412db916bf7d1025bb [.br [4] 0 1 [14012739,11184771] 0x37f8023fc231f813efa008977feba088777beaa8b7f4023f823ff8008977feba0b7f4033f803efa008577feaa8aff0000000 [.br [] 0 4 [129958403,92242947,133111811,87008771,13687237] 0x0 []],.done 0] (by decide +kernel)⟩
def c116 : PLift (Block (repChunk 116)) := ⟨block_sound noneChecked _ 0x2db604ef916dc13ee09ef00000b6d813bfbe84df42027dc8b5e2dba04ef956b413be0000 [.br [3] 0 1 [22467843,8518083,19442883] 0x8aaf4caed4a5777efa001a9741e8740a9f67ec137f4023f0300aaf76b488827fc956f73f8037f4037350b7550aff0002abd [],.br [3] 0 1 [27278787,12646851,27214851] 0x1d7e0b3fc025fc134bd0b57c082d1742a1f4c337cc1bbf3f8002f27352c8fb5e04c13ff3f8035fc0353d0b50d8e7f8055f82 []] (by decide +kernel)⟩
def c117 : PLift (Block (repChunk 117)) := ⟨block_sound noneChecked _ 0x27bc2bb625af0aed896ec4b7609fb [] (by decide +kernel)⟩
def c118 : PLift (Block (repChunk 118)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c119 : PLift (Block (repChunk 119)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c120 : PLift (Block (repChunk 120)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def e329 : PLift (Excluded (expandState (lightStep [4,2,3,1,8,7,6,5]) true 4 7)) := ⟨verify noneChecked _ (.br [14] 0 1 [82305091,101203843] 0x6cde08c9bc1143f92136f447cdf00000001b27920498bbfec585cda3179b76231ef402111b7d9bc1113f8200000051ff40c7bd019b56249957dfecf80b3782000000f37c024de88 [.br [] 0 32 [1015404873,687202629,1022001817,683649047,685290375,305156035,307713107,310183181] 0x0 [],.br [6] 0 1 [1959256131,842534787] 0x1c47e18c92f8224c1e78755fc03445e18f05fc01e69e88ff27c02247e28d90f863cc9e480dac79f5e4595d714857595d18f8e7a035e5f10d31786364be08d657c435c5e10d71485433aaebd6d3a62c97c11447e18a62f0c715fc03f93e01e49e88 [],.br [6] 0 1 [1422387267,846727043] 0x1c4fe08e13f8224c9e68741f86344de08e07fc00b791e7f01fc42647e28d92f8238c9e580d8c7df5ec585d73481759dd08f01f8435edf00d33782364be08d677c035cde00d734814332afbd6f3a22497c3144fe08a66f04701f86380fe20b591e7 []]) (by decide +kernel)⟩
def e330 : PLift (Excluded (expandState (lightStep [4,2,3,1,8,7,6,5]) true 4 12)) := ⟨verify noneChecked _ (.br [3] 0 1 [150389955,101530883] 0x3cfe00e9fc01a3f800d80ff9b01ffe0f8320000035ef401e13f699ec1993c02f67e0444f40dd7fc001847fc00000757d01d9fc0193d02767e0474fe0093f026cfe00a7f801901ff [.br [5] 0 12 [1538077001,1320407623,1062261637,1061352069,1319744259,683996611,685675655,108987401] 0x1f53d21c92d037553d215d4d4976724add84d4949b41ff982d4d764342d990d0f7eb9e8021947ff6f24addfc8a977d3524f6e92349941ff21947ff64b40dd94d497753d21dfc8a940acbd3d9c92b6c9681b753d21b79256d94d496ca685a9941ff [],.br [5] 0 3 [2072850755,1064485507,1060162435,1671108163,686089667,105853955] 0x1f57d01890d0f7557d015d5d41767648dd85d414db01ff983d45764740ded4f487f51d4131847ff6f648ddfd8a177d7504e6f9234d901ff31847ff24b40dd95d417757d01dfd8a140a8bf3d9d923649e81b757d01b7b246d95d416cae81ad901ff []]) (by decide +kernel)⟩
def e331 : PLift (Excluded (expandState (lightStep [4,2,3,1,8,7,6,5]) true 4 14)) := ⟨verify noneChecked _ (.br [7] 0 1 [83345475,102244227] 0x6cde08c9bc11e37820188fbd4ff4000000132f92366f04293137f7891a0c7bd01897b8611ff0223ef9378200000079df000c23fe0c6bd8b15f9ecee08b3782000000e77820111f7 [.br [] 0 32 [1015404873,687202629,1022001817,683649047,685290375,103829443,106386515,108856589] 0x0 [],.br [6] 0 1 [1691869251,841494403] 0x1e45e18c927923445e187d57c02641e78f857c008351f7f52fd02245e68d907963f55f000fa479f566595d51c857517d1821947ff567f10d917863649e48d45fc43547e10d51c8543b8aebd4dba62c93c91645e18a23f0c7957c03cabc108151f7 [],.br [6] 0 1 [1155000387,845686659] 0x1e4de08e93782344de087c17862649e68e877c009f91e7f817c42645e68d927923f05e180f847df56e585d53c81751fd08f81784356ff00d937823649e48d47fc0354fe00d53c8143b0afbd4fba22493cb164de08a27f047817863c0be209d91e7 []]) (by decide +kernel)⟩
def e332 : PLift (Excluded (expandState (lightStep [4,2,3,1,8,7,6,5]) true 4 1)) := ⟨verify noneChecked _ (.br [10] 0 1 [217498691,101203843] 0x31fd0889fc11c3d0359f6c4e4fd08e0e83a00000336ec471ed09c9e819b3c03727e0466fd081625ee000003aba82ccf605c9f811b3c0378fe8476e58593d0361fd0893f4231ed89 [.br [5] 0 9 [1337529159,995479939,994570377,1404704327,460832899,752784387,216835333] 0x1f53525c92f8235535255d4fc802acbd3d84fc81f3ad89982fcc3643e28990f8e3e69d8822d4bdf4f24addbcaaa7753525fceb227f6b50522d4bdf64be08d94fc83772ea1dbcaaa422cbd3d9cbaa2c97c11753525b39754d94fc82ca7c51f1ad89 [],.br [5] 0 3 [1871393347,997703811,997572995,1939478083,753706243] 0x1f57505890f8e35575055d5fc002a8bf3d85fc01b3ed89983fc43647e08ed4d497f5154532c4bdf4f648ddbdaa27757505ecfb227b6f50532c4bdf24be08d95fc03776e81dbdaa24228bf3d9dba2249fc11757505b3b744d95fc02cafc11b1ed89 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e333 : PLift (Excluded (lightStep [4,2,3,1,8,6,7,5])) := ⟨verify noneChecked _ (.br [4] 0 1 [16236611,8960899] 0x33fc033fc02179634fc8000001847dc000033c8167f4233f803bfc00000035fc0357d033f8033c81400003bbe027f8000000 [.br [] 0 2 [123703299,95039107,16105795] 0x0 [],.br [10] 0 1 [217498691,101203843] 0x31fd0889fc11c3d0359f6c4e4fd08e0a8ba2f4a9f36ec471ed09c9e819b3c03727e0466fd081625ef997663aaaa2ccf605c9f811b3c0378fe8476e58593d0361fd0893f4231ed89 [],.br [16] 0 1 [179822659,101203843] 0x385e58e0bcb107fc0192f6c685f50c87c51b17920ed893ea45d50f595bc5f52342f28767f4099bc3191f82362f24717f40e8fc801ea2bc3d555ea4fd091f92285e58a17d4305ed8 [],.br [3] 0 1 [150389955,101530883] 0x3cfe00e9fc01a3f800d80ff9b01ffe0b8b21b46bf5ef401e13f699ec1993c02f67e0444f40dd7fc001847ff5af48755d41d9fc0193d02767e0474fe0093f026cfe00a7f801901ff [],.br [5] 0 1 [245882947,106436483] 0x355f4088bcb1857d00d485fc8ff10c8bc91b2f823aafa01e11f7ce899a2ab6d78fe841a91bf31217f93782365f04655f40e9fc002aa6dc555d9e74ec893f82255f40957921890bf []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c121 : PLift (Block (repChunk 121)) := ⟨block_sound (addChecked e333.down (addChecked e332.down (addChecked e329.down (addChecked e330.down (addChecked e331.down noneChecked))))) _ 0x2ad6f6a4bbd09de8400000000000000000 [.done 0,.br [4] 0 1 [16236611,8960899] 0x33fc033fc021f8600000000001847dc000033c8167f4233f803bfc0000000000035fc033f8033c81400003bbe027f8000000 [.br [] 0 12 [125665543,100271753,96406533,119380229,124755971,11717315,10546115,13103177] 0x0 [],.done 1,.br [5] 0 1 [179818563,105396099] 0x3d3f20c97c11a4fc8369f1448bf30d87c5130f8e3a8fb01651f7de495a0b3757cde8448be30fd7e01f57c0365f046d3f20f97c000b275c165e9ef2ea8b2f822d3f20b4f8a000000 [.br [] 0 6 [867829379,627021829,866985221,561548163,79884995,16236613] 0x0 []],.done 2,.done 3,.done 4,.br [5] 0 1 [244830275,107489155] 0x3d7f00887c71a5fc036bf0448ff10d8fc11d4fc83e8fa01e11f7dec91a0a37d78fe8448fe10edfe01d57c8325f046d7f00e9fc000a27dc145f9ef6e8893f822d7f00b5f82000000 [.br [] 0 6 [935134467,933897859,628787843,865932547,558872579,558414723,83345479] 0x0 []]],.br [4] 0 1 [16236611,8960899] 0x37f8023fc23151574d49755514c6beb3d8137c40f7f4023f823ff803350575d417555173f8037d4077f403d1356ff0000000 [.br [] 0 2 [92242947,126499459,16105795] 0x0 []],.br [4] 0 1 [16236611,8960899] 0x37f8023fc231d0574d497f7a00c6beb3d8137c40f7f4023f823ff800847ff2d0575d4173f8037d4077f403d9256ff0000000 [.br [] 0 4 [134152197,85630595,86552451,16236611,12972355] 0x0 []]] (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e334 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 1) true 12 10)) := ⟨verify noneChecked _ (.br [2] 0 1 [1718896323,814725123] 0x1ccfa09893e03b84fe08767e42764fa08de3e820b606f7f33e427787a1800000037edb8005857de64f60ad93e8238cf80df33e0277bfa0804c53fc000000df5ec038cfa05c93f0236cfa08dfbae0249fc114cfa09b67d04727e42799f212b406f7 [.br [5] 0 6 [10263205701,8535979267,6388118595,8023798595,11991486597,997703813,5876953603] 0x3df4ec832c97415a7d3b205f79155eebc8aaf69e4556b753b2201566eaed84ec8896c8def360bb32db21d154d90e8ebefd370041354ffdb79155ed54cc8f72a724e4b647f7fbf5d807df56c036c97415b653b22dbb9551edf4ec800459babb672aaab64ba0ab7d3b20b372aa7b6f22abb672aabb653b22b653a2a4b446f7 [],.br [5] 0 6 [8539112707,14673548165,6391252035,16165844037,8025891651,5292671107,5291630723,5880087043] 0x3df5ec022c87475a7d7b005f7b145eebd8a2f69ec516b757b0201546faed85ec08d6c0def360fb12db23d0575f4ec83efa368061314ffdb7b145ed55cc0f72af20e6b607f7ebf7d8075f56c832c97415b657b02dbbb541edf5ec000451bebb676a8a964fa0ab7d7b00b376a87b6f628bb676a8bb657b02b657a0a6b406f7 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e335 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 1) true 12 3)) := ⟨verify noneChecked _ (.br [2] 0 1 [1182090947,814660099] 0x1ccf80dc93f023c4fc08773e80764f80cde3e031eee489fbb922778781c00000037ed9840585fce64f40ed93e03264f80eff3d0037bf80c04c5bec000000df5e413ccfa01d93f0236cf80cdfba612c9f8114cf80db67c06733e807f9ea01ece489 [.br [5] 0 3 [12528291971,5852288579,9725359939,8562217219,459792515] 0x3df4e4932c9701da7d39245f79057ecdcaa8f69e415eb75392601567e8ed84e499fdd4913360b936db21c174d90e0fbefd330841356fbdb79057ed54c49f7aa7247feba481fbf5c827df564136c9701db653926dbb9551edf4e4900459fa3b6728aeb64b80eb7d3924b772aa3b6f20afb6728afb653926b65382efeca489 [],.br [5] 0 3 [16821162115,5854381635,14018230083,6903153027,6415917059] 0x3df5e4122c8707da7d79045f7b047ecddaa0f69ec11eb75790601547f8ed85e419bddc913360f916db23c0775f4e493efa328861316fbdb7b047ed55c41f7aaf207debe481ebf7c8275f564932c9701db657906dbbb541edf5e4100451fe3b67688e964f80eb7d7904b776a83b6f608fb67688fb657906b65780edece489 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e336 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 7) true 14 16)) := ⟨verify noneChecked _ (.br [6] 0 1 [1447456323,821657987] 0x1c4fe08e13f8224c9e68741f86344de08e07fc00b791e7f01fc42647e28d92f8238c9e580d8c7df5ec781000000359dd08f01f8435edf00d33782364be08d677c035cde0000000003328ffd6f3a22497c3144fe08a66f04701f86380fe20b591e7 [.br [1] 0 5 [8188624707,11532927811,5801537283,6938762563,11532992835,10553637187,5552595267,8920897347,821542979] 0x10ccb3f72c974501332cfd049b66e813f3334066d9bafd07a1801f36cafe8a6e400169baa00b4dd5007e666825bb754026d9bb364aa2bdb259154d92c8afeb3b211f5cda00004a6ea806d337406659fa04acdd525bca77fd7368036c97451b64b22ab64ba280332cfd00fcccd0136cdd4a794effc07a18f5cdb000094dd5 [],.br [1] 0 10 [6938828355,8188755525,5801668101,5552661061,5334565955,15827829065,14848473413,7261835843,13215798597,4575447107] 0x10cca3fe2c9645613328ff049b46f813f233c066d1bedd07e1801f34cbf68a7e4001693ae00b49d7007e467825ba75c026d1bf364ae29db25b1418ccb3f48665df7d5cde00004a4eb806d237c06651fe04ac9d735bc877f57378032c97451b64b628964be2803328ff00fc8cf01368df6a790efdc07e18d5cdf0000949d7 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e337 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 7) true 14 5)) := ⟨verify noneChecked _ (.br [6] 0 1 [1984325187,817465731] 0x1c47e18c92f8224c1e78755fc03445e18f05fc01e69e88ff27c02247e28d90f863cc9e480dac79f5e47910000003595d18f8e7a035e5f10d31786364be08d657c435c5e10000000033a8efd6d3a62c97c11447e18a62f0c715fc03f93e01e49e88 [.br [1] 0 5 [11528735557,6338471171,10020960579,6085271875,2648053315,8920897347,5510622531,6724899139] 0x10ceb3b72c87470133aced049f666812b3754067d99aff69b8001f76c2ff8a6e000179b8a00bcdc5007e666835bb714027d99b3642a3bdb2191d4d90c8efeb2b231f5c5a10004e6e2806f333406759da00acdd5ff34dc07d7168436c87471b64323ab643a38033aced00acdd5013eccd4a295f7fe69b80f5c5b10009cdc5 [],.br [1] 0 5 [7656078915,14315731779,6943085635,6338601987,15823636805,6085402691,13215733571,4579574339] 0x10cea3be2c86476133a8ef049f467812b275c067d19edf69f8001f74c3f78a7e00017938e00bc9c7007e467835ba71c027d19f3642e39db21b1c18ceb3b48675dd7d5c5e10004e4e3806f233c06751de00ac9d7ef34fc0757178432c87471b6436389643e38033a8ef00ac9d7013e8cf6a291f7de69f80d5c5f10009c9c7 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e338 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 12) true 1 10)) := ⟨verify noneChecked _ (.br [2] 0 1 [1987331651,814463107] 0x1ecfa08893c03f4cfa087e7e423f1f908dc3e8249e06f7fb3e423707a19000000376db8107857da4cf60ad93c827acf80cfb3e02373fa0906c53f8000000dd5ec07acfa04c93d0276cfa08ddbae0649ec136cfa08b27d04fa7e423d9f2109c06f7 [.br [5] 0 6 [10380678023,6966801283,12141147207,5356384387,4820488835,7085577541,4400248387] 0x3dd4ec872c96417a753b2104566ea832b37540559baab753323db39155ed84cc8c93c8def360b333db21915cd90c8efeed370241b54fedb79155ed74cc8b77a624c49e47f7fbb5d80fdd56c076c96417b653323dbf9151edd4ec840159babb6722abb64b20bb753b21b3f22a700acdd5b6f22abb653323b65322b49c46f7 [],.br [5] 0 10 [14824249157,6968894345,16284356747,5359517827,6281258567,13481227591,7087670595,4403381827] 0x3dd5ec062c86477a757b0104546fa832a37d40551beab757303db3b145ed85cc0cd3c0def360f313db23905f5d4ec87eea368261b14fedb7b145ed75cc0b77ae20c69e07f7ebb7d80f5d56c872c96417b657303dbfb141edd5ec040151bebb67628b964f20bb757b01b3f628700a8df5b6f628bb657303b65720b69c06f7 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e339 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 12) true 1 3)) := ⟨verify noneChecked _ (.br [2] 0 1 [1450526275,814398083] 0x1ecf80cc93d0274cf80c7f3e803f4fa00dc3e0348b0bf722c2fdf70781d000000376d9850785fca4cf40ed93c03664f00ff53f00773f80d06c5be8000000dd5e417ecfa00d93d0276cf80cddba616c9e8136cf80cb27c06fb3e803d3f400890bf7 [.br [5] 0 4 [12677952579,12528291971,5357359749,9994573635,9842832259,6547666245] 0x3dd4e4972c9601fa75392504567e8ecfc8a8c0559fa2b753127db39057ed84c49c91697ef360b137db21817cd90c0ffeed330a41b56fadb79057ed74c49b7fa624448e4bfffbb5c82fdd564176c9601fb653127dbf9151edd4e4940159fa3b6720afb64b00fb753925b7f22a300acfd1b6f20afb653127b65302f4894bf7 [],.br [5] 0 4 [16971863107,16820121731,5358412419,14136742787,6969999747,7086565187,5745493571,12944356675] 0x3dd5e4162c8607fa75790504547f8ecfd8a0c0551fe2b757107db3b047ed85c41cd1617ef360f117db23807f5d4e497eea328a61b16fadb7b047ed75c41b7fae20468e0bffebb7c82f5d564972c9601fb657107dbfb141edd5e4140151fe3b67608f964f00fb757905b7f628300a8ff1b6f608fb657107b65700f6890bf7 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e340 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 14) true 7 16)) := ⟨verify noneChecked _ (.br [6] 0 1 [1180069443,820617603] 0x1e4de08e93782344de087c17862649e68e877c009f91e7f817c42645e68d927923f05e180f847df56e781000000351fd08f81784356ff00d937823649e48d47fc0354fe0000000003b08ffd4fba22493cb164de08a27f047817863c0be209d91e7 [.br [1] 0 6 [3117823555,6871596867,11466932549,10286250309,5887082821,5065426691,229527043] 0x10ec33f72c934d013b0cfd04b36ea813fb23406cdbaaff05a1801f26ea931d53bc016db2a00b6d95007f646824fb374036d93b3648a6bdb249354d9249afea3f211f54fa00004b6ca8059b75407619fa04aed9524fca77fd53e8036c934d1b64926ab649a6803b0cfd00fec8d0166dd548f94effe05a18f54fb000096d95 [],.br [1] 0 3 [7210948099,14581021507,5267465283,5887213635,15220705603] 0x10ec23fe2c924d613b08ff04b34eb813fa23c06cd3aedf05e1801f24eb9b1d43bc016d32e00b6997007f447824fa37c036d13f3648e69db24b3418ec33f48761df7d54fe00004b4cb8059a75c07611fe04ae99734fc877f553f8032c934d1b6496689649e6803b08ff00fe88f01669d768f90efde05e18d54ff000096997 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e341 : PLift (Excluded (expandState (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 14) true 7 5)) := ⟨verify noneChecked _ (.br [6] 0 1 [1716938307,816425347] 0x1e45e18c927923445e187d57c02641e78f857c008351f7f52fd02245e68d907963f55f000fa479f5667910000003517d1821947ff567f10d917863649e48d45fc43547e1000000003b88efd4dba62c93c91645e18a23f0c7957c03cabc108151f7 [.br [1] 0 3 [11462740291,9753573699,4270313539,4730398531,4528555779] 0x10ee33b72c834f013b8ced04b76e2812bb65406ddb8a49354ff01f66e2921d53fc017db0a00bed85007f646834fb334037d91b3640a7bdb2093d4d9049efea2f231f547a10004f6c2805bb71407719da00aed95241aa7ffd51e8436c834f1b64127ab641a7803b8ced00aed95016edc548a95f748354fff547b10009ed85 [],.br [1] 0 3 [6875919939,14048344899,15757576515,6419890243,4528751619] 0x10ee23be2c824f613b88ef04b74e3812ba65c06dd38e69350ff01f64e39a1d43fc017d30e00be987007f447834fa33c037d11f3640e79db20b3c18ee33b48771dd7d547e10004f4c3805ba71c07711de00ae997341a87ff551f8432c834f1b6416789641e7803b88ef00ae997016e9c768a91f768350ffd547f10009e987 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e342 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 15)) := ⟨verify noneChecked _ (.br [5] 0 1 [244830275,107489155] 0x3d7f00887c71a5fc036bf0448ff10d8fc11d4fc83e8fa01e11f7decd120000038fe8448fe10edfe01d57c8325f046d7f00e9fc00000000144fbef6e8893f822d7f00b5f82000000 [.br [] 0 12 [934029059,935003271,935134469,629049867,627681667,13750725,13103177] 0x0 [],.br [1] 0 8 [1301946181,1508582725,1534820677,1326168389,909462851,840195911,618980167,549843267] 0x828df5cb1e860228df57f5ec001e8de5fa5ec00038de500e3794078ced06f3337ef5a889b1a86f6c721a9b1c86ff1f908fd3e800018de520a57dc16cde500a37d7ed7b0020a2fdf6c7a18db1c86ad8f430028df50000007b5ec03daf410018de5 [.br [] 0 40 [5286189987,1509558095,1470834001,1300970821,8192875613,4958025099,7168700747,5814071683,8499532293,8192343045,3031017863,2519346837,2229461721] 0x0 []],.br [1] 0 8 [1838686019,2045322567,2071560515,1701358405,884394563,780660807,645285443,840326727,1633261891] 0x8289f78b1c86c2289f76f5fc001e89e7ea5fc000389e700e279c0788ef06f233faf5e889b1b8676c761830a37d4828ff3ed3f8000189e730a47dc16c9e700a27dfad7f0030a2fd72c7a18db1d86258fc300289f70000006b5fc035afc100189e7 [.br [] 0 32 [5286320799,7106860611,1838686019,2045257543,6045065157,7961817095,2007573845,7656135757,4421089155,6632805187,7655603215,2229330907,2520321421] 0x0 []]]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e343 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 2)) := ⟨verify noneChecked _ (.br [3] 0 1 [217498691,101268867] 0x3cfa02c9f811a3e80b4fd014cf90ef0f8300000035ed411613f7e9ec0513e83367c054cf80ed7f4041857f4000007d7d00d9f405b3f023e7d007eed80b3f022cfa02a7e80800000 [.br [] 0 12 [662472455,594192007,901319043,838533253,833562627,835661829,83214661,9951305] 0x0 [],.br [5] 0 12 [1587736773,911235013,910456647,1589547017,1252635533,844764803,642332035,576148555] 0x1fd3d20cb2e03b5d3d205f4e49b753926da4e49b6d382e9a2e4db6c382e9b0e0fbeb9a8221957f76f20afff2e8037539269a2e0dbfebd0021957f76cb80edb4e49b7d3d20fb2f02002cfd1dbca2bad9701d7d3d20f65e045b4e49ada705c000000 [.br [] 0 6 [7308187267,6839609091,5121948291,4921858307,6504260611,4386818435,16236615] 0x0 []],.br [5] 0 8 [2122510537,1788203845,913328067,1788449669,913057543,576939203,578749447] 0x1fd7d008b0e0fb5d7d005f5e41b757906da5e41b6d780e9a3e45b6c780eef4f483fd1d4031857f76f608fef3e8037579069a3e05bbefd0031857f72cb80edb5e41b7d7d00eb3f020028ff1dbda23a59f01d7d7d00d67e045b5e41adaf01c000000 [.br [] 0 18 [7377258377,7309501957,7042171909,6501905539,4856973331,282251975,551805123,80081227] 0x0 []]]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e344 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 6)) := ⟨verify noneChecked _ (.br [5] 0 1 [179818563,105396099] 0x3d3f20c97c11a4fc8369f1448bf30d87c5130f8e3a8fb01651f7de4d52000003cde8448be30fd7e01f57c0365f046d3f20f97c00000000164ebef2ea8b2f822d3f20b4f8a000000 [.br [] 0 4 [932910211,868025603,560900611,81187395,561613187,15196227] 0x0 [],.br [1] 0 6 [1235894083,1598726979,1574634821,906264389,716493637,881195331,1098615109,577070403] 0x82cdd5cb0e8e022cdd57f4ec801ecdc5fa4ec8003cdc500f371407cccd04f33b7ef1aa89b0a8ef6c323a9b0c8eff9b908ff2e80001cdc520b575c1b8ced00b3757ed3b2020b2f5f6c3a38db0c8ead8747002cdd50000007b4ec83da745001cdc5 [.br [] 0 8 [8500142149,5024039811,1574634821,4750567555,8195411461,4357248645,1162590533,3028924803,2228916867] 0x0 []],.br [1] 0 4 [2135466819,2111374659,1772698947,716624451,881261123,907500611,1635354947,577136195] 0x82c9d78b0c8ec22c9d76f4fc801ec9c7ea4fc8003c9c700f271c07c8cf04f23bfaf1ea89b0b8e76c363830b375482cfd3ef2f80001c9c730b475c1b88ef00b275fad3f2030b2f572c3a38db0d8e2587c7002c9d70000006b4fc835a7c5001c9c7 [.br [] 0 4 [7963402307,2111309635,5023130243,4894184579,7658671619,1699330371,2493094275] 0x0 []]]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e345 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 11)) := ⟨verify noneChecked _ (.br [3] 0 1 [150390083,101399683] 0x3cfe00e9fc01a3f8034ff004cfd0ce0f8340000035ef401e13f5f9e40533e83367e044cfc0cd7fc001847fc00000757d02d9fc01b3f023a7f0076ed8293f02acfe00a7f80000000 [.br [] 0 28 [658411023,659469829,594061195,903549073,833431821,83345493,75757763,14012743] 0x0 [],.br [5] 0 8 [1520628167,1320538695,1522438403,1319744131,911095301,844633989,643503237,574977349] 0x1f53d22cb2f033553d225f4f493c4ba0cda4f4936d3c2c9a2f4d36c3c2c9b0f0f3eb9e8021947ff6f24addd4e49b7d39249a2f0d3f6bd0221947ff6cbc0cdb4f493753d22fb2f02002cbd3dbcb2b2d97819753d22f25e055b4f492da7858000000 [.br [] 0 2 [6839739907,4921727107,16105795] 0x0 []],.br [5] 0 6 [2056704325,2055401923,1854010051,912680517,1854779909,913966723,578356615] 0x1f57d028b0f0f3557d025f5f41384fa0cda5f4136d7c0c9a3f4536c7c0ced4f48bf51d4231847ff6f648ddd5e41b7d79049a3f053b6fd0231847ff2cbc0cdb5f413757d02eb3f020028bf3dbdb23259f819757d02d27e055b5f412daf818000000 [.br [] 0 20 [7377651217,7309109123,4922779785,4585208579,6502036739,4384856203,552976719,80212039] 0x0 []]]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e346 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 7)) := ⟨verify (addChecked e337.down (addChecked e336.down noneChecked)) _ (.br [14] 0 1 [107374147,76134787] 0x6cde08c9bc1143f92136f447cdf00000001b27920498bbfec7810000019b76231ef402111b7d9bc1113f8200000051ff40c7bd000000009947ffecf80b3782000000f37c024de88 [.br [] 0 56 [686875587,1021821029,680917323,1020039951,1017743751,687841325,305418057,303701665,309921169] 0x0 [],.br [3] 0 4 [1729543237,1035013571,1037374787,1936376965,703423747,696876419] 0x1e3da82c93f02343da825d3e8080e15fdd83e809e6dc88f9b7223e25d90dd2e90b63da82224cddffec581893e83364f80a993e03b63fa0201857f75cda0204a57f764fa02d93f023e3da80f33b122c9f81163da82030afed93e80ac3f405e4dc88 [],.done 0,.br [3] 0 6 [1198695875,1192672581,1037505605,1033051331,1399506311,699362309,697007235] 0x1e3de80e8f7a0343de805d3f8000e11ffd83f801a6dc8ae9b722ba25d92dd2f90363de80324cdd7e3d282993e83364fc08993f03363fe0001847ff5cde0004a47ff64fe00d93f023a3de80e33b12a49f81563de800308ffd93f802c3fc01a4dc8a [],.done 1]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e347 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 14)) := ⟨verify (addChecked e341.down (addChecked e340.down noneChecked)) _ (.br [7] 0 1 [108414531,77175171] 0x6cde08c9bc11e37820188fbd4ff4000000132f92366f04293137f78d120000001897b8611ff0223ef9378200000079df000c23fe000000b14fbecee08b3782000000e77820111f7 [.br [] 0 56 [686875587,1021821029,680917323,1020039951,1017743751,687841325,104091465,102375073,108594577] 0x0 [],.br [3] 0 2 [2003993795,970274115,1664019459,763977091] 0x8615fdc9371202615fd5d3690b43da82d8369088313f720c4fdc8792efdf2690b4bda82258cfdffbc489893693364d84a993613b63da4201857f754fa0206a56f764da42d9371208615fffb3b022c9b8900615fd070aded93690ac3b4848113f7 [],.done 0,.br [3] 0 2 [1467123139,970142915,1125055747,766462979] 0x8611ff31847fc2611ff5d3790343de80d837900c313f530c4fd4c792eddf279034bde80358cfd4861dfd993693364dc48993713363de4001847ff54fe0006a46ff64de40d937120c611ffeb3b02a49b8940611ff0708dfd937902c3bc80c113f5 [],.done 1]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e348 : PLift (Excluded (expandState (lightStep [4,3,2,1,8,7,6,5]) true 4 12)) := ⟨verify (addChecked e339.down (addChecked e338.down noneChecked)) _ (.br [1] 0 1 [108414531,76396803] 0x6cf608c9ec11e3d820584fb8b09f71f11de000003deb444cee09d9ec1113c82c0000054fe011213ee5867dc000000a89f7f3ee0000000367d0464f608b3d82000000e7d820909f7 [.br [] 0 2 [686727811,1018923011,106255683] 0x0 [],.done 0,.br [5] 0 8 [1203132041,1062392451,1061286279,1404573507,726446917,1403728967,727552325] 0x8ac9d7c92d8242ac9d75d4dc876726a9d84dc848b49f7982dcc7643629990d8e7fb968825967df6f26a9d74cc888b4af723927fc8949f722aa7df64b609d94dc877f26a1dd4ec840ac9d7d9c9aa6c96c120ac9d7b79354d94dc86ca6c528949f7 [],.done 1,.br [5] 0 4 [1737774979,1063445125,1736930435,728670787,1939412293,729645379] 0x8a89f7890d8e42a89f75d5dc07676689d85dc04cb09f7983dc4764760932b275c8ae9b735867df6f6689d75cc08cb0af733827fcc909f732aa75f24b609d95dc077f6681dd5ec040a89f7d9d9a2649ec120a89f7b7b344d95dc06caec12c909f7 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def e349 : PLift (Excluded (lightStep [4,3,2,1,8,7,6,5])) := ⟨verify (addChecked e335.down (addChecked e334.down (addChecked e343.down (addChecked e344.down (addChecked e346.down (addChecked e345.down (addChecked e348.down (addChecked e347.down (addChecked e342.down noneChecked))))))))) _ (.br [4] 0 1 [16236611,8960899] 0x33fc033fc021f8600000000001847dc00000000027f4233f803bfc0000000000035fc033f8000000000003bbe027f8000000 [.br [] 0 40 [100271761,123638293,98505745,99427593,125403527,120563727,8453061,11913559,14934223] 0x0 [],.br [12] 0 1 [108152515,76134787] 0x6cf608c9ec1143f82577344eee689d4cf22000003f6bc06ce609c9e414000003e7b007ef7002631fe0000037b344d1ff0100000133e82767b0444fe08b3d82000000f3dc02ce689 [.br [] 0 2 [686727811,1018923011,307582275] 0x0 [],.done 0,.br [5] 0 2 [1471305347,994570371,793293635,1136465219] 0x1ef26a9c92f8234f26a95d4fc802ac9d7d84fc81eea689982fcc3643e28990f8e3fe9780fb298276f26a9d54cc8feea589fae9a04a941f7fbd1a2764be08d94fc83772ea1df4ec8022c9d7d9cbaa2c97c116f26a9b39754d94fc82ca7c51eca689 [],.done 1,.br [5] 0 2 [997638787,2006013315,1670133571,795582531] 0x1ef6689890f8e34f66895d5fc002a89f7d85fc01aee689983fc43647e08ebc9aa7ef06c9eb398276f6689d55cc0faee589eaf9a04e901f7ebd1aa724be08d95fc03776e81df5ec002289f7d9dba2249fc116f6689b3b744d95fc02cafc11ace689 []],.done 2,.done 3,.done 4,.done 5,.done 6,.done 7,.done 8]) (by decide +kernel)⟩
def c122 : PLift (Block (repChunk 122)) := ⟨block_sound (addChecked e349.down noneChecked) _ 0xa6bc000049db [.br [] 0 1 [17102723,25770819,7490755] 0x0 [],.done 0,.br [4] 0 1 [16236611,8960899] 0x37f8023fc231f0534f493f7a00c4befd92573e8137f4023f823ff800847ff2f0535f4133f8037f400a2fafdb252ff0000000 [.br [] 0 14 [133890187,92112139,87985669,127801859,128723715,11848515,13103177,8583877] 0x0 []]] (by decide +kernel)⟩
def e350 : PLift (Excluded (expandState (lightStep [4,3,7,8,1,2,6,5]) true 4 6)) := ⟨verify noneChecked _ (.br [5] 0 1 [183947331,101267331] 0x3db922c97415a6e48b65c956cb92af8740df6f40324d250b12f7fb6a0593e82265c1d6cb82add72545d53d765d056db922f97405f6f40327d046ea9aab2e82adb922b2e4a800000 [.br [] 0 10 [924358531,863667333,635246855,862888965,569059461,80081219,12042825] 0x0 []]) (by decide +kernel)⟩
set_option maxHeartbeats 60000000 in
def c123 : PLift (Block (repChunk 123)) := ⟨block_sound (addChecked e350.down noneChecked) _ 0x24ecc0001de84 [.br [1] 0 2 [19574083,15196227,31003203,1335107] 0x823ff3ec40b3764b2f4fe6a927bc077dc026cc8f5e4533e840023fc9576c927ef7ec032e890937776ec837dc02dd12008ff [],.br [4] 0 1 [16236611,8960899] 0x37f8023fc231f81000003f7a0000003e8a8c000037f4023f823ff800847fc000037f4033f8000000093777eaa8aff0000000 [.br [] 0 24 [92242963,134088721,127472517,128656005,84721415,12042825,11717315,12710351] 0x0 [],.br [3] 0 1 [213369923,105397635] 0x3cba22c8fc11a2e88b45d9168bb2298745db0e8abe4f200754ddd8ec15f2e883ebe8068ba22c5fe01b168abe5f007d7d00d97445b1f820bc47be2ef80b1f822cba22a2ec8800000 [.br [] 0 4 [599721477,895260931,894022019,15974595,15132739] 0x0 []],.done 0,.br [5] 0 1 [181850435,103491203] 0x3dfd00c9f411a7f40367e846cfd08f8f409f6e48324d250312f7f5c713b3e82267e0c6cfc08cd7255f7648325d056dfd00f9f401f6e48327d0466a9aab3e822dfd00b3f42000000 [.br [] 0 4 [929997827,633014915,857511683,636430339,83345475,13750723] 0x0 []],.br [] 0 6 [267845701,219455299,262286019,218216387,222346691,159106183,193755911] 0x0 [],.br [3] 0 1 [211146051,107621507] 0x3cfe00c87455a3f80347f8068ff0098fc19b0e8abd0dd50f54ddd8ec15f2e883e9c9168fe00d5fe01b168abe5f007d3922d9fc01b1f823e5d106aef80b0e8aacfe00a3fc0000000 [.br [] 0 2 [897548291,596195203,83281987] 0x0 []]]] (by decide +kernel)⟩
def c124 : PLift (Block (repChunk 124)) := ⟨block_sound noneChecked _ 0x227ac0001ae91 [.br [4] 0 1 [16236611,8960899] 0x33fc033fc021f0734fc0bd7a10a47efd1b171e8527f4233f803bfc00a47ef1e8535f4133f8035fc00aa6efbbe027f8000000 [.br [] 0 4 [125669379,96214531,97199491,118139779,16236613] 0x0 []]] (by decide +kernel)⟩
def c125 : PLift (Block (repChunk 125)) := ⟨block_sound noneChecked _ 0x3bd0815bb [] (by decide +kernel)⟩
def c126 : PLift (Block (repChunk 126)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
def c127 : PLift (Block (repChunk 127)) := ⟨block_sound noneChecked _ 0x0 [] (by decide +kernel)⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
lemma blocks : ∀ i : ℕ, 56 ≤ i → i < 128 → Block (repChunk i) := by
  intro i lo hi
  interval_cases i
  · exact c56.down
  · exact c57.down
  · exact c58.down
  · exact c59.down
  · exact c60.down
  · exact c61.down
  · exact c62.down
  · exact c63.down
  · exact c64.down
  · exact c65.down
  · exact c66.down
  · exact c67.down
  · exact c68.down
  · exact c69.down
  · exact c70.down
  · exact c71.down
  · exact c72.down
  · exact c73.down
  · exact c74.down
  · exact c75.down
  · exact c76.down
  · exact c77.down
  · exact c78.down
  · exact c79.down
  · exact c80.down
  · exact c81.down
  · exact c82.down
  · exact c83.down
  · exact c84.down
  · exact c85.down
  · exact c86.down
  · exact c87.down
  · exact c88.down
  · exact c89.down
  · exact c90.down
  · exact c91.down
  · exact c92.down
  · exact c93.down
  · exact c94.down
  · exact c95.down
  · exact c96.down
  · exact c97.down
  · exact c98.down
  · exact c99.down
  · exact c100.down
  · exact c101.down
  · exact c102.down
  · exact c103.down
  · exact c104.down
  · exact c105.down
  · exact c106.down
  · exact c107.down
  · exact c108.down
  · exact c109.down
  · exact c110.down
  · exact c111.down
  · exact c112.down
  · exact c113.down
  · exact c114.down
  · exact c115.down
  · exact c116.down
  · exact c117.down
  · exact c118.down
  · exact c119.down
  · exact c120.down
  · exact c121.down
  · exact c122.down
  · exact c123.down
  · exact c124.down
  · exact c125.down
  · exact c126.down
  · exact c127.down

lemma impossible : Impossible := by
  intro V inst G' L X hmax hconn hL p hp ρ
  exact cover (P := fun q => Excluded (step1State 8 q))
    (fun _ h e => leading_one h e) (fun i lo hi => blocks i lo hi) p hp hmax hconn hL ρ

end EightCone

theorem OMA.solution : OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2.H2 :=
  EightCone.finish EightCone.impossible
