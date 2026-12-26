import OMAStatements.S_mo_210576

/-!
# Three-vertex path factors from a sparse orientation modulo three
Author: Ethan
Credit: @Ethant35

Orient a subset of the edges, requiring outdegree minus indegree to be
one modulo three at each vertex. In a cubic graph the possible pairs
(outdegree, indegree) are (1,0), (0,2) and (2,1). Call the last a branch.
The number of arcs is exactly two thirds of the order plus the number
of branches. H1 allows one extra arc above the lower bound.

With no branch, the in-stars partition the graph. A lone branch b has
one incoming leaf x and two outgoing arcs to sinks c,d, each with its own
other leaf y,z. The six vertices form an isolated component of the selected
arcs, so the complement has a path factor. Seven possible extra edges would
already repair the component. H2 concerns only the remaining obstruction.
-/

namespace OMA.R_mo_210576_R3

open OMA.S_mo_210576 Finset
open scoped Classical

/-- Find a partial orientation with prescribed divergence and at most
one more arc than the elementary lower bound. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    ∃ D : V → V → Prop,
      (∀ u v, D u v → G.Adj u v ∧ ¬ D v u) ∧
      (∀ v, ((univ.filter (D v)).card +
        2 * (univ.filter fun u => D u v).card) % 3 = 1) ∧
      3 * (∑ v, (univ.filter (D v)).card) ≤ 2 * Fintype.card V + 3

/-- A packing missing a single tree with arms of lengths 1, 2, 2 can be
rearranged to cover every vertex. Only the case without an internal repair
edge is needed. The packing may be changed outside the six vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    ∀ b x c d y z : V, [b,x,c,d,y,z].Nodup →
      G.Adj x b → G.Adj b c → G.Adj b d → G.Adj y c → G.Adj z d →
      ¬ G.Adj x c → ¬ G.Adj x d → ¬ G.Adj x y → ¬ G.Adj x z →
      ¬ G.Adj y d → ¬ G.Adj z c → ¬ G.Adj y z →
      let U : Set V := ({b,x,c,d,y,z} : Set V)ᶜ
      (∃ T : Set (V × V × V),
        (∀ t ∈ T, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2 ∧
          t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) ∧
        ∀ v ∈ U, ∃! t, t ∈ T ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)) →
      HasP3Factor G

variable {V : Type}

/-- The selected arcs on a closed collection of leaves and sinks split it
into the two-leaf stars at the sinks. -/
lemma pack_on (G : SimpleGraph V) (D : V → V → Prop) (U : Set V)
    (adj : ∀ u v, D u v → G.Adj u v)
    (closed : ∀ u v, D u v → (u ∈ U ↔ v ∈ U))
    (pure : ∀ v ∈ U,
      ((∃! w, D v w) ∧ ∀ w, ¬ D w v) ∨
      ((∀ w, ¬ D v w) ∧ ∃ a b, a ≠ b ∧ ∀ w, D w v ↔ w = a ∨ w = b)) :
    ∃ T : Set (V × V × V),
      (∀ t ∈ T, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2 ∧
        t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) ∧
      ∀ v ∈ U, ∃! t, t ∈ T ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
  let B := {v : V // v ∈ U ∧ ∀ w, ¬ D v w}
  have two (s : B) : ∃ a b, a ≠ b ∧ ∀ v, D v s.val ↔ v = a ∨ v = b := by
    rcases pure s.val s.property.1 with h | h
    · obtain ⟨v, hv, _⟩ := h.1
      exact (s.property.2 v hv).elim
    · exact h.2
  choose a b pair using two
  let T (s : B) := (a s, s.val, b s)
  have hits (s : B) (v : V) :
      (v = (T s).1 ∨ v = (T s).2.1 ∨ v = (T s).2.2) ↔ v = s.val ∨ D v s.val := by
    dsimp [T]
    rw [(pair s).2]
    tauto
  refine ⟨Set.range T, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    have l := ((pair s).2 (a s)).mpr (.inl rfl)
    have r := ((pair s).2 (b s)).mpr (.inr rfl)
    exact ⟨adj _ _ l, (adj _ _ r).symm, (pair s).1,
      (closed _ _ l).mpr s.property.1, s.property.1, (closed _ _ r).mpr s.property.1⟩
  intro v hv
  have owner : ∃! s : B, v = s.val ∨ D v s.val := by
    rcases pure v hv with leaf | sink
    · obtain ⟨w, hw, unique⟩ := leaf.1
      have hwu := (closed _ _ hw).mp hv
      have terminal : ∀ k, ¬ D w k := by
        rcases pure w hwu with h | h
        · exact (h.2 v hw).elim
        · exact h.1
      refine ⟨⟨w,hwu,terminal⟩, .inr hw, ?_⟩
      rintro s (eq | arc)
      · exact (s.property.2 w (eq ▸ hw)).elim
      · exact Subtype.ext (unique _ arc)
    · refine ⟨⟨v,hv,sink.1⟩, .inl rfl, ?_⟩
      rintro s (eq | arc)
      · exact Subtype.ext eq.symm
      · exact (sink.1 _ arc).elim
  obtain ⟨s, hs, unique⟩ := owner
  refine ⟨T s, ⟨⟨s,rfl⟩, (hits s v).mpr hs⟩, ?_⟩
  rintro _ ⟨⟨t,rfl⟩, ht⟩
  exact congrArg T (unique t ((hits t v).mp ht))

/-- Add two disjoint paths on the exceptional set to a packing of its complement. -/
lemma glue (G : SimpleGraph V) (U : Set V)
    (rest : ∃ T : Set (V × V × V),
      (∀ t ∈ T, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2 ∧
        t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) ∧
      ∀ v ∈ U, ∃! t, t ∈ T ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2))
    (a b c d e f : V) (nodup : [a,b,c,d,e,f].Nodup)
    (outside : ∀ v, v ∈ U ↔ ¬ (v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f))
    (ab : G.Adj a b) (bc : G.Adj b c) (de : G.Adj d e) (ef : G.Adj e f) :
    HasP3Factor G := by
  obtain ⟨T, good, covers⟩ := rest
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at nodup
  have inside (v : V) (t : V × V × V) (ht : t ∈ T)
      (hit : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) : v ∈ U := by
    obtain ⟨_, _, _, ha, hb, hc⟩ := good t ht
    rcases hit with rfl | rfl | rfl <;> assumption
  refine ⟨insert (a,b,c) (insert (d,e,f) T), ?_, ?_⟩
  · intro t ht
    simp only [Set.mem_insert_iff] at ht
    rcases ht with rfl | rfl | h
    · exact ⟨ab,bc,by grind⟩
    · exact ⟨de,ef,by grind⟩
    · exact ⟨(good t h).1,(good t h).2.1,(good t h).2.2.1⟩
  intro v
  by_cases hu : v ∈ U
  · obtain ⟨t, ⟨ht,hv⟩, unique⟩ := covers v hu
    refine ⟨t, ⟨by simp [ht], hv⟩, ?_⟩
    rintro s ⟨hs, hit⟩
    simp only [Set.mem_insert_iff] at hs
    have := (outside v).mp hu
    rcases hs with rfl | rfl | h
    · exact (this (by simp only at hit; tauto)).elim
    · exact (this (by simp only at hit; tauto)).elim
    · exact unique s ⟨h,hit⟩
  · have in6 := (not_iff_not.mpr (outside v)).mp hu
    simp only [not_not] at in6
    by_cases left : v = a ∨ v = b ∨ v = c
    · refine ⟨(a,b,c), ⟨by simp, left⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      simp only [Set.mem_insert_iff] at ht
      rcases ht with rfl | rfl | h
      · rfl
      · simp only at hit
        grind
      · exact (hu (inside v t h hit)).elim
    · have right : v = d ∨ v = e ∨ v = f := by tauto
      refine ⟨(d,e,f), ⟨by simp, right⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      simp only [Set.mem_insert_iff] at ht
      rcases ht with rfl | rfl | h
      · exact (left hit).elim
      · rfl
      · exact (hu (inside v t h hit)).elim

/-- A chord incident with a leaf of the exceptional tree allows an internal
repair. The only additional edge between its three internal vertices can be cd. -/
lemma repair_six (repair : H2) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (conn : ThreeConnected G) (dv : 3 ∣ Fintype.card V)
    (b x c d y z : V) (nd : [b,x,c,d,y,z].Nodup)
    (xb : G.Adj x b) (bc : G.Adj b c) (bd : G.Adj b d) (yc : G.Adj y c) (zd : G.Adj z d)
    (U : Set V) (out : ∀ v, v ∈ U ↔ ¬ (v = b ∨ v = x ∨ v = c ∨ v = d ∨ v = y ∨ v = z))
    (rest : ∃ T : Set (V × V × V),
      (∀ t ∈ T, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2 ∧
        t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) ∧
      ∀ v ∈ U, ∃! t, t ∈ T ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)) :
    HasP3Factor G := by
  have dist := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at dist
  by_cases xc : G.Adj x c
  · refine glue G U rest x c y b d z ?_ ?_ xc yc.symm bd zd.symm
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm]
  by_cases xd : G.Adj x d
  · refine glue G U rest x d z b c y ?_ ?_ xd zd.symm bc yc.symm
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm, or_comm]
  by_cases xy : G.Adj x y
  · refine glue G U rest x y c b d z ?_ ?_ xy yc bd zd.symm
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm]
  by_cases xz : G.Adj x z
  · refine glue G U rest x z d b c y ?_ ?_ xz zd bc yc.symm
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm, or_comm]
  by_cases yd : G.Adj y d
  · refine glue G U rest y d z x b c ?_ ?_ yd zd.symm xb bc
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm, or_comm]
  by_cases zc : G.Adj z c
  · refine glue G U rest z c y x b d ?_ ?_ zc yc.symm xb bd
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm, or_comm]
  by_cases yz : G.Adj y z
  · refine glue G U rest y z d x b c ?_ ?_ yz zd xb bc
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; grind
    · intro v; rw [out]; simp only [or_left_comm, or_comm]
  have eq : U = ({b,x,c,d,y,z} : Set V)ᶜ := by
    ext v
    rw [out]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  subst U
  exact repair V G reg conn dv b x c d y z nd xb bc bd yc zd xc xd xy xz yd zc yz rest

lemma second_neighbour (P : V → Prop) (b : V) (hb : P b)
    (two : ∃ a c, a ≠ c ∧ ∀ u, P u ↔ u = a ∨ u = c) :
    ∃ y, y ≠ b ∧ ∀ u, P u ↔ u = b ∨ u = y := by
  obtain ⟨a,c,ne,h⟩ := two
  rcases (h b).mp hb with rfl | rfl
  · exact ⟨c, ne.symm, h⟩
  · exact ⟨a, ne, fun u => (h u).trans or_comm⟩

/-- Locally, divergence one modulo three leaves just three possibilities.
The sum of twice the outdegree and the indegree records the branches. -/
lemma count_branches [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (D : V → V → Prop) (edges : ∀ u v, D u v → G.Adj u v ∧ ¬ D v u)
    (div : ∀ v, ((univ.filter (D v)).card +
        2 * (univ.filter fun u => D u v).card) % 3 = 1) :
    let O := fun v => (univ.filter (D v)).card
    let I := fun v => (univ.filter fun u => D u v).card
    (∀ v, (O v = 1 ∧ I v = 0) ∨ (O v = 0 ∧ I v = 2) ∨ (O v = 2 ∧ I v = 1)) ∧
    3 * (∑ v, O v) = 2 * Fintype.card V + 3 * (univ.filter fun v => O v = 2).card := by
  intro O I
  have types (v : V) : (O v = 1 ∧ I v = 0) ∨ (O v = 0 ∧ I v = 2) ∨
      (O v = 2 ∧ I v = 1) := by
    let A := univ.filter (D v)
    let B := univ.filter fun u => D u v
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro u h k
      exact (edges _ _ (mem_filter.mp h).2).2 (mem_filter.mp k).2
    have sub : A ∪ B ⊆ G.neighborFinset v := by
      intro u h
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_union.mp h with ha | hb
      · exact (edges _ _ (mem_filter.mp ha).2).1
      · exact (edges _ _ (mem_filter.mp hb).2).1.symm
    have le := card_le_card sub
    rw [card_union_of_disjoint dis, SimpleGraph.card_neighborFinset_eq_degree, reg v] at le
    change O v + I v ≤ 3 at le
    have := div v
    change (O v + 2 * I v) % 3 = 1 at this
    have finite_types (o i : ℕ) (lim : o + i ≤ 3) (res : (o + 2*i) % 3 = 1) :
        (o = 1 ∧ i = 0) ∨ (o = 0 ∧ i = 2) ∨ (o = 2 ∧ i = 1) := by
      have oi : o ≤ 3 := by omega
      have ii : i ≤ 3 := by omega
      interval_cases o <;> interval_cases i <;> first | decide | contradiction
    exact finite_types (O v) (I v) le this
  have balance : ∑ v, I v = ∑ v, O v := by
    dsimp only [I,O]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have score (v : V) : 2 * O v + I v = 2 + 3 * (if O v = 2 then 1 else 0) := by
    have := types v
    split <;> omega
  have total := sum_congr (s₁ := univ) rfl (fun v _ => score v)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, smul_eq_mul,
    sum_boole, Nat.cast_id, balance] at total
  exact ⟨types, by omega⟩

lemma none_of_zero [Fintype V] (P : V → Prop) (h : (univ.filter P).card = 0) :
    ∀ v, ¬ P v := by
  intro v hv
  have := mem_filter.mpr ⟨mem_univ v, hv⟩
  rw [card_eq_zero.mp h] at this
  exact notMem_empty _ this

lemma unique_of_one [Fintype V] (P : V → Prop) (h : (univ.filter P).card = 1) :
    ∃! v, P v := by
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  have eq (v : V) : P v ↔ v = u := by
    simpa using (show v ∈ univ.filter P ↔ v ∈ ({u} : Finset V) by rw [hu])
  exact ⟨u, (eq u).mpr rfl, fun v hv => (eq v).mp hv⟩

lemma pair_of_two [Fintype V] [DecidableEq V] (P : V → Prop) (h : (univ.filter P).card = 2) :
    ∃ a b, a ≠ b ∧ ∀ w, P w ↔ w = a ∨ w = b := by
  obtain ⟨a,b,ne,hab⟩ := card_eq_two.mp h
  refine ⟨a,b,ne,fun w => ?_⟩
  simpa using (show w ∈ univ.filter P ↔ w ∈ ({a,b} : Finset V) by rw [hab])

/-- The only component that can fail to be an in-star has six vertices. -/
lemma one_branch (repair : H2) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (conn : ThreeConnected G) (dv : 3 ∣ Fintype.card V)
    (D : V → V → Prop) (adj : ∀ u v, D u v → G.Adj u v)
    (b x c d : V) (cd : c ≠ d)
    (enter : ∀ w, D w b ↔ w = x) (leave : ∀ w, D b w ↔ w = c ∨ w = d)
    (other : ∀ v, v ≠ b →
      ((∃! w, D v w) ∧ ∀ w, ¬ D w v) ∨
      ((∀ w, ¬ D v w) ∧ ∃ u t, u ≠ t ∧ ∀ w, D w v ↔ w = u ∨ w = t)) :
    HasP3Factor G := by
  have xb := (enter x).mpr rfl
  have bc := (leave c).mpr (.inl rfl)
  have bd := (leave d).mpr (.inr rfl)
  have incoming (t : V) (ht : D b t) :
      (∀ w, ¬ D t w) ∧ ∃ y, y ≠ b ∧ ∀ u, D u t ↔ u = b ∨ u = y := by
    rcases other t (adj _ _ ht).ne.symm with leaf | sink
    · exact (leaf.2 b ht).elim
    · exact ⟨sink.1, second_neighbour (fun u => D u t) b ht sink.2⟩
  obtain ⟨cStop, y, yb, cy⟩ := incoming c bc
  obtain ⟨dStop, z, zb, dz⟩ := incoming d bd
  have yc := (cy y).mpr (.inr rfl)
  have zd := (dz z).mpr (.inr rfl)
  have outgoing (a t : V) (ne : a ≠ b) (ha : D a t) :
      (∀ w, ¬ D w a) ∧ ∀ w, D a w ↔ w = t := by
    rcases other a ne with leaf | sink
    · exact ⟨leaf.2, fun w => ⟨fun hw => leaf.1.unique hw ha, fun e => e.symm ▸ ha⟩⟩
    · exact (sink.1 t ha).elim
  have xne := (adj _ _ xb).ne
  have cne := (adj _ _ bc).ne
  have dne := (adj _ _ bd).ne
  obtain ⟨xStart, xTo⟩ := outgoing x b xne xb
  obtain ⟨yStart, yTo⟩ := outgoing y c yb yc
  obtain ⟨zStart, zTo⟩ := outgoing z d zb zd
  have nd : [b,x,c,d,y,z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    grind
  let U : Set V := ({b,x,c,d,y,z} : Set V)ᶜ
  have out (v : V) : v ∈ U ↔ ¬ (v = b ∨ v = x ∨ v = c ∨ v = d ∨ v = y ∨ v = z) := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have closed (v w : V) (h : D v w) : v ∈ U ↔ w ∈ U := by
    rw [out, out]
    grind
  have rest := pack_on G D U adj closed (fun v hv =>
    other v (fun e => (out v).mp hv (.inl e)))
  exact repair_six repair G reg conn dv b x c d y z nd (adj _ _ xb) (adj _ _ bc)
    (adj _ _ bd) (adj _ _ yc) (adj _ _ zd) U out rest

theorem main : H1 → H2 → type_of% @OMA.S_mo_210576.main := by
  intro sparse repair V _ _ G _ reg conn dv
  obtain ⟨D, edges, div, cost⟩ := sparse V G reg conn dv
  obtain ⟨modes, count⟩ := count_branches G reg D edges div
  let O (v : V) := (univ.filter (D v)).card
  let I (v : V) := (univ.filter fun u => D u v).card
  let B := univ.filter fun v => O v = 2
  have small : B.card ≤ 1 := by
    change 3 * (∑ v, O v) = 2 * Fintype.card V + 3 * B.card at count
    change 3 * (∑ v, O v) ≤ 2 * Fintype.card V + 3 at cost
    omega
  have adj (v w : V) : D v w → G.Adj v w := fun h => (edges _ _ h).1
  have simple (v : V) (hv : v ∉ B) :
      ((∃! w, D v w) ∧ ∀ w, ¬ D w v) ∨
      ((∀ w, ¬ D v w) ∧ ∃ a b, a ≠ b ∧ ∀ w, D w v ↔ w = a ∨ w = b) := by
    rcases modes v with leaf | sink | fork
    · exact .inl ⟨unique_of_one _ leaf.1, none_of_zero _ leaf.2⟩
    · exact .inr ⟨none_of_zero _ sink.1, pair_of_two _ sink.2⟩
    · exact (hv (mem_filter.mpr ⟨mem_univ v, fork.1⟩)).elim
  by_cases h : B.Nonempty
  · obtain ⟨b,hb⟩ := h
    have out : O b = 2 := (mem_filter.mp hb).2
    have ins : I b = 1 := by
      have hb' : (O b = 1 ∧ I b = 0) ∨ (O b = 0 ∧ I b = 2) ∨ (O b = 2 ∧ I b = 1) :=
        modes b
      omega
    obtain ⟨x, hx, unique⟩ := unique_of_one (fun v => D v b) ins
    obtain ⟨c,d,ne,leave⟩ := pair_of_two (D b) out
    exact one_branch repair G reg conn dv D adj b x c d ne
      (fun w => ⟨unique w,fun e => e.symm ▸ hx⟩) leave
      (fun v hv => simple v fun m => hv (card_le_one.mp small v m b hb))
  · obtain ⟨T, valid, cover⟩ := pack_on G D Set.univ adj
      (fun _ _ _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _))
      (fun v _ => simple v fun m => h ⟨v,m⟩)
    exact ⟨T, fun t ht => ⟨(valid t ht).1, (valid t ht).2.1, (valid t ht).2.2.1⟩,
      fun v => cover v (Set.mem_univ _)⟩

/-- Orient a factor toward its centers. This attains the lower bound exactly. -/
lemma orient_factor [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (factor : HasP3Factor G) :
    ∃ D : V → V → Prop,
      (∀ u v, D u v → G.Adj u v ∧ ¬ D v u) ∧
      (∀ v, ((univ.filter (D v)).card +
        2 * (univ.filter fun u => D u v).card) % 3 = 1) ∧
      3 * (∑ v, (univ.filter (D v)).card) = 2 * Fintype.card V := by
  obtain ⟨T, good, cover⟩ := factor
  obtain ⟨D, defD⟩ : ∃ D : V → V → Prop, ∀ v w,
      D v w ↔ ∃ t ∈ T, (v = t.1 ∨ v = t.2.2) ∧ w = t.2.1 :=
    ⟨fun v w => ∃ t ∈ T, (v = t.1 ∨ v = t.2.2) ∧ w = t.2.1, fun _ _ => Iff.rfl⟩
  have edges (v w : V) (arc : D v w) : G.Adj v w ∧ ¬ D w v := by
    obtain ⟨t, ht, h, rfl⟩ := (defD v w).mp arc
    obtain ⟨ab,bc,_⟩ := good t ht
    constructor
    · rcases h with rfl | rfl
      · exact ab
      · exact bc.symm
    · rw [defD]
      rintro ⟨s, hs, side, _⟩
      have eq : s = t := (cover t.2.1).unique
        ⟨hs, by tauto⟩ ⟨ht, .inr (.inl rfl)⟩
      subst s
      exact side.elim ab.ne.symm bc.ne
  let O (v : V) := univ.filter (D v)
  let I (v : V) := univ.filter fun u => D u v
  have localType (v : V) : ((O v).card = 0 ∧ (I v).card = 2) ∨
      ((O v).card = 1 ∧ (I v).card = 0) := by
    obtain ⟨t, ⟨ht, hit⟩, unique⟩ := cover v
    obtain ⟨ab,bc,ac⟩ := good t ht
    have out (w : V) : w ∈ O v ↔ (v = t.1 ∨ v = t.2.2) ∧ w = t.2.1 := by
      rw [show O v = univ.filter (D v) from rfl, mem_filter, and_iff_right (mem_univ _), defD]
      constructor
      · rintro ⟨s,hs,h,e⟩
        obtain rfl := unique s ⟨hs, by tauto⟩
        exact ⟨h,e⟩
      · exact fun he => ⟨t,ht,he⟩
    have inn (w : V) : w ∈ I v ↔ (w = t.1 ∨ w = t.2.2) ∧ v = t.2.1 := by
      simp only [I, mem_filter, mem_univ, true_and, defD]
      constructor
      · rintro ⟨s,hs,h,e⟩
        obtain rfl := unique s ⟨hs, .inr (.inl e)⟩
        exact ⟨h,e⟩
      · exact fun he => ⟨t,ht,he⟩
    by_cases center : v = t.2.1
    · have nl : ¬(v = t.1 ∨ v = t.2.2) := by
        rw [center]
        exact fun h => h.elim ab.ne.symm bc.ne
      left
      constructor
      · apply card_eq_zero.mpr
        ext w
        simp [out, nl]
      · apply card_eq_two.mpr
        refine ⟨t.1, t.2.2, ac, ?_⟩
        ext w
        rw [inn, and_iff_left center, mem_insert, mem_singleton]
    · have side : v = t.1 ∨ v = t.2.2 := by tauto
      right
      constructor
      · apply card_eq_one.mpr
        refine ⟨t.2.1, ?_⟩
        ext w
        simp only [out, and_iff_right side, mem_singleton]
      · apply card_eq_zero.mpr
        ext w
        simp [inn, center]
  have div (v : V) : ((O v).card + 2 * (I v).card) % 3 = 1 := by
    rcases localType v with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h, k] <;> decide
  have zero : (univ.filter fun v => (O v).card = 2) = ∅ := by
    ext v
    have := localType v
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    omega
  obtain ⟨_, count⟩ := count_branches G reg D edges div
  change 3 * (∑ v, (O v).card) = 2 * Fintype.card V +
    3 * (univ.filter fun v => (O v).card = 2).card at count
  rw [zero, card_empty, mul_zero, add_zero] at count
  exact ⟨D, edges, div, count⟩

/-- Consequently the proposed steps together are equivalent to the target. -/
theorem necessary (full : type_of% @OMA.S_mo_210576.main) : H1 ∧ H2 := by
  constructor
  · intro V _ _ G _ reg conn dv
    obtain ⟨D,edges,div,count⟩ := orient_factor G reg (full V G reg conn dv)
    exact ⟨D,edges,div,by omega⟩
  · intro V _ _ G _ reg conn dv
    have h := full V G reg conn dv
    intros
    exact h

end OMA.R_mo_210576_R3
