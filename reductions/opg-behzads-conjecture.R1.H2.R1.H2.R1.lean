import OMAReductions.R_opg_behzads_conjecture_R1_H2_R1

-- Reduction opg-behzads-conjecture.R1.H2.R1.H2.R1 of step opg-behzads-conjecture.R1.H2.R1.H2
-- Credit: @marksbuild

namespace OMA.R_opg_behzads_conjecture_R1_H2_R1_H2_R1

/-! Remove a vertex color and keep the edge coloring. After freezing the
exterior, recoloring the star is a system of distinct representatives.
A tight subfamily is an obstruction precisely when its available colors
contain every color available to the center. Intersections of obstructions
are obstructions. It therefore suffices to enlarge the least obstruction.

We also discharge all orders up to d+2. At order d+2 the complement is
a perfect matching. The two labels of each missing edge sum to d+3, so
the zero residue is absent from both the vertex and edge colors. -/

open OMA.S_opg_behzads_conjecture Finset
open scoped Classical

variable {V C I : Type} [DecidableEq C]

/-- Add one new slot with list A to a family L. Exactly the tight subfamilies
of L are obstructions when their colors contain A. -/
theorem extra_slot (L : I → Finset C) (A : Finset C) :
    (∃ (f : I → C) (a : C), Function.Injective f ∧ (∀ i, f i ∈ L i) ∧
        a ∈ A ∧ ∀ i, f i ≠ a) ↔
    (∀ s : Finset I, s.card ≤ (s.biUnion L).card) ∧
    (∀ s : Finset I, s.card = (s.biUnion L).card → ¬ A ⊆ s.biUnion L) := by
  classical
  let T : Option I → Finset C := fun o => o.elim A L
  let e : I ↪ Option I := ⟨some, fun _ _ h => Option.some.inj h⟩
  have es (i : I) : e i = some i := rfl
  have plain (s : Finset I) : (s.map e).biUnion T = s.biUnion L := by
    ext x
    simp [es,T]
  have added (s : Finset I) :
      (insert none (s.map e)).biUnion T = A ∪ s.biUnion L := by
    rw [biUnion_insert, plain]
    rfl
  have fresh (s : Finset I) : none ∉ s.map e := by simp [e]
  constructor
  · rintro ⟨f, a, inj, mem, ha, ne⟩
    let g : Option I → C := fun o => o.elim a f
    have hg : Function.Injective g := by
      intro i j
      cases i with
      | none =>
        cases j with
        | none => exact fun _ => rfl
        | some j => exact fun h => (ne j h.symm).elim
      | some i =>
        cases j with
        | none => exact fun h => (ne i h).elim
        | some j => exact fun h => congrArg some (inj (show f i = f j from h))
    have hgmem : ∀ i, g i ∈ T i := by
      rintro (_|i)
      · exact ha
      · exact mem i
    have hall := (all_card_le_biUnion_card_iff_exists_injective T).mpr ⟨g,hg,hgmem⟩
    constructor
    · intro s
      simpa only [plain,card_map] using hall (s.map e)
    · intro s eq sub
      have h := hall (insert none (s.map e))
      rw [added, card_insert_of_notMem (fresh s), card_map, union_eq_right.mpr sub] at h
      omega
  · rintro ⟨base, tight⟩
    have hall : ∀ t : Finset (Option I), t.card ≤ (t.biUnion T).card := by
      intro t
      let s := t.preimage e e.injective.injOn
      have lift : ∀ i, some i ∈ t ↔ some i ∈ s.map e := by
        intro i
        simp [s,es]
      by_cases h : none ∈ t
      · have ht : t = insert none (s.map e) := by
          ext o
          cases o with
          | none => simp [h]
          | some i => simp only [mem_insert, reduceCtorEq, false_or, lift i]
        rw [ht,added,card_insert_of_notMem (fresh s),card_map]
        have lo := base s
        have le := card_le_card (subset_union_right (s₁:=A) (s₂:=s.biUnion L))
        by_contra fail
        have eq := eq_of_subset_of_card_le
          (show s.biUnion L ⊆ A ∪ s.biUnion L from subset_union_right) (by omega)
        exact tight s (by omega) (by rw [eq]; exact subset_union_left)
      · have ht : t = s.map e := by
          ext o
          cases o with
          | none => simp [h,fresh]
          | some i => exact lift i
        rw [ht,plain,card_map]
        exact base s
    obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
    refine ⟨fun i => g (some i), g none, inj.comp e.injective, fun i => mem (some i), mem none, ?_⟩
    intro i hi
    have ho : some i = none := inj hi
    contradiction

/-- For an edge-feasible family, tight sets have tight intersections, and
taking the list union preserves such intersections exactly. -/
theorem tight_intersection [DecidableEq I] (L : I → Finset C)
    (base : ∀ s : Finset I, s.card ≤ (s.biUnion L).card) {s t : Finset I}
    (hs : s.card = (s.biUnion L).card) (ht : t.card = (t.biUnion L).card) :
    (s ∩ t).card = ((s ∩ t).biUnion L).card ∧
    (s ∩ t).biUnion L = s.biUnion L ∩ t.biUnion L := by
  have sub : (s ∩ t).biUnion L ⊆ s.biUnion L ∩ t.biUnion L := by
    exact subset_inter
      (biUnion_subset_biUnion_of_subset_left L inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left L inter_subset_right)
  have unionBound := base (s ∪ t)
  rw [union_biUnion] at unionBound
  have interBound := base (s ∩ t)
  have le := card_le_card sub
  have d₁ := card_union_add_card_inter s t
  have d₂ := card_union_add_card_inter (s.biUnion L) (t.biUnion L)
  exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩

/-- If the center is blocked despite edge feasibility, there is a least
collection of edges responsible. It lies inside every other such collection. -/
theorem least_blocker (L : I → Finset C) (A : Finset C)
    (base : ∀ s : Finset I, s.card ≤ (s.biUnion L).card)
    (blocked : ∃ s : Finset I, s.card = (s.biUnion L).card ∧ A ⊆ s.biUnion L) :
    ∃ s : Finset I, s.card = (s.biUnion L).card ∧ A ⊆ s.biUnion L ∧
      ∀ t : Finset I, t.card = (t.biUnion L).card → A ⊆ t.biUnion L → s ⊆ t := by
  classical
  let P (n : ℕ) := ∃ s : Finset I, s.card = n ∧ s.card = (s.biUnion L).card ∧
    A ⊆ s.biUnion L
  have existsN : ∃ n, P n := by
    obtain ⟨s,h⟩ := blocked
    exact ⟨s.card,s,rfl,h⟩
  obtain ⟨s,card,ts,sa⟩ := Nat.find_spec existsN
  refine ⟨s,ts,sa,?_⟩
  intro t tt ta
  obtain ⟨ti,eq⟩ := tight_intersection L base ts tt
  have ai : A ⊆ (s ∩ t).biUnion L := by rw [eq]; exact subset_inter sa ta
  have lo : Nat.find existsN ≤ (s ∩ t).card :=
    Nat.find_min' existsN ⟨s ∩ t,rfl,ti,ai⟩
  have si : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact si ▸ (show s ∩ t ⊆ t from inter_subset_right)


omit [DecidableEq C] in
/-- Assemble the star and the center from distinct representatives. -/
private theorem assemble (G : SimpleGraph V) (x : V)
    (cv : V → C) (ce : G.edgeSet → C)
    (out : (∀ u v, u ≠ x → v ≠ x → G.Adj u v → cv u ≠ cv v) ∧
      (∀ e f : G.edgeSet, G.lineGraph.Adj e f → ce e ≠ ce f) ∧
      (∀ (e : G.edgeSet) v, v ≠ x → v ∈ (e : Sym2 V) → ce e ≠ cv v))
    (f : {e : G.edgeSet // x ∈ (e : Sym2 V)} → C) (a : C)
    (inj : Function.Injective f)
    (mem : ∀ i, (∀ y : V, y ≠ x → y ∈ (i.val : Sym2 V) → f i ≠ cv y) ∧
      (∀ g : G.edgeSet, x ∉ (g : Sym2 V) → G.lineGraph.Adj i.val g → f i ≠ ce g))
    (ha : ∀ y, G.Adj x y → a ≠ cv y) (ne : ∀ i, f i ≠ a) :
    ∃ (v : V → C) (e : G.edgeSet → C), IsTotalColoring G v e := by
  let v : V → C := fun y => if y = x then a else cv y
  let e : G.edgeSet → C := fun b => if h : x ∈ (b : Sym2 V) then f ⟨b,h⟩ else ce b
  have oldv (y : V) (ny : y ≠ x) : v y = cv y := if_neg ny
  have olde (b : G.edgeSet) (nb : x ∉ (b : Sym2 V)) : e b = ce b := dif_neg nb
  have newe (b : G.edgeSet) (hb : x ∈ (b : Sym2 V)) : e b = f ⟨b,hb⟩ := dif_pos hb
  have newv : v x = a := if_pos rfl
  have cross (b c : G.edgeSet) (hb : x ∈ (b : Sym2 V)) (hc : x ∉ (c : Sym2 V))
      (adj : G.lineGraph.Adj b c) : e b ≠ e c := by
    rw [newe b hb, olde c hc]
    exact (mem ⟨b,hb⟩).2 c hc adj
  refine ⟨v, e, ?_, ?_, ?_⟩
  · intro y z adj
    by_cases hy : y = x
    · subst y
      rw [newv, oldv z adj.ne.symm]
      exact ha z adj
    by_cases hz : z = x
    · subst z
      rw [newv, oldv y hy]
      exact (ha y adj.symm).symm
    rw [oldv y hy, oldv z hz]
    exact out.1 y z hy hz adj
  · intro b c hbc share
    have adj := SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hbc,share⟩
    by_cases hb : x ∈ (b : Sym2 V)
    · by_cases hc : x ∈ (c : Sym2 V)
      · rw [newe b hb, newe c hc]
        exact fun eq => hbc (congrArg Subtype.val (inj eq))
      · exact cross b c hb hc adj
    by_cases hc : x ∈ (c : Sym2 V)
    · exact (cross c b hc hb adj.symm).symm
    rw [olde b hb, olde c hc]
    exact out.2.1 _ _ adj
  · intro b y bym
    by_cases hy : y = x
    · subst y
      rw [newv, newe b bym]
      exact ne _
    rw [oldv y hy]
    by_cases hb : x ∈ (b : Sym2 V)
    · rw [newe b hb]
      exact (mem ⟨b,hb⟩).1 _ hy bym
    rw [olde b hb]
    exact out.2.2 b y hy bym

-- Adapted from the cyclic coloring by Oceanswave.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb5f3760eaf1349bb63179bec87c5005ee63ccef/proofs/opg-behzads-conjecture.R2.H2.R1.H1.lean (via LTS Wiki)
private theorem small_order [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hV : Fintype.card V ≤ d + 1) :
    ∃ (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)), IsTotalColoring G cv ce := by
  let m : ℕ := if (d + 1) % 2 = 1 then d + 1 else d + 2
  have ⟨hm_odd, hm_le, hm_pos, hV_le⟩ :
      m % 2 = 1 ∧ m ≤ d + 2 ∧ 0 < m ∧ Fintype.card V ≤ m := by
    dsimp only [m]
    split_ifs <;> omega
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let idx : V → ℕ := fun v ↦ (e v : ℕ)
  have hidx_lt (v : V) : idx v < m := lt_of_lt_of_le (e v).isLt hV_le
  have hidx_inj : Function.Injective idx := fun u v h ↦ e.injective (Fin.ext h)
  have same {u v : V} (h : Nat.ModEq m (idx u) (idx v)) : u=v :=
    hidx_inj (h.eq_of_lt_of_lt (hidx_lt _) (hidx_lt _))
  let cv : V → Fin (d + 2) :=
    fun v ↦ ⟨(2 * idx v) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩
  let f : { g : V → V → Fin (d + 2) // ∀ a b, g a b = g b a } :=
    ⟨fun u v ↦ ⟨(idx u + idx v) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩,
      fun u v ↦ Fin.ext (congrArg (· % m) (Nat.add_comm (idx u) (idx v)))⟩
  let ce : G.edgeSet → Fin (d + 2) := fun edge ↦ Sym2.lift f edge.1
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj hcol
    have hval : (2 * idx u) % m = (2 * idx v) % m := congrArg Fin.val hcol
    exact hadj.ne (same (Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm_odd)) hval))
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ⟨v, hv₁, hv₂⟩ hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    have hval : (idx v + idx u) % m = (idx v + idx w) % m := by
      simpa only [ce, f, Sym2.lift_mk] using congrArg Fin.val hcol
    have huw : u=w := same (Nat.ModEq.add_left_cancel' (idx v) hval)
    subst w
    exact hne rfl
  · rintro ⟨e₁, he₁⟩ v hv hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hadj : G.Adj v u := G.mem_edgeSet.mp he₁
    have hval : (idx v + idx u) % m = (2 * idx v) % m := by
      simpa only [ce, cv, f, Sym2.lift_mk] using congrArg Fin.val hcol
    rw [two_mul] at hval
    exact hadj.ne (same (Nat.ModEq.add_left_cancel' (idx v) hval)).symm


/-- Label opposite pairs by complementary numbers. -/
theorem complementary_labels {V : Type} [Fintype V] (f : V → V)
    (inv : Function.Involutive f) (ne : ∀ u, f u ≠ u) :
    Fintype.card V % 2 = 0 ∧
    ∃ p : V → ℕ, Function.Injective p ∧ (∀ u, 1 ≤ p u) ∧
      (∀ u, p u ≤ Fintype.card V) ∧ (∀ u, p u + p (f u) = Fintype.card V + 1) := by
  classical
  let e := Fintype.equivFin V
  let P := fun u => (e u).val < (e (f u)).val
  have flip (u : V) : P (f u) ↔ ¬ P u := by
    have neq : (e (f u)).val ≠ (e u).val := fun h => ne u (e.injective (Fin.ext h))
    unfold P
    rw [inv u]
    omega
  let turn : {u // P u} ≃ {u // ¬ P u} :=
    { toFun := fun u => ⟨f u, fun h => (flip u).mp h u.property⟩
      invFun := fun u => ⟨f u, (flip u).mpr u.property⟩
      left_inv := fun u => Subtype.ext (inv u)
      right_inv := fun u => Subtype.ext (inv u) }
  let k := Fintype.card {u // P u}
  have twice : Fintype.card V = 2*k := by
    have eq := Fintype.card_congr turn
    have add := Fintype.card_subtype_compl P
    unfold k
    omega
  let first : V → {u // P u} :=
    fun u => if h : P u then ⟨u,h⟩ else ⟨f u,(flip u).mpr h⟩
  have pick (u : V) : (first u).val = if P u then u else f u := by
    unfold first
    split <;> rfl
  have same (u : V) : first (f u) = first u := by
    apply Subtype.ext
    by_cases h : P u <;> simp [pick,flip,inv u,h]
  let rank := Fintype.equivFin {u // P u}
  let idx := fun u => (rank (first u)).val + 1
  have lo (u : V) : 1 ≤ idx u := Nat.succ_pos _
  have hi (u : V) : idx u ≤ k := (rank (first u)).isLt
  let p := fun u => if P u then idx u else Fintype.card V + 1 - idx u
  refine ⟨by omega,p,?_,?_,?_,?_⟩
  · intro u v eq
    have h₁ := lo u
    have h₂ := hi u
    have h₃ := lo v
    have h₄ := hi v
    have aux (he : idx u = idx v) : (first u).val = (first v).val :=
      congrArg Subtype.val (rank.injective (Fin.ext (Nat.succ.inj he)))
    dsimp only [p] at eq
    split_ifs at eq with hu hv hv
    · simpa only [pick,if_pos hu,if_pos hv] using aux eq
    · omega
    · omega
    · have h := aux (by omega)
      rw [pick,pick,if_neg hu,if_neg hv] at h
      exact inv.injective h
  · intro u
    have := lo u
    have := hi u
    unfold p
    split <;> omega
  · intro u
    have := lo u
    have := hi u
    unfold p
    split <;> omega
  · intro u
    have hidx : idx (f u) = idx u := by dsimp only [idx]; rw [same]
    have := hi u
    dsimp only [p]
    by_cases h : P u <;> simp only [flip,hidx,h,if_true,if_false,not_true_eq_false,not_false_eq_true] <;> omega

/-- Deleting a perfect matching from an even complete graph permits using the
odd modulus one larger than the order. The residue zero never occurs. -/
theorem one_missing {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (reg : G.IsRegularOfDegree d) (size : Fintype.card V = d + 2) :
    ∃ (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)), IsTotalColoring G cv ce := by
  classical
  have ex (v : V) : ∃! u, Gᶜ.Adj v u := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    rw [G.degree_compl, reg v, size]
    omega
  let f := fun v => (ex v).choose
  have paired (v : V) : Gᶜ.Adj v (f v) := (ex v).choose_spec.1
  have inv : Function.Involutive f := fun v => (ex (f v)).unique (paired _) (paired v).symm
  obtain ⟨even,p,inj,lo,hi,sum⟩ := complementary_labels f inv (fun v => (paired v).ne.symm)
  let m := Fintype.card V + 1
  have hi' (v : V) : p v < m := Nat.lt_succ_of_le (hi v)
  have avoid (v w : V) (h : v = w ∨ G.Adj v w) : p v + p w ≠ m := by
    intro eq
    have ew : w = f v := inj (Nat.add_left_cancel (eq.trans (sum v).symm))
    subst w
    have fp := paired v
    rw [SimpleGraph.compl_adj] at fp
    exact h.elim fp.1 fp.2
  let val := fun i j : ℕ => if m < i+j then i+j-m-1 else i+j-1
  let color : V → V → Fin (d+2) :=
    fun v w => ⟨min (d+1) (val (p v) (p w)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  have formula (v w : V) (h : v = w ∨ G.Adj v w) :
      (color v w).val = val (p v) (p w) := by
    have := avoid v w h
    have hv := hi' v
    have hw := hi' w
    dsimp only [color]
    apply min_eq_right
    dsimp only [val,m] at *
    split <;> omega
  have symm (u v : V) : color u v = color v u := by
    simp only [color,val,Nat.add_comm (p u) (p v)]
  have row (v u w : V) (hu : v = u ∨ G.Adj v u) (hw : v = w ∨ G.Adj v w)
      (eq : color v u = color v w) : u = w := by
    apply inj
    have col := congrArg Fin.val eq
    rw [formula v u hu, formula v w hw] at col
    have := lo u
    have := hi' u
    have := lo v
    have := hi' v
    have := lo w
    have := hi' w
    dsimp only [val] at col
    split_ifs at col <;> omega
  let cv := fun v => color v v
  let ce : G.edgeSet → Fin (d+2) := fun b => Sym2.lift ⟨color,symm⟩ b.val
  refine ⟨cv,ce,?_,?_,?_⟩
  · intro u v adj eq
    apply adj.ne
    apply inj
    have col := congrArg Fin.val eq
    dsimp only [cv] at col
    rw [formula u u (.inl rfl), formula v v (.inl rfl)] at col
    have := lo u
    have := lo v
    dsimp only [val,m] at col
    split_ifs at col <;> omega
  · rintro ⟨b,hb⟩ ⟨c,hc⟩ ne ⟨v,hv,hw⟩ eq
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hw
    have col : color v u = color v w := by simpa only [ce,Sym2.lift_mk] using eq
    have uw := row v u w (.inr (G.mem_edgeSet.mp hb)) (.inr (G.mem_edgeSet.mp hc)) col
    subst w
    exact ne rfl
  · rintro ⟨b,hb⟩ v hv eq
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
    have col : color v u = color v v := by simpa only [ce,cv,Sym2.lift_mk] using eq
    have adj := G.mem_edgeSet.mp hb
    exact adj.ne.symm (row v u v (.inr adj) (.inl rfl) col)

/-- The palette outside the neighbors has at least two elements. -/
private theorem center_room [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (reg : G.IsRegularOfDegree d) (x : V) (cv : V → Fin (d+2)) :
    2 ≤ (univ.filter (fun c => ∀ y, G.Adj x y → c ≠ cv y)).card := by
  let used := (G.neighborFinset x).image cv
  have bound : used.card ≤ d :=
    card_image_le.trans (le_of_eq ((G.card_neighborFinset_eq_degree x).trans (reg x)))
  have sub : (univ \ used) ⊆ univ.filter (fun c => ∀ y, G.Adj x y → c ≠ cv y) := by
    intro c h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro y adj eq
    exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨y,(G.mem_neighborFinset x y).mpr adj,eq.symm⟩)
  have := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at this
  omega

/-- Color all edges and all vertices except a single center. Colors on its
incident edges may later change. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → d + 3 ≤ Fintype.card V → G.IsRegularOfDegree d → ¬ G.IsBipartite →
    ¬ Nonempty (G.lineGraph.Coloring (Fin d)) →
  ∃ (x : V) (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)),
    (∀ u v, u ≠ x → v ≠ x → G.Adj u v → cv u ≠ cv v) ∧
    (∀ e f : G.edgeSet, G.lineGraph.Adj e f → ce e ≠ ce f) ∧
    (∀ (e : G.edgeSet) v, v ≠ x → v ∈ (e : Sym2 V) → ce e ≠ cv v)

/-- Enlarge a least blocking family. Only sets of at most its size have to
be unblocked in this move. The center is kept fixed. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → d + 3 ≤ Fintype.card V → G.IsRegularOfDegree d → ¬ G.IsBipartite →
    ¬ Nonempty (G.lineGraph.Coloring (Fin d)) →
  ∀ x : V,
  let J := {e : G.edgeSet // x ∈ (e : Sym2 V)}
  let valid := fun (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)) =>
    (∀ u v, u ≠ x → v ≠ x → G.Adj u v → cv u ≠ cv v) ∧
    (∀ e f : G.edgeSet, G.lineGraph.Adj e f → ce e ≠ ce f) ∧
    (∀ (e : G.edgeSet) v, v ≠ x → v ∈ (e : Sym2 V) → ce e ≠ cv v)
  let A := fun (cv : V → Fin (d+2)) =>
    univ.filter (fun c => ∀ y, G.Adj x y → c ≠ cv y)
  let L := fun (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)) (i : J) =>
    univ.filter fun c =>
      (∀ y : V, y ≠ x → y ∈ (i.val : Sym2 V) → c ≠ cv y) ∧
      (∀ g : G.edgeSet, x ∉ (g : Sym2 V) → G.lineGraph.Adj i.val g → c ≠ ce g)
  let blocks := fun cv ce (s : Finset J) =>
    s.card = (s.biUnion (L cv ce)).card ∧ A cv ⊆ s.biUnion (L cv ce)
  ∀ cv ce, valid cv ce → ∀ s, 2 ≤ s.card → blocks cv ce s →
    (∀ t, blocks cv ce t → s ⊆ t) →
    ∃ cv' ce', valid cv' ce' ∧ ∀ t, blocks cv' ce' t → s.card < t.card

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R1_H2_R1.H2 := by
  intro initial improve V _ _ G _ d hd _ reg nb classII
  by_cases small : Fintype.card V ≤ d + 1
  · exact small_order G d small
  by_cases near : Fintype.card V = d + 2
  · exact one_missing G d reg near
  have large : d + 3 ≤ Fintype.card V := by omega
  obtain ⟨x,v₀,e₀,p₀⟩ := initial V G d hd large reg nb classII
  let J := {e : G.edgeSet // x ∈ (e : Sym2 V)}
  let valid := fun (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)) =>
    (∀ u v, u ≠ x → v ≠ x → G.Adj u v → cv u ≠ cv v) ∧
    (∀ e f : G.edgeSet, G.lineGraph.Adj e f → ce e ≠ ce f) ∧
    (∀ (e : G.edgeSet) v, v ≠ x → v ∈ (e : Sym2 V) → ce e ≠ cv v)
  let A := fun (cv : V → Fin (d+2)) =>
    univ.filter (fun c => ∀ y, G.Adj x y → c ≠ cv y)
  let L := fun (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)) (i : J) =>
    univ.filter fun c =>
      (∀ y : V, y ≠ x → y ∈ (i.val : Sym2 V) → c ≠ cv y) ∧
      (∀ g : G.edgeSet, x ∉ (g : Sym2 V) → G.lineGraph.Adj i.val g → c ≠ ce g)
  let blocks := fun cv ce (s : Finset J) =>
    s.card = (s.biUnion (L cv ce)).card ∧ A cv ⊆ s.biUnion (L cv ce)
  by_contra no
  have obstruction (v : V → Fin (d+2)) (e : G.edgeSet → Fin (d+2)) (p : valid v e) :
      ∃ s : Finset J, blocks v e s ∧ ∀ t, blocks v e t → s ⊆ t := by
    have base : ∀ s : Finset J, s.card ≤ (s.biUnion (L v e)).card := by
      apply (all_card_le_biUnion_card_iff_exists_injective (L v e)).mpr
      refine ⟨fun i => e i.val, ?_, ?_⟩
      · intro i j eq
        by_contra ne
        have ij : G.lineGraph.Adj i.val j.val := SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨fun h => ne (Subtype.ext h),x,i.property,j.property⟩
        exact p.2.1 _ _ ij eq
      · intro i
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · intro y ny mem
          exact p.2.2 _ _ ny mem
        · exact fun g _ adj => p.2.1 _ g adj
    have bad : ∃ s : Finset J, blocks v e s := by
      by_contra good
      obtain ⟨f,a,inj,mem,ha,ne⟩ := (extra_slot (L v e) (A v)).mpr
        ⟨base, fun s eq sub => good ⟨s,eq,sub⟩⟩
      apply no
      exact assemble G x v e p f a inj (fun i => (mem_filter.mp (mem i)).2)
        (mem_filter.mp ha).2 ne
    obtain ⟨s,eq,sub,least⟩ := least_blocker (L v e) (A v) base bad
    exact ⟨s,⟨eq,sub⟩,fun t ht => least t ht.1 ht.2⟩
  let rank := fun k : ℕ =>
    ∃ v e, valid v e ∧ ∃ s : Finset J, blocks v e s ∧
      (∀ t, blocks v e t → s ⊆ t) ∧ Fintype.card J - s.card = k
  have start : ∃ k, rank k := by
    obtain ⟨s,h,least⟩ := obstruction v₀ e₀ p₀
    exact ⟨_,v₀,e₀,p₀,s,h,least,rfl⟩
  obtain ⟨v,e,p,s,h,least,eq⟩ := Nat.find_spec start
  have room : 2 ≤ s.card := by
    rw [h.1]
    exact (center_room G d reg x v).trans (card_le_card h.2)
  obtain ⟨v',e',p',better⟩ := improve V G d hd large reg nb classII x v e p s room h least
  obtain ⟨t,ht,least'⟩ := obstruction v' e' p'
  have lt : s.card < t.card := better t ht
  have upper : t.card ≤ Fintype.card J := card_le_univ t
  have lower : Nat.find start ≤ Fintype.card J - t.card :=
    Nat.find_min' start ⟨v',e',p',t,ht,least',rfl⟩
  omega

end OMA.R_opg_behzads_conjecture_R1_H2_R1_H2_R1
