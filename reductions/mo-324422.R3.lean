import OMAStatements.S_mo_324422
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Powerset

/-!
# Adding a star by repairing minimal Hall obstructions

Credit: @Ethant35

Colour the subgraph induced on W. When inserting v, the new objects are
the edges to old neighbours, and v itself. Each has at least two available
colours. Every two of these objects conflict, so Hall is exact here.

H1 only concerns edge lists. H2 assumes that all edge subfamilies already
pass Hall and treats a tight family absorbing every colour available at v.
In both steps only one minimal obstruction of size k needs repair. Previously
satisfied tests on at most k objects must survive, but larger subfamilies
are unrestricted. In particular no colours are prescribed on the new star.

We prove that an obstruction has at least three objects, exactly one less
colour than objects, and loses no colour when any one object is deleted.
We also prove the finite improvement argument and the full extension step.
-/

namespace OMA.R_mo_324422_R3

open Finset

/-- Repair a minimal obstruction involving only the edge lists. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ), G.IsRegularOfDegree Δ →
    ∀ (W : Finset V) (v : V), v ∉ W →
    let Patch (U : Finset V) := {c : (V → Fin (Δ + 2)) × (Sym2 V → Fin (Δ + 2)) //
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c.1 x ≠ c.1 y) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y ≠ z →
        c.2 s(x,y) ≠ c.2 s(x,z)) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c.2 s(x,y) ≠ c.1 x)}
    let Leaf := {x : V // x ∈ W ∧ G.Adj v x}
    let L (c : Patch W) (i : Option Leaf) : Finset (Fin (Δ + 2)) := i.elim
      (univ.filter (fun a => ∀ y ∈ W, G.Adj v y → a ≠ c.val.1 y))
      (fun x => univ.filter (fun a => a ≠ c.val.1 x ∧
         ∀ y ∈ W, G.Adj x y → a ≠ c.val.2 s(x.val,y)))
    let ok (c : Patch W) (S : Finset (Option Leaf)) := #S ≤ #(S.biUnion (L c))
    ∀ (c : Patch W) (S : Finset (Option Leaf)), none ∉ S →
    3 ≤ #S → #(S.biUnion (L c)) + 1 = #S → (∀ T ⊂ S, ok c T) →
    (∀ i ∈ S, (S.erase i).biUnion (L c) = S.biUnion (L c)) →
    ∃ d : Patch W, ok d S ∧ ∀ T, none ∉ T → #T ≤ #S → ok c T → ok d T

/-- When the edge lists pass Hall, free a colour for the centre in a tight set. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ), G.IsRegularOfDegree Δ →
    ∀ (W : Finset V) (v : V), v ∉ W →
    let Patch (U : Finset V) := {c : (V → Fin (Δ + 2)) × (Sym2 V → Fin (Δ + 2)) //
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c.1 x ≠ c.1 y) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y ≠ z →
        c.2 s(x,y) ≠ c.2 s(x,z)) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c.2 s(x,y) ≠ c.1 x)}
    let Leaf := {x : V // x ∈ W ∧ G.Adj v x}
    let L (c : Patch W) (i : Option Leaf) : Finset (Fin (Δ + 2)) := i.elim
      (univ.filter (fun a => ∀ y ∈ W, G.Adj v y → a ≠ c.val.1 y))
      (fun x => univ.filter (fun a => a ≠ c.val.1 x ∧
         ∀ y ∈ W, G.Adj x y → a ≠ c.val.2 s(x.val,y)))
    let ok (c : Patch W) (S : Finset (Option Leaf)) := #S ≤ #(S.biUnion (L c))
    let edges (c : Patch W) := ∀ T, none ∉ T → ok c T
    ∀ (c : Patch W) (S : Finset (Option Leaf)), edges c → none ∈ S →
    3 ≤ #S → #(S.biUnion (L c)) + 1 = #S → (∀ T ⊂ S, ok c T) →
    (∀ i ∈ S, (S.erase i).biUnion (L c) = S.biUnion (L c)) →
    ∃ d : Patch W, edges d ∧ ok d S ∧ ∀ T, #T ≤ #S → ok c T → ok d T

variable {I A : Type} [DecidableEq A]

theorem circuit_of_minimal [DecidableEq I] (L : I → Finset A)
    (two : ∀ i, 2 ≤ #(L i)) (S : Finset I)
    (bad : ¬ #S ≤ #(S.biUnion L)) (minimal : ∀ T ⊂ S, #T ≤ #(T.biUnion L)) :
    3 ≤ #S ∧ #(S.biUnion L) + 1 = #S ∧
    (∀ i ∈ S, (S.erase i).biUnion L = S.biUnion L) := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hS
  have two' : 2 ≤ #(S.biUnion L) := (two i).trans (card_le_card (by
    intro a ha
    exact mem_biUnion.mpr ⟨i, hi, ha⟩))
  have step (j : I) (hj : j ∈ S) :
      #(S.biUnion L) + 1 = #S ∧ (S.erase j).biUnion L = S.biUnion L := by
    have lo := minimal _ (erase_ssubset hj)
    rw [card_erase_of_mem hj] at lo
    have sub := biUnion_subset_biUnion_of_subset_left L (erase_subset j S)
    have up := card_le_card sub
    exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩
  exact ⟨by omega, (step i hi).1, fun j hj => (step j hj).2⟩


/-- Clear deficient circuits in increasing order of size. At each fixed size,
choose a maximal attainable family of successful tests. -/
theorem clear [DecidableEq I] [Fintype I] {C : Type}
    (P : C → Prop) (B : Finset I → Prop)
    (down : ∀ S T, B S → T ⊆ S → B T)
    (L : C → I → Finset A) (two : ∀ c i, 2 ≤ #(L c i))
    (start : ∃ c, P c)
    (repair : ∀ c, P c → ∀ S, B S →
      3 ≤ #S → #(S.biUnion (L c)) + 1 = #S → (∀ T ⊂ S, #T ≤ #(T.biUnion (L c))) →
      (∀ i ∈ S, (S.erase i).biUnion (L c) = S.biUnion (L c)) →
      ∃ d, P d ∧ #S ≤ #(S.biUnion (L d)) ∧
        ∀ T, B T → #T ≤ #S → #T ≤ #(T.biUnion (L c)) → #T ≤ #(T.biUnion (L d))) :
    ∃ c, P c ∧ ∀ S, B S → #S ≤ #(S.biUnion (L c)) := by
  classical
  have upto (n : ℕ) : ∃ c, P c ∧ ∀ S, B S → #S ≤ n → #S ≤ #(S.biUnion (L c)) := by
    induction n with
    | zero =>
      obtain ⟨c, hc⟩ := start
      exact ⟨c, hc, fun _ _ h => h.trans (Nat.zero_le _)⟩
    | succ n ih =>
      let ready (c : C) := P c ∧ ∀ S, B S → #S ≤ n → #S ≤ #(S.biUnion (L c))
      let done (c : C) := {S | B S ∧ #S ≤ n + 1 ∧ #S ≤ #(S.biUnion (L c))}
      let family := {F : Set (Finset I) | ∃ c, ready c ∧ done c = F}
      have ne : family.Nonempty := by
        obtain ⟨c, hc⟩ := ih
        exact ⟨done c, c, hc, rfl⟩
      have fin : family.Finite := Set.toFinite _
      obtain ⟨F, hF⟩ := fin.exists_maximal ne
      obtain ⟨c, hc, rfl⟩ := hF.1
      refine ⟨c, hc.1, ?_⟩
      intro S hB hs
      by_contra bad
      have eq : #S = n + 1 := by
        have : ¬ #S ≤ n := fun h => bad (hc.2 S hB h)
        omega
      have minimal : ∀ T ⊂ S, #T ≤ #(T.biUnion (L c)) := by
        intro T ht
        have lt := card_lt_card ht
        exact hc.2 T (down S T hB ht.1) (by omega)
      obtain ⟨big, eq', erase⟩ := circuit_of_minimal (L c) (two c) S bad minimal
      obtain ⟨d, hd, fixed, keep⟩ := repair c hc.1 S hB big eq' minimal erase
      have rd : ready d := ⟨hd, fun T ht h => keep T ht (by omega) (hc.2 T ht h)⟩
      have sub : done c ⊆ done d := by
        rintro T ⟨ht, h, good⟩
        exact ⟨ht, h, keep T ht (by omega) good⟩
      exact bad ((hF.2 (show done d ∈ family from ⟨d, rd, rfl⟩) sub)
        (show S ∈ done d from ⟨hB, hs, fixed⟩)).2.2
  obtain ⟨c, hc, ok⟩ := upto (Fintype.card I)
  exact ⟨c, hc, fun S h => ok S h (card_le_univ S)⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_324422.main := by
  classical
  intro h₁ h₂ V _ G _ Δ reg
  let Patch (U : Finset V) := {c : (V → Fin (Δ + 2)) × (Sym2 V → Fin (Δ + 2)) //
    (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c.1 x ≠ c.1 y) ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y ≠ z →
      c.2 s(x,y) ≠ c.2 s(x,z)) ∧
    (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c.2 s(x,y) ≠ c.1 x)}
  have extend (W : Finset V) (v : V) (hv : v ∉ W) (start : Patch W) :
      Nonempty (Patch (insert v W)) := by
    let Leaf := {x : V // x ∈ W ∧ G.Adj v x}
    let L (c : Patch W) (i : Option Leaf) : Finset (Fin (Δ + 2)) := i.elim
      (univ.filter (fun a => ∀ y ∈ W, G.Adj v y → a ≠ c.val.1 y))
      (fun x => univ.filter (fun a => a ≠ c.val.1 x ∧
         ∀ y ∈ W, G.Adj x y → a ≠ c.val.2 s(x.val,y)))
    let ok (c : Patch W) (S : Finset (Option Leaf)) := #S ≤ #(S.biUnion (L c))
    have centre_mem (c : Patch W) (a : Fin (Δ + 2)) :
        a ∈ L c none ↔ ∀ y ∈ W, G.Adj v y → a ≠ c.val.1 y := by simp [L]
    have leaf_mem (c : Patch W) (x : Leaf) (a : Fin (Δ + 2)) :
        a ∈ L c (some x) ↔ a ≠ c.val.1 x ∧
          ∀ y ∈ W, G.Adj x y → a ≠ c.val.2 s(x.val,y) := by simp [L]
    have two (c : Patch W) (i : Option Leaf) : 2 ≤ #(L c i) := by
      suffices h : ∃ B : Finset (Fin (Δ + 2)), #B ≤ Δ ∧ univ \ B ⊆ L c i by
        obtain ⟨B, hB, hs⟩ := h
        have hcard := card_sdiff_add_card_inter univ B
        rw [univ_inter, card_univ, Fintype.card_fin] at hcard
        exact le_trans (by omega) (card_le_card hs)
      cases i with
      | none =>
        refine ⟨(G.neighborFinset v).image c.val.1,
          card_image_le.trans (by rw [G.card_neighborFinset_eq_degree, reg v]), ?_⟩
        intro a ha
        apply (centre_mem c _).mpr
        intro y _ hy hay
        exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨y, (G.mem_neighborFinset v y).mpr hy, hay.symm⟩)
      | some x =>
        let N := (G.neighborFinset x.val).erase v
        let used := N.image (fun y => c.val.2 s(x.val,y))
        have hvx := (G.mem_neighborFinset x.val v).mpr x.property.2.symm
        have hN : #N + 1 = Δ := by
          unfold N
          rw [card_erase_add_one hvx, G.card_neighborFinset_eq_degree, reg x.val]
        refine ⟨insert (c.val.1 x) used, (card_insert_le _ _).trans
          ((Nat.add_le_add_right (show #used ≤ #N from card_image_le) 1).trans hN.le), ?_⟩
        intro a ha
        have hn := (mem_sdiff.mp ha).2
        refine (leaf_mem c x _).mpr ⟨fun e => hn (mem_insert.mpr (.inl e)), ?_⟩
        intro y hy hxy he
        apply hn
        exact mem_insert.mpr (.inr (mem_image.mpr ⟨y, mem_erase.mpr
          ⟨fun e => hv (e ▸ hy), (G.mem_neighborFinset x.val y).mpr hxy⟩, he.symm⟩))

    have edges : ∃ c : Patch W, ∀ S, none ∉ S → ok c S := by
      obtain ⟨c, _, hc⟩ := clear (fun _ => True) (fun S => none ∉ S)
        (fun _ _ hs hts h => hs (hts h)) L two ⟨start, trivial⟩ (by
          intro c _ S hS big eq small erase
          obtain ⟨d, hd⟩ := h₁ V G Δ reg W v hv c S hS big eq small erase
          exact ⟨d, trivial, hd⟩)
      exact ⟨c, hc⟩
    obtain ⟨c, _, hc⟩ := clear (fun c => ∀ S, none ∉ S → ok c S) (fun _ => True)
      (fun _ _ _ _ => trivial) L two edges (by
        intro c good S _ big eq small erase
        have hS : none ∈ S := by
          by_contra h
          have enough := good S h
          unfold ok at enough
          omega
        obtain ⟨d, hd, fixed, keep⟩ := h₂ V G Δ reg W v hv c S good hS big eq small erase
        exact ⟨d, hd, fixed, fun T _ => keep T⟩)
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L c)).mp
      (fun S => hc S trivial)
    let p (x : V) := if x = v then f none else c.val.1 x
    let q (x : V) := if h : x ∈ W ∧ G.Adj v x then f (some ⟨x,h⟩) else f none
    let g : Sym2 V → Fin (Δ + 2) := Sym2.lift
      ⟨fun x y => if x = v then q y else if y = v then q x else c.val.2 s(x,y), by
        intro x y
        by_cases hx : x = v
        · subst x
          by_cases hy : y = v <;> simp [hy]
        · by_cases hy : y = v
          · simp [hx, hy]
          · simp only [if_neg hx, if_neg hy, Sym2.eq_swap (a := x) (b := y)]⟩
    have atv (y : V) : g s(v,y) = q y := by
      change (if v = v then q y else _) = q y
      rw [if_pos rfl]
    have old (x : V) (hx : x ∈ W) : x ≠ v := fun e => hv (e ▸ hx)
    have both (x y : V) (hx : x ∈ W) (hy : y ∈ W) : g s(x,y) = c.val.2 s(x,y) := by
      change (if x = v then q y else if y = v then q x else _) = _
      rw [if_neg (old x hx), if_neg (old y hy)]
    have eq (x : V) (hx : x ∈ W) (h : G.Adj v x) :
        q x = f (some ⟨x, hx, h⟩) := dif_pos ⟨hx,h⟩
    have free (x : V) (hx : x ∈ W) (h : G.Adj v x) :
        q x ≠ c.val.1 x ∧ ∀ y ∈ W, G.Adj x y → q x ≠ c.val.2 s(x,y) := by
      rw [eq x hx h]
      exact (leaf_mem c ⟨x,hx,h⟩ _).mp (hf _)
    have centre := (centre_mem c _).mp (hf none)
    refine ⟨⟨(p, g), ?_, ?_, ?_⟩⟩
    · intro x hx y hy h
      change p x ≠ p y
      rcases mem_insert.mp hx with hxv | hxW
      · subst x
        have hy' := (mem_insert.mp hy).resolve_left h.ne.symm
        simpa [p, old _ hy'] using centre y hy' h
      rcases mem_insert.mp hy with hyv | hyW
      · subst y
        simpa [p, old _ hxW] using (centre x hxW h.symm).symm
      simpa [p, old _ hxW, old _ hyW] using c.property.1 _ hxW _ hyW h
    · intro x hx y hy z hz hxy hxz ne
      change g s(x,y) ≠ g s(x,z)
      rcases mem_insert.mp hx with hxv | hxW
      · subst x
        have hy' := (mem_insert.mp hy).resolve_left hxy.ne.symm
        have hz' := (mem_insert.mp hz).resolve_left hxz.ne.symm
        rw [atv, atv, eq y hy' hxy, eq z hz' hxz]
        intro e
        exact ne (congrArg Subtype.val (Option.some.inj (inj e)))
      rcases mem_insert.mp hy with hyv | hyW
      · subst y
        have hz' := (mem_insert.mp hz).resolve_left ne.symm
        rw [Sym2.eq_swap (a := x) (b := v), atv, both _ _ hxW hz']
        exact (free x hxW hxy.symm).2 z hz' hxz
      rcases mem_insert.mp hz with hzv | hzW
      · subst z
        rw [Sym2.eq_swap (a := x) (b := v), atv, both _ _ hxW hyW]
        exact ((free x hxW hxz.symm).2 y hyW hxy).symm
      rw [both _ _ hxW hyW, both _ _ hxW hzW]
      exact c.property.2.1 _ hxW _ hyW _ hzW hxy hxz ne
    · intro x hx y hy h
      change g s(x,y) ≠ p x
      rcases mem_insert.mp hx with hxv | hxW
      · subst x
        have hy' := (mem_insert.mp hy).resolve_left h.ne.symm
        rw [atv, eq y hy' h]
        simp only [p, if_pos rfl]
        intro e
        cases inj e
      rcases mem_insert.mp hy with hyv | hyW
      · subst y
        rw [Sym2.eq_swap (a := x) (b := v), atv]
        simpa [p, old _ hxW] using (free x hxW h.symm).1
      rw [both _ _ hxW hyW]
      simpa [p, old _ hxW] using c.property.2.2 _ hxW _ hyW h

  have all (W : Finset V) : Nonempty (Patch W) := by
    induction W using Finset.induction_on with
    | empty =>
      exact ⟨⟨(fun _ => 0, fun _ => 0), by simp, by simp, by simp⟩⟩
    | @insert v W hv ih =>
      exact extend W v hv ih.some
  obtain ⟨c⟩ := all univ
  refine ⟨⟨c.val.1, c.val.2, fun x y h => c.property.1 _ (mem_univ x) _ (mem_univ y) h, ?_, ?_⟩⟩
  · rintro e f he hf hne ⟨x, hx, hx'⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx'
    exact c.property.2.1 _ (mem_univ x) _ (mem_univ y) _ (mem_univ z)
      (G.mem_edgeSet.mp he) (G.mem_edgeSet.mp hf) (fun eq => hne (eq ▸ rfl))
  · intro e he x hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact c.property.2.2 _ (mem_univ x) _ (mem_univ y) (G.mem_edgeSet.mp he)

end OMA.R_mo_324422_R3
