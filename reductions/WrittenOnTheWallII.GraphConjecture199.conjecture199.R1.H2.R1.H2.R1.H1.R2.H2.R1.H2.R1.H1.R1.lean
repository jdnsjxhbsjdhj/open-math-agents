import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Splitting connectivity seven in the non-pentagon-colorable triangle-free step of
Written on the Wall II, Conjecture 199 (unrestricted graph order).

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
Proves the weighted induced-path double count at k = 7 (10 * 9 - 6 * |I ∩ C| <= 85,
ruling out |I ∩ C| = 0) and dihedral reflection symmetry between the two extremal
dominating seeds [2,2,8,8,10,10,10] and [2,2,16,16,18,18,18], reducing k = 7 to
four self-contained subproblems:
  H1: Every induced pentagon dominates G.
  H2: Dominating-pentagon case with |I ∩ C| = 1.
  H3: Dominating-pentagon case with |I ∩ C| = 2 excluding the extremal pair.
  H4: Dominating-pentagon case for the single extremal seed [2,2,8,8,10,10,10].
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  have hmem : ∀ x : ↥(↑({v} : Finset V) : Set V), x.val = v :=
    fun x => Finset.mem_singleton.mp x.property
  let _ : Nonempty ↥(↑({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  let _ : Subsingleton ↥(↑({v} : Finset V) : Set V) :=
    ⟨fun x y => Subtype.ext ((hmem x).trans (hmem y).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

omit [Fintype V] in
private lemma no_triangle (htf : G.CliqueFree 3) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply htf {x, y, z}
  constructor
  · intro a ha b hb hn
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | exact xy | exact xy.symm | exact xz | exact xz.symm |
        exact yz | exact yz.symm
  · simp [xy.ne, xz.ne, yz.ne]

omit [Fintype V] in
private theorem exists_induced_c5 (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨a, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ e _ hde p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ f _ hef p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [b, c, d, e, a].Nodup := by
                simpa using hp.support_nodup
              let v : Fin 5 → V := ![a, b, c, d, e]
              have hinj : Function.Injective v := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
                  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd; tauto)
              have hadj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
                intro i
                fin_cases i
                · exact hab
                · exact hbc
                · exact hcd
                · exact hde
                · exact hef
              have hno_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
                intro i hadj
                have h1 := hadj_succ i
                have h2 : G.Adj (v (i + 1)) (v (i + 2)) :=
                  (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hadj_succ (i + 1)
                exact no_triangle htf h1 hadj h2
              refine ⟨v, hinj, fun i j => ?_⟩
              constructor
              · intro h
                by_contra hnot
                fin_cases i <;> fin_cases j <;> simp at hnot <;>
                  first
                  | exact h.ne rfl
                  | exact hno_two 0 h
                  | exact hno_two 1 h
                  | exact hno_two 2 h
                  | exact hno_two 3 h
                  | exact hno_two 4 h
                  | exact hno_two 0 h.symm
                  | exact hno_two 1 h.symm
                  | exact hno_two 2 h.symm
                  | exact hno_two 3 h.symm
                  | exact hno_two 4 h.symm
              · rintro (rfl | rfl)
                · exact hadj_succ i
                · exact (hadj_succ j).symm

private def path (k : Bool) (i : Fin 5) : Finset (Fin 5) :=
  if k then {i, i + 1, i + 2, i + 3} else {i, i + 1, i + 2}

private def cost (s e : Finset (Fin 5)) (k : Bool) (i : Fin 5) : ℕ :=
  if Disjoint e (path k i) ∧ (path k i ∩ s).card = 1 then 1 else 0

private def weight (s e : Finset (Fin 5)) : ℕ :=
  ∑ i : Fin 5, (2 * cost s e false i + cost s e true i)

private theorem cost_external : ∀ s : Finset (Fin 5),
    s.Nonempty → (∀ i ∈ s, i + 1 ∉ s) → weight s ∅ = 10 := by
  decide +kernel

private theorem cost_internal : ∀ j : Fin 5,
    weight (univ.filter fun i => i = j + 1 ∨ j = i + 1) {j} + 6 = 10 := by
  decide +kernel

private theorem cycle_alpha : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, i + 1 ∉ s) → s.card ≤ 2 := by
  decide +kernel

omit [Fintype V] in
private lemma path_tree (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (k : Bool) (i : Fin 5) :
    (G.induce (↑((path k i).image v) : Set V)).IsTree := by
  have h1 : G.Adj (v i) (v (i + 1)) := (ha _ _).mpr (Or.inl rfl)
  have h2 : G.Adj (v (i + 1)) (v (i + 2)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have h3 : G.Adj (v (i + 2)) (v (i + 3)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have n2 : ¬ G.Adj (v i) (v (i + 2)) := by rw [ha]; fin_cases i <;> decide
  have ne : v i ≠ v (i + 2) := fun h => absurd (hv h) (by fin_cases i <;> decide)
  cases k
  · rw [show path false i = {i, i + 1, i + 2} from rfl, image_insert, image_insert, image_singleton]
    apply (induced_p2_isTree h2).induce_insert_of_unique_adj
      (show v i ∉ ({v (i + 1), v (i + 2)} : Finset V) by simp [h1.ne, ne]) (mem_insert_self _ _) h1
    intro y hy hiy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact (n2 hiy).elim
  · rw [show path true i = {i, i + 1, i + 2, i + 3} from rfl,
      image_insert, image_insert, image_insert, image_singleton]
    exact induced_p4_isTree h1 h2 h3 n2
      (by rw [ha]; fin_cases i <;> decide) (by rw [ha]; fin_cases i <;> decide)
      ne (fun h => absurd (hv h) (by fin_cases i <;> decide))
      (fun h => absurd (hv h) (by fin_cases i <;> decide))

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 5 → V) (x : V) :=
  univ.filter fun i => G.Adj x (v i)

private def place (v : Fin 5 → V) (x : V) := univ.filter fun i => v i = x

private lemma cost_path_le_nine [DecidableRel G.Adj] (ht : largestInducedTreeSize G ≤ 9)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) (k : Bool) (i : Fin 5) :
    (∑ x ∈ I, cost (contacts G v x) (place v x) k i) + (path k i).card ≤ 9 := by
  let T := (path k i).image v
  let S := I.filter fun x =>
    Disjoint (place v x) (path k i) ∧ (path k i ∩ contacts G v x).card = 1
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨j, hj, hjx⟩ := mem_image.mp h
    exact Finset.disjoint_left.mp (mem_filter.mp hx).2.1
      (mem_filter.mpr ⟨mem_univ _, hjx⟩) hj
  have hsi : G.IsIndepSet (S : Set V) := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' := tree_add_unique_leaves T S (path_tree v hv ha k i) hd hsi (by
    intro x hx
    obtain ⟨j, hj⟩ := card_eq_one.mp (mem_filter.mp hx).2.2
    have hj' := mem_inter.mp (hj.symm ▸ mem_singleton_self j :
      j ∈ path k i ∩ contacts G v x)
    refine ⟨v j, mem_image_of_mem _ hj'.1, (mem_filter.mp hj'.2).2, ?_⟩
    intro y hy hxy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    have hm : l ∈ path k i ∩ contacts G v x :=
      mem_inter.mpr ⟨hl, mem_filter.mpr ⟨mem_univ l, hxy⟩⟩
    rw [hj, mem_singleton] at hm
    rw [hm])
  have he := (card_le_largestInducedTreeSize ht').trans ht
  rw [card_union_of_disjoint hd.symm, show T.card = (path k i).card from
    card_image_of_injective _ hv, Nat.add_comm, show S.card = _ from card_filter _ _] at he
  exact he

private lemma dom_inter_one_or_two [DecidableRel G.Adj] (ht : largestInducedTreeSize G ≤ 9)
    (htf : G.CliqueFree 3) (hα : 9 ≤ G.indepNum)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hdom : ∀ x : V, ∃ i, G.Adj x (v i)) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ 9 ≤ I.card ∧
      ((I ∩ univ.image v).card = 1 ∨ (I ∩ univ.image v).card = 2) := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hi := hI.isIndepSet
  have hc := G.maximumIndepSet_card_eq_indepNum I hI
  let C := univ.image v
  let J := univ.filter fun i => v i ∈ I
  have hj : J.card ≤ 2 := by
    apply cycle_alpha
    intro i hu hw
    have he := (ha i (i + 1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hu).2 (mem_filter.mp hw).2 he.ne he
  have hic : (I ∩ C).card ≤ 2 := by
    have hsub : I ∩ C ⊆ J.image v := by
      intro x hx
      obtain ⟨hi', hm⟩ := mem_inter.mp hx
      obtain ⟨i, hu, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, hi'⟩)
    exact (card_le_card hsub).trans (card_image_le.trans hj)
  have hw (x : V) : weight (contacts G v x) (place v x) + (if x ∈ C then 6 else 0) = 10 := by
    by_cases hx : x ∈ C
    · rw [if_pos hx]
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hp : place v (v j) = {j} := by ext; simp [place, hv.eq_iff]
      have hm : contacts G v (v j) = univ.filter fun i => i = j + 1 ∨ j = i + 1 := by
        ext; simp [contacts, ha]
      rw [hp, hm, cost_internal]
    · have hp : place v x = ∅ := by
        ext i
        have hn : v i ≠ x := fun he => hx (mem_image.mpr ⟨i, mem_univ _, he⟩)
        simp [place, hn]
      rw [hp, if_neg hx, Nat.add_zero]
      apply cost_external
      · obtain ⟨j, hj'⟩ := hdom x
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj'⟩⟩
      · intro i hi' hj'
        exact no_triangle htf (mem_filter.mp hi').2 (mem_filter.mp hj').2
          ((ha i (i + 1)).mpr (Or.inl rfl))
  have hup : (∑ x ∈ I, weight (contacts G v x) (place v x)) ≤ 85 := by
    unfold weight
    rw [sum_comm]
    have hb : ∀ k i, (path k i).card = if k then 4 else 3 := by decide +kernel
    have h85 : 85 = ∑ _i : Fin 5, (17 : ℕ) := by simp
    rw [h85]
    refine sum_le_sum fun i _ => ?_
    rw [sum_add_distrib, ← mul_sum]
    have h3 := cost_path_le_nine ht v hv ha I hi false i
    have h4 := cost_path_le_nine ht v hv ha I hi true i
    rw [hb] at h3 h4
    simp only [Bool.false_eq_true, ↓reduceIte] at h3 h4
    omega
  have hsum := sum_congr (s₁ := I) rfl (fun x _ => hw x)
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, sum_const, smul_eq_mul] at hsum
  have hge1 : 1 ≤ (I ∩ C).card := by omega
  exact ⟨I, hi, by omega, by change (I ∩ C).card = 1 ∨ (I ∩ C).card = 2; omega⟩

private def dih (a : Fin 5) (flip : Bool) (i : Fin 5) : Fin 5 :=
  if flip then a - i else a + i

private theorem dih_inj : ∀ a : Fin 5, ∀ flip : Bool, Function.Injective (dih a flip) := by
  intro a flip i j h
  fin_cases a <;> cases flip <;> fin_cases i <;> fin_cases j <;> simp [dih] at h ⊢

private theorem dih_adj : ∀ a : Fin 5, ∀ flip : Bool, ∀ i j : Fin 5,
    (dih a flip j = dih a flip i + 1 ∨ dih a flip i = dih a flip j + 1) ↔
      (j = i + 1 ∨ i = j + 1) := by
  decide +kernel

omit [Fintype V] in
private lemma rotate_inter_zero_two (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I : Finset V} (hi : G.IsIndepSet (I : Set V))
    (hic : (I ∩ univ.image v).card = 2) :
    ∃ a : Fin 5, v a ∈ I ∧ v (a + 2) ∈ I := by
  let J := univ.filter fun i : Fin 5 => v i ∈ I
  have hJ_card : J.card = 2 := by
    have heq : I ∩ univ.image v = J.image v := by
      ext x
      simp only [mem_inter, mem_image, mem_univ, true_and, J, mem_filter]
      constructor
      · rintro ⟨hxI, i, rfl⟩; exact ⟨i, hxI, rfl⟩
      · rintro ⟨i, hiI, rfl⟩; exact ⟨hiI, i, rfl⟩
    rw [heq, card_image_of_injective _ hv] at hic
    exact hic
  have hJ_ind : ∀ i ∈ J, i + 1 ∉ J := by
    intro i hiJ hi1J
    have he := (ha i (i + 1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hiJ).2 (mem_filter.mp hi1J).2 he.ne he
  have hfin : ∀ S : Finset (Fin 5), S.card = 2 → (∀ i ∈ S, i + 1 ∉ S) →
      ∃ a : Fin 5, a ∈ S ∧ a + 2 ∈ S := by decide +kernel
  obtain ⟨a, ha1, ha2⟩ := hfin J hJ_card hJ_ind
  exact ⟨a, (mem_filter.mp ha1).2, (mem_filter.mp ha2).2⟩

omit [Fintype V] [DecidableEq V] in
private lemma fin_enum_of_card_ge {E : Finset V} {k : ℕ} (hk : k ≤ E.card) :
    ∃ w : Fin k → V, Function.Injective w ∧ ∀ a : Fin k, w a ∈ E := by
  obtain ⟨S, hSE, hSc⟩ := exists_subset_card_eq hk
  let L := S.toList
  have hL_len : L.length = k := by simp [L, hSc]
  have hL_nd : L.Nodup := S.nodup_toList
  refine ⟨fun a => L[a.val]'(by omega), ?_, ?_⟩
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hab)
  · intro a
    exact hSE (Finset.mem_toList.mp (List.getElem_mem _))

end

/-- Every induced pentagon dominates G at minimum degree 7 and largest induced tree at most 9. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    ∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i)

/-- Dominating-pentagon impossibility with intersection size 1 (v 0 in I, 8 independent vertices outside C). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i)) →
    ∀ (v : Fin 5 → V) (w : Fin 8 → V),
      Function.Injective v → Function.Injective w →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ a b : Fin 8, ¬ G.Adj (w a) (w b)) →
      (∀ a : Fin 8, ∀ i : Fin 5, w a ≠ v i) →
      (∀ a : Fin 8, ¬ G.Adj (w a) (v 0)) →
      False

/-- Dominating-pentagon impossibility with intersection size 2 outside the single extremal orbit [2,2,8,8,10,10,10]. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i)) →
    ∀ (v : Fin 5 → V) (w : Fin 7 → V),
      Function.Injective v → Function.Injective w →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ a b : Fin 7, ¬ G.Adj (w a) (w b)) →
      (∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i) →
      (∀ a : Fin 7, ¬ G.Adj (w a) (v 0) ∧ ¬ G.Adj (w a) (v 2)) →
      (¬ ∃ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w (σ a)) (v i) ↔
        if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) →
      (¬ ∃ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w (σ a)) (v i) ↔
        if a.val < 2 then i = 1 else if a.val < 4 then i = 4 else (i = 1 ∨ i = 4)) →
      False

/-- Dominating-pentagon impossibility for the single extremal seed [2,2,8,8,10,10,10]. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i)) →
    ∀ (v : Fin 5 → V) (w : Fin 7 → V),
      Function.Injective v → Function.Injective w →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ a b : Fin 7, ¬ G.Adj (w a) (w b)) →
      (∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i) →
      (∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w a) (v i) ↔
        if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 V _ _ G hg _ hk hα ht _ _ htri _ h5 _
  have hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card := fun x =>
    hk ▸ connectivity_le_neighbor_card (G := G) x
  have hα9 : 9 ≤ G.indepNum := by omega
  have ht9 : largestInducedTreeSize G ≤ 9 := by omega
  have hdom : ∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i) :=
    h1 G hg hdeg ht9 htri
  obtain ⟨v0, hv0, ha0⟩ := exists_induced_c5 htri h5
  obtain ⟨I, hI_ind, hI_card, hIC⟩ := dom_inter_one_or_two ht9 htri hα9 v0 hv0 ha0 (hdom v0 hv0 ha0)
  exfalso
  rcases hIC with hIC1 | hIC2
  · have hne : (I ∩ univ.image v0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨hx0I, hx0C⟩ := mem_inter.mp hx0
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx0C
    let v : Fin 5 → V := fun i => v0 (dih a false i)
    have hv : Function.Injective v := hv0.comp (dih_inj a false)
    have ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha0 _ _).trans (dih_adj a false i j)
    have h0I : v 0 ∈ I := by simpa [v, dih] using hx0I
    have hC_eq : univ.image v = univ.image v0 := by
      ext x; simp only [mem_image, mem_univ, true_and, v]
      exact ⟨fun ⟨i, hi⟩ => ⟨dih a false i, hi⟩, fun ⟨j, hj⟩ => ⟨j - a, by simpa [dih] using hj⟩⟩
    have hdiff : 8 ≤ (I \ univ.image v).card := by
      rw [card_sdiff, inter_comm, hC_eq, hIC1]; omega
    obtain ⟨w, hw_inj, hw_mem⟩ := fin_enum_of_card_ge hdiff
    refine h2 G hdeg ht9 htri hdom v w hv hw_inj ha ?_ ?_ ?_
    · intro p q hpq
      exact hI_ind (mem_sdiff.mp (hw_mem p)).1 (mem_sdiff.mp (hw_mem q)).1 hpq.ne hpq
    · intro p i hpi
      exact (mem_sdiff.mp (hw_mem p)).2 (hpi ▸ mem_image_of_mem v (mem_univ i))
    · intro p hp0
      exact hI_ind (mem_sdiff.mp (hw_mem p)).1 h0I hp0.ne hp0
  · obtain ⟨a, ha1, ha2⟩ := rotate_inter_zero_two v0 hv0 ha0 hI_ind hIC2
    let v : Fin 5 → V := fun i => v0 (dih a false i)
    have hv : Function.Injective v := hv0.comp (dih_inj a false)
    have ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha0 _ _).trans (dih_adj a false i j)
    have h0I : v 0 ∈ I := by simpa [v, dih] using ha1
    have h2I : v 2 ∈ I := by simpa [v, dih] using ha2
    have hC_eq : univ.image v = univ.image v0 := by
      ext x; simp only [mem_image, mem_univ, true_and, v]
      exact ⟨fun ⟨i, hi⟩ => ⟨dih a false i, hi⟩, fun ⟨j, hj⟩ => ⟨j - a, by simpa [dih] using hj⟩⟩
    have hdiff : 7 ≤ (I \ univ.image v).card := by
      rw [card_sdiff, inter_comm, hC_eq, hIC2]; omega
    obtain ⟨w, hw_inj, hw_mem⟩ := fin_enum_of_card_ge hdiff
    have hw_ind : ∀ p q : Fin 7, ¬ G.Adj (w p) (w q) := fun p q hpq =>
      hI_ind (mem_sdiff.mp (hw_mem p)).1 (mem_sdiff.mp (hw_mem q)).1 hpq.ne hpq
    have hw_out : ∀ p : Fin 7, ∀ i : Fin 5, w p ≠ v i := fun p i hpi =>
      (mem_sdiff.mp (hw_mem p)).2 (hpi ▸ mem_image_of_mem v (mem_univ i))
    have hw_n02 : ∀ p : Fin 7, ¬ G.Adj (w p) (v 0) ∧ ¬ G.Adj (w p) (v 2) := fun p =>
      ⟨fun h => hI_ind (mem_sdiff.mp (hw_mem p)).1 h0I h.ne h,
       fun h => hI_ind (mem_sdiff.mp (hw_mem p)).1 h2I h.ne h⟩
    by_cases he1 : ∃ σ : Equiv.Perm (Fin 7), ∀ p : Fin 7, ∀ i : Fin 5, G.Adj (w (σ p)) (v i) ↔
        if p.val < 2 then i = 1 else if p.val < 4 then i = 3 else (i = 1 ∨ i = 3)
    · obtain ⟨σ, hσ⟩ := he1
      exact h4 G hdeg ht9 htri hdom v (w ∘ σ) hv (hw_inj.comp σ.injective) ha
        (fun p q => hw_ind (σ p) (σ q)) (fun p i => hw_out (σ p) i) hσ
    · by_cases he2 : ∃ σ : Equiv.Perm (Fin 7), ∀ p : Fin 7, ∀ i : Fin 5, G.Adj (w (σ p)) (v i) ↔
          if p.val < 2 then i = 1 else if p.val < 4 then i = 4 else (i = 1 ∨ i = 4)
      · obtain ⟨σ, hσ⟩ := he2
        let v' : Fin 5 → V := fun i => v (dih 2 true i)
        have hv' : Function.Injective v' := hv.comp (dih_inj 2 true)
        have ha' : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
          (ha _ _).trans (dih_adj 2 true i j)
        refine h4 G hdeg ht9 htri hdom v' (w ∘ σ) hv' (hw_inj.comp σ.injective) ha'
          (fun p q => hw_ind (σ p) (σ q)) (fun p i => hw_out (σ p) (dih 2 true i)) ?_
        intro p i
        rw [show (w ∘ σ) p = w (σ p) from rfl, hσ p (dih 2 true i)]
        have hd1 : ∀ i : Fin 5, dih 2 true i = 1 ↔ i = 1 := by decide +kernel
        have hd4 : ∀ i : Fin 5, dih 2 true i = 4 ↔ i = 3 := by decide +kernel
        split_ifs <;> simp [hd1, hd4]
      · exact h3 G hdeg ht9 htri hdom v w hv hw_inj ha hw_ind hw_out hw_n02 he1 he2

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
