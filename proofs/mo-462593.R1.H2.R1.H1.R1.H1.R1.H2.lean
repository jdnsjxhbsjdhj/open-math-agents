import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `mo-462593.R1.H2.R1.H1.R1.H1.R1.H2` (Tits 1970 structural theorem for the
color-preserving automorphism group `A = Aut^+(T_k)` of a `k`-regular 2-colored tree, `k ≥ 6`):

1. `A` has no proper finite-index subgroups (via an Eilenberg/Tits swindle on a bi-infinite
   geodesic `ℓ : ℤ → U`: for any finite quotient `q : A →* Q` of order `m`, shifting a
   half-tree `H(v, w)` by `s = t^m ∈ ker q` yields pairwise disjoint copies `C_j = s^j(H(v, w))`,
   so every automorphism `h` supported on `H(v, w)` satisfies `h = x * s * x⁻¹ * s⁻¹ ∈ ker q`;
   transpositions of neighbors lie in a half-tree, so every vertex stabilizer lies in `ker q`,
   and vertex stabilizers generate `A`).
2. `A` is locally 2-transitive (generated on neighbors by half-tree swaps).
3. Every vertex stabilizer in `A` is infinite (half-tree swaps along a non-backtracking ray).
-/

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H2

open Function Equiv Subgroup

section TreeAut

variable {U : Type} {L : SimpleGraph U} {d : U → Bool} {k : ℕ}

private noncomputable def tpath (hTree : L.IsTree) (u v : U) : L.Walk u v :=
  (hTree.existsUnique_path u v).choose

private lemma tpath_isPath (hTree : L.IsTree) (u v : U) : (tpath hTree u v).IsPath :=
  (hTree.existsUnique_path u v).choose_spec.1

private lemma tpath_unique (hTree : L.IsTree) {u v : U} (p : L.Walk u v) (hp : p.IsPath) :
    p = tpath hTree u v :=
  (hTree.existsUnique_path u v).choose_spec.2 p hp

private noncomputable def tdist (hTree : L.IsTree) (u v : U) : ℕ :=
  (tpath hTree u v).length

private lemma tpath_self (hTree : L.IsTree) (u : U) : tpath hTree u u = SimpleGraph.Walk.nil :=
  (tpath_unique hTree SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

private lemma tdist_self (hTree : L.IsTree) (u : U) : tdist hTree u u = 0 := by
  simp [tdist, tpath_self]

private lemma tdist_eq_zero (hTree : L.IsTree) {u v : U} : tdist hTree u v = 0 ↔ u = v := by
  constructor
  · intro h
    exact SimpleGraph.Walk.eq_of_length_eq_zero h
  · rintro rfl
    exact tdist_self hTree u

private lemma tpath_reverse (hTree : L.IsTree) (u v : U) :
    (tpath hTree u v).reverse = tpath hTree v u :=
  tpath_unique hTree (tpath hTree u v).reverse (tpath_isPath hTree u v).reverse

private lemma tdist_symm (hTree : L.IsTree) (u v : U) : tdist hTree u v = tdist hTree v u := by
  unfold tdist
  rw [← tpath_reverse hTree u v, SimpleGraph.Walk.length_reverse]

private lemma tpath_adj (hTree : L.IsTree) {u v : U} (huv : L.Adj u v) :
    tpath hTree u v = SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil :=
  (tpath_unique hTree (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
    (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne]))).symm

private lemma tdist_adj (hTree : L.IsTree) {u v : U} (huv : L.Adj u v) : tdist hTree u v = 1 := by
  simp [tdist, tpath_adj hTree huv]

private lemma walk_color_parity (hd : ∀ u v, L.Adj u v → d u ≠ d v)
    {u v : U} (p : L.Walk u v) : d u = d v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p' ih =>
    have hne : d a ≠ d b := hd a b hab
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    cases hda : d a <;> cases hdb : d b <;> cases hdc : d c <;> simp_all

private lemma color_preserve_of_adj_and_one (hTree : L.IsTree)
    (hd : ∀ u v, L.Adj u v → d u ≠ d v) {f : Perm U}
    (hf : ∀ u v, L.Adj u v ↔ L.Adj (f u) (f v)) {v0 : U} (hv0 : d (f v0) = d v0) :
    ∀ u, d (f u) = d u := by
  have hwalk : ∀ {a b : U}, L.Walk a b → d (f a) = d a → d (f b) = d b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hfx
      apply ih
      have h1 : d x ≠ d y := hd x y hxy
      have h2 : d (f x) ≠ d (f y) := hd (f x) (f y) ((hf x y).mp hxy)
      revert hfx h1 h2
      cases d x <;> cases d y <;> cases d (f x) <;> cases d (f y) <;> decide
  intro u
  exact hwalk (tpath hTree v0 u) hv0

/-- Half-tree `inHalf hTree v w u`: `u` lies on the `w`-side of the edge `(v, w)`. -/
private def inHalf (hTree : L.IsTree) (v w u : U) : Prop :=
  v ∉ (tpath hTree w u).support

private lemma inHalf_self (hTree : L.IsTree) {v w : U} (hvw : L.Adj v w) :
    inHalf hTree v w w := by
  unfold inHalf
  rw [tpath_self, SimpleGraph.Walk.support_nil, List.mem_singleton]
  exact hvw.ne

private lemma not_inHalf_base (hTree : L.IsTree) {v w : U} :
    ¬ inHalf hTree v w v := by
  intro h
  exact h (SimpleGraph.Walk.end_mem_support _)

private lemma tpath_of_inHalf (hTree : L.IsTree) {v w u : U} (hvw : L.Adj v w)
    (hu : inHalf hTree v w u) :
    tpath hTree v u = SimpleGraph.Walk.cons hvw (tpath hTree w u) := by
  symm
  exact tpath_unique hTree _ (SimpleGraph.Walk.IsPath.cons (tpath_isPath hTree w u) hu)

private lemma tdist_of_inHalf (hTree : L.IsTree) {v w u : U} (hvw : L.Adj v w)
    (hu : inHalf hTree v w u) :
    tdist hTree v u = tdist hTree w u + 1 := by
  unfold tdist
  rw [tpath_of_inHalf hTree hvw hu, SimpleGraph.Walk.length_cons]

private lemma tpath_of_not_inHalf (hTree : L.IsTree) {v w u : U} (hvw : L.Adj v w)
    (hu : ¬ inHalf hTree v w u) :
    tpath hTree w u = SimpleGraph.Walk.cons hvw.symm (tpath hTree v u) := by
  classical
  have hv_mem : v ∈ (tpath hTree w u).support := not_not.mp hu
  set p := tpath hTree w u with hp_def
  have hp : p.IsPath := tpath_isPath hTree w u
  cases hp_eq : p with
  | nil =>
    rw [hp_eq, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv_mem
    exact False.elim (hvw.ne hv_mem)
  | @cons _ b _ hwb q =>
    rw [hp_eq] at hp hv_mem
    have hv_q : v ∈ q.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv_mem
      exact hv_mem.resolve_left hvw.ne
    have htu : (SimpleGraph.Walk.cons hwb q).takeUntil v hv_mem = hvw.symm.toWalk := by
      have h1 : ((SimpleGraph.Walk.cons hwb q).takeUntil v hv_mem).IsPath := hp.takeUntil hv_mem
      have h2 : hvw.symm.toWalk.IsPath := hvw.symm.isPath_toWalk
      exact (tpath_unique hTree _ h1).trans (tpath_unique hTree _ h2).symm
    rw [SimpleGraph.Walk.takeUntil_cons hv_q hvw.ne.symm] at htu
    have hb : b = v := by
      have hsup := congrArg SimpleGraph.Walk.support htu
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
        SimpleGraph.Walk.support_nil, List.cons.injEq] at hsup
      have hsup2 : b :: (q.takeUntil v hv_q).support.tail = [v] := by
        rw [SimpleGraph.Walk.cons_tail_support]
        exact hsup.2
      exact (List.cons.inj hsup2).1
    subst b
    have hq_eq : q = tpath hTree v u := tpath_unique hTree q hp.of_cons
    rw [hq_eq]

private lemma inHalf_iff_not_inHalf_symm (hTree : L.IsTree) {v w u : U} (hvw : L.Adj v w) :
    inHalf hTree v w u ↔ ¬ inHalf hTree w v u := by
  constructor
  · intro hu hwv
    have h1 := tpath_of_inHalf hTree hvw hu
    have hmem : w ∈ (tpath hTree v u).support := by
      rw [h1, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    exact hwv hmem
  · intro hnot
    have h1 := tpath_of_not_inHalf hTree hvw.symm hnot
    have hp := tpath_isPath hTree v u
    rw [h1] at hp
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

private lemma inHalf_boundary (hTree : L.IsTree) {v w x y : U} (hvw : L.Adj v w)
    (hxy : L.Adj x y) (hx : inHalf hTree v w x) (hy : ¬ inHalf hTree v w y) :
    x = w ∧ y = v := by
  classical
  have hy_eq : y = v := by
    by_contra hyv
    set p := tpath hTree w x
    have hp : p.IsPath := tpath_isPath hTree w x
    by_cases hym : y ∈ p.support
    · have htu_eq : p.takeUntil y hym = tpath hTree w y :=
        tpath_unique hTree _ (hp.takeUntil hym)
      apply hy
      intro hv_in
      rw [← htu_eq] at hv_in
      exact hx (SimpleGraph.Walk.support_takeUntil_subset_support p hym hv_in)
    · have hrev_not : y ∉ p.reverse.support := by
        simpa [SimpleGraph.Walk.support_reverse] using hym
      have hcons : (SimpleGraph.Walk.cons hxy.symm p.reverse).IsPath :=
        SimpleGraph.Walk.IsPath.cons hp.reverse hrev_not
      have hwy : (SimpleGraph.Walk.cons hxy.symm p.reverse).reverse = tpath hTree w y :=
        tpath_unique hTree _ hcons.reverse
      apply hy
      intro hv_in
      rw [← hwy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hv_in
      rcases hv_in with rfl | hvp
      · exact hyv rfl
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hvp
        exact hx hvp
  subst hy_eq
  refine ⟨?_, rfl⟩
  have h1 := tdist_of_inHalf hTree hvw hx
  have h2 := tdist_adj hTree hxy.symm
  have h0 : tdist hTree w x = 0 := by omega
  exact ((tdist_eq_zero hTree).mp h0).symm

private lemma inHalf_disjoint_branches (hTree : L.IsTree) {v w1 w2 u : U}
    (h1 : L.Adj v w1) (h2 : L.Adj v w2) (hne : w1 ≠ w2)
    (hu1 : inHalf hTree v w1 u) : ¬ inHalf hTree v w2 u := by
  intro hu2
  have hp1 := tpath_of_inHalf hTree h1 hu1
  have hp2 := tpath_of_inHalf hTree h2 hu2
  have hEq : SimpleGraph.Walk.cons h1 (tpath hTree w1 u) =
      SimpleGraph.Walk.cons h2 (tpath hTree w2 u) := hp1.symm.trans hp2
  have hsup := congrArg SimpleGraph.Walk.support hEq
  simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
  have htail := hsup.2
  rw [← SimpleGraph.Walk.cons_tail_support (tpath hTree w1 u),
    ← SimpleGraph.Walk.cons_tail_support (tpath hTree w2 u)] at htail
  exact hne (List.cons.inj htail).1

private lemma exists_unique_branch (hTree : L.IsTree) {v u : U} (hvu : u ≠ v) :
    ∃ w, L.Adj v w ∧ inHalf hTree v w u := by
  set p := tpath hTree v u with hp_def
  have hp : p.IsPath := tpath_isPath hTree v u
  cases hp_eq : p with
  | nil => exact False.elim (hvu rfl)
  | @cons _ w _ hvw q =>
    rw [hp_eq] at hp
    have hq_eq : q = tpath hTree w u := tpath_unique hTree q hp.of_cons
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons, hq_eq] at hnd
    exact ⟨w, hvw, hnd.1⟩

private lemma parent_and_children (hTree : L.IsTree) {v u : U} (huv : u ≠ v) :
    ∃ par : U, L.Adj u par ∧ tdist hTree v par + 1 = tdist hTree v u ∧
      ∀ z : U, L.Adj u z →
        (z = par ∨ tdist hTree v z = tdist hTree v u + 1) := by
  obtain ⟨par, hupar, hpar_in⟩ := exists_unique_branch hTree huv.symm
  have hdist_par : tdist hTree v par + 1 = tdist hTree v u := by
    rw [tdist_symm hTree v u, tdist_symm hTree v par]
    exact (tdist_of_inHalf hTree hupar hpar_in).symm
  refine ⟨par, hupar, hdist_par, fun z huz => ?_⟩
  by_cases hzv : inHalf hTree u z v
  · left
    by_contra hne
    exact inHalf_disjoint_branches hTree hupar huz (Ne.symm hne) hpar_in hzv
  · right
    have hpz := tpath_of_not_inHalf hTree huz hzv
    have hdz : tdist hTree z v = tdist hTree u v + 1 := by
      unfold tdist
      rw [hpz, SimpleGraph.Walk.length_cons]
    rw [tdist_symm hTree v z, tdist_symm hTree v u]
    exact hdz

private lemma inHalf_child (hTree : L.IsTree) {v w u z : U}
    (hvw : L.Adj v w) (hu : inHalf hTree v w u) (huz : L.Adj u z)
    (hdist : tdist hTree v z = tdist hTree v u + 1) :
    inHalf hTree v w z := by
  by_contra hnot
  obtain ⟨huw, hzv⟩ := inHalf_boundary hTree hvw huz hu hnot
  rw [huw, hzv, tdist_self, tdist_adj hTree hvw] at hdist
  omega

/-- Canonical `(k - 1)`-ary rooted decoding of a half-tree `inHalf hTree v w`. -/
private lemma exists_halfTree_iso (hTree : L.IsTree)
    (hdeg : ∀ u, (L.neighborSet u).Finite ∧ Nat.card (L.neighborSet u) = k)
    (hk : 3 ≤ k)
    {v1 w1 v2 w2 : U} (h1 : L.Adj v1 w1) (h2 : L.Adj v2 w2) :
    ∃ e : {u // inHalf hTree v1 w1 u} ≃ {u // inHalf hTree v2 w2 u},
      e ⟨w1, inHalf_self hTree h1⟩ = ⟨w2, inHalf_self hTree h2⟩ ∧
      ∀ x y, L.Adj x.1 y.1 ↔ L.Adj (e x).1 (e y).1 := by
  classical
  have hdecode : ∀ (v w : U) (hvw : L.Adj v w),
      ∃ f : List (Fin (k - 1)) ≃ {u // inHalf hTree v w u},
        f [] = ⟨w, inHalf_self hTree hvw⟩ ∧
        ∀ l1 l2, L.Adj (f l1).1 (f l2).1 ↔ (∃ c, l2 = c :: l1) ∨ (∃ c, l1 = c :: l2) := by
    intro v w hvw
    let childSet : U → Set U := fun u => {z | L.Adj u z ∧ tdist hTree v z = tdist hTree v u + 1}
    have hchild_card : ∀ u, inHalf hTree v w u →
        (childSet u).Finite ∧ Nat.card (childSet u) = k - 1 := by
      intro u hu
      have huv : u ≠ v := fun h => not_inHalf_base hTree (h ▸ hu)
      obtain ⟨par, hupar, hpar_d, hall⟩ := parent_and_children hTree huv
      have hsub : childSet u ⊆ L.neighborSet u := fun z hz => hz.1
      have hfin : (childSet u).Finite := (hdeg u).1.subset hsub
      have hpar_not : par ∉ childSet u := by
        intro hp
        have := hp.2
        omega
      have hunion : L.neighborSet u = insert par (childSet u) := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, childSet, Set.mem_ofPred_eq]
        constructor
        · intro huz
          rcases hall z huz with rfl | hdz
          · exact Or.inl rfl
          · exact Or.inr ⟨huz, hdz⟩
        · rintro (rfl | ⟨huz, _⟩)
          · exact hupar
          · exact huz
      have hcard_eq : Nat.card (L.neighborSet u) = Nat.card (childSet u) + 1 := by
        rw [hunion, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hpar_not hfin,
          ← Nat.card_coe_set_eq]
      have hku := (hdeg u).2
      exact ⟨hfin, by omega⟩
    let childEquiv : ∀ u : {u // inHalf hTree v w u}, Fin (k - 1) ≃ childSet u.1 := fun u =>
      have _ : Finite (childSet u.1) := (hchild_card u.1 u.2).1.to_subtype
      (Finite.equivFinOfCardEq (hchild_card u.1 u.2).2).symm
    let dec : List (Fin (k - 1)) → {u // inHalf hTree v w u} := fun l =>
      List.rec ⟨w, inHalf_self hTree hvw⟩
        (fun c _ p => ⟨(childEquiv p c).1, inHalf_child hTree hvw p.2 (childEquiv p c).2.1 (childEquiv p c).2.2⟩) l
    have hdec_nil : dec [] = ⟨w, inHalf_self hTree hvw⟩ := rfl
    have hdec_cons : ∀ c r, (dec (c :: r)).1 = (childEquiv (dec r) c).1 := fun _ _ => rfl
    have hdec_dist : ∀ l, tdist hTree v (dec l).1 = l.length + 1 := by
      intro l
      induction l with
      | nil => exact tdist_adj hTree hvw
      | cons c r ih =>
        rw [hdec_cons, (childEquiv (dec r) c).2.2, ih]
        simp
    have hparent_uniq : ∀ {u p1 p2 : U}, u ≠ v →
        L.Adj u p1 → tdist hTree v p1 + 1 = tdist hTree v u →
        L.Adj u p2 → tdist hTree v p2 + 1 = tdist hTree v u → p1 = p2 := by
      intro u p1 p2 huv hup1 hd1 hup2 hd2
      obtain ⟨par, _, _, hall⟩ := parent_and_children hTree huv
      rcases hall p1 hup1 with rfl | hbad1
      · rcases hall p2 hup2 with rfl | hbad2
        · rfl
        · omega
      · omega
    have hdec_inj : Injective dec := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 heq
        cases l2 with
        | nil => rfl
        | cons c2 r2 =>
          have hd1 := hdec_dist []
          have hd2 := hdec_dist (c2 :: r2)
          rw [heq] at hd1
          simp only [List.length_nil, List.length_cons] at hd1 hd2
          omega
      | cons c1 r1 ih =>
        intro l2 heq
        cases l2 with
        | nil =>
          have hd1 := hdec_dist (c1 :: r1)
          have hd2 := hdec_dist []
          rw [heq] at hd1
          simp only [List.length_nil, List.length_cons] at hd1 hd2
          omega
        | cons c2 r2 =>
          have hu_eq : (dec (c1 :: r1)).1 = (dec (c2 :: r2)).1 := congrArg Subtype.val heq
          have huv : (dec (c1 :: r1)).1 ≠ v := fun h => not_inHalf_base hTree (h ▸ (dec (c1 :: r1)).2)
          have hp1_adj : L.Adj (dec (c1 :: r1)).1 (dec r1).1 := (childEquiv (dec r1) c1).2.1.symm
          have hp1_d : tdist hTree v (dec r1).1 + 1 = tdist hTree v (dec (c1 :: r1)).1 :=
            (childEquiv (dec r1) c1).2.2.symm
          have hp2_adj : L.Adj (dec (c1 :: r1)).1 (dec r2).1 := by
            rw [hu_eq]
            exact (childEquiv (dec r2) c2).2.1.symm
          have hp2_d : tdist hTree v (dec r2).1 + 1 = tdist hTree v (dec (c1 :: r1)).1 := by
            rw [hu_eq]
            exact (childEquiv (dec r2) c2).2.2.symm
          have hr_val : (dec r1).1 = (dec r2).1 :=
            hparent_uniq huv hp1_adj hp1_d hp2_adj hp2_d
          have hr_eq : r1 = r2 := ih (Subtype.ext hr_val)
          subst hr_eq
          have hc_val : (childEquiv (dec r1) c1).1 = (childEquiv (dec r1) c2).1 := hu_eq
          have hc_eq : c1 = c2 := (childEquiv (dec r1)).injective (Subtype.ext hc_val)
          subst hc_eq
          rfl
    have hdec_surj : Surjective dec := by
      have haux : ∀ n : ℕ, ∀ u : {u // inHalf hTree v w u},
          tdist hTree w u.1 = n → ∃ l, dec l = u := by
        intro n
        induction n with
        | zero =>
          intro u hu
          have hwu : w = u.1 := (tdist_eq_zero hTree).mp hu
          exact ⟨[], Subtype.ext hwu⟩
        | succ m ih =>
          intro u hu
          have huv : u.1 ≠ v := fun h => not_inHalf_base hTree (h ▸ u.2)
          obtain ⟨par, hupar, hpar_d, _⟩ := parent_and_children hTree huv
          have hpar_in : inHalf hTree v w par := by
            by_contra hnot
            obtain ⟨huw, _⟩ := inHalf_boundary hTree hvw hupar u.2 hnot
            rw [huw, tdist_self] at hu
            omega
          have hpar_dw : tdist hTree w par = m := by
            have h1 := tdist_of_inHalf hTree hvw u.2
            have h2 := tdist_of_inHalf hTree hvw hpar_in
            omega
          obtain ⟨r, hr⟩ := ih ⟨par, hpar_in⟩ hpar_dw
          have hu_child : u.1 ∈ childSet (dec r).1 := by
            rw [hr]
            exact ⟨hupar.symm, hpar_d.symm⟩
          let c : Fin (k - 1) := (childEquiv (dec r)).symm ⟨u.1, hu_child⟩
          refine ⟨c :: r, Subtype.ext ?_⟩
          rw [hdec_cons]
          exact congrArg Subtype.val ((childEquiv (dec r)).apply_symm_apply ⟨u.1, hu_child⟩)
      intro u
      exact haux (tdist hTree w u.1) u rfl
    let f : List (Fin (k - 1)) ≃ {u // inHalf hTree v w u} :=
      Equiv.ofBijective dec ⟨hdec_inj, hdec_surj⟩
    refine ⟨f, hdec_nil, fun l1 l2 => ?_⟩
    constructor
    · intro hadj
      have h1v : (dec l1).1 ≠ v := fun h => not_inHalf_base hTree (h ▸ (dec l1).2)
      obtain ⟨par1, hpar1_adj, hpar1_d, hall1⟩ := parent_and_children hTree h1v
      rcases hall1 (dec l2).1 hadj with h2par | h2child
      · right
        cases l1 with
        | nil =>
          have hpar1_eq_v : par1 = v :=
            hparent_uniq h1v hpar1_adj hpar1_d hvw.symm (by rw [tdist_self, tdist_adj hTree hvw])
          exact False.elim (not_inHalf_base hTree (hpar1_eq_v ▸ h2par ▸ (dec l2).2))
        | cons c1 r1 =>
          have hp_eq : (dec r1).1 = par1 :=
            hparent_uniq h1v (childEquiv (dec r1) c1).2.1.symm
              (childEquiv (dec r1) c1).2.2.symm hpar1_adj hpar1_d
          have hl2_eq : l2 = r1 := hdec_inj (Subtype.ext (h2par.trans hp_eq.symm))
          exact ⟨c1, hl2_eq ▸ rfl⟩
      · left
        cases l2 with
        | nil =>
          have hd1 := hdec_dist l1
          have hd2 := hdec_dist []
          simp only [List.length_nil] at hd2
          omega
        | cons c2 r2 =>
          have h2v : (dec (c2 :: r2)).1 ≠ v :=
            fun h => not_inHalf_base hTree (h ▸ (dec (c2 :: r2)).2)
          have hp_eq : (dec r2).1 = (dec l1).1 :=
            hparent_uniq h2v (childEquiv (dec r2) c2).2.1.symm
              (childEquiv (dec r2) c2).2.2.symm hadj.symm h2child.symm
          have hl1_eq : r2 = l1 := hdec_inj (Subtype.ext hp_eq)
          exact ⟨c2, hl1_eq ▸ rfl⟩
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact (childEquiv (dec l1) c).2.1
      · exact (childEquiv (dec l2) c).2.1.symm
  obtain ⟨f1, hf1_nil, hf1_adj⟩ := hdecode v1 w1 h1
  obtain ⟨f2, hf2_nil, hf2_adj⟩ := hdecode v2 w2 h2
  let e := f1.symm.trans f2
  refine ⟨e, ?_, fun x y => ?_⟩
  · simp [e, ← hf1_nil, hf2_nil]
  · have hx := f1.apply_symm_apply x
    have hy := f1.apply_symm_apply y
    rw [← hx, ← hy, hf1_adj, ← hf2_adj]
    simp [e]

/-- Swap automorphism exchanging two branches `inHalf v w1` and `inHalf v w2` around `v`,
fixing `v` and every vertex outside `inHalf v w1 ∪ inHalf v w2`. -/
private lemma exists_swapHalf (hTree : L.IsTree) (hd : ∀ u v, L.Adj u v → d u ≠ d v)
    (hdeg : ∀ u, (L.neighborSet u).Finite ∧ Nat.card (L.neighborSet u) = k)
    (hk : 3 ≤ k)
    {v w1 w2 : U} (h1 : L.Adj v w1) (h2 : L.Adj v w2) (hne : w1 ≠ w2) :
    ∃ α : Perm U,
      (∀ u x, L.Adj u x ↔ L.Adj (α u) (α x)) ∧
      (∀ u, d (α u) = d u) ∧
      α v = v ∧ α w1 = w2 ∧ α w2 = w1 ∧
      ∀ u, ¬ inHalf hTree v w1 u → ¬ inHalf hTree v w2 u → α u = u := by
  classical
  obtain ⟨e, hew, headj⟩ := exists_halfTree_iso hTree hdeg hk h1 h2
  have hdisj : ∀ u, inHalf hTree v w1 u → ¬ inHalf hTree v w2 u :=
    fun u hu1 => inHalf_disjoint_branches hTree h1 h2 hne hu1
  let f : U → U := fun u =>
    if hu1 : inHalf hTree v w1 u then (e ⟨u, hu1⟩).1
    else if hu2 : inHalf hTree v w2 u then (e.symm ⟨u, hu2⟩).1
    else u
  have hf_inv : ∀ u, f (f u) = u := by
    intro u
    by_cases hu1 : inHalf hTree v w1 u
    · have hfu : f u = (e ⟨u, hu1⟩).1 := by dsimp only [f]; rw [dif_pos hu1]
      have hfu2 : inHalf hTree v w2 (f u) := hfu ▸ (e ⟨u, hu1⟩).2
      have hfu1 : ¬ inHalf hTree v w1 (f u) := fun h => hdisj (f u) h hfu2
      dsimp only [f]
      rw [dif_pos hu1, dif_neg (hfu ▸ hfu1), dif_pos (hfu ▸ hfu2)]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨u, hu1⟩)
    · by_cases hu2 : inHalf hTree v w2 u
      · have hfu : f u = (e.symm ⟨u, hu2⟩).1 := by dsimp only [f]; rw [dif_neg hu1, dif_pos hu2]
        have hfu1 : inHalf hTree v w1 (f u) := hfu ▸ (e.symm ⟨u, hu2⟩).2
        dsimp only [f]
        rw [dif_neg hu1, dif_pos hu2, dif_pos (hfu ▸ hfu1)]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu2⟩)
      · have hfu : f u = u := by dsimp only [f]; rw [dif_neg hu1, dif_neg hu2]
        rw [hfu, hfu]
  let α : Perm U :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv }
  have hα_v : α v = v := by
    simp [α, f, not_inHalf_base hTree]
  have hα_w1 : α w1 = w2 := by
    have hw1 : inHalf hTree v w1 w1 := inHalf_self hTree h1
    simp [α, f, hw1, hew]
  have hα_w2 : α w2 = w1 := by
    have hw2 : inHalf hTree v w2 w2 := inHalf_self hTree h2
    have hw1 : ¬ inHalf hTree v w1 w2 := fun h => hdisj w2 h hw2
    have hew' : e.symm ⟨w2, hw2⟩ = ⟨w1, inHalf_self hTree h1⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, hew]
    simp [α, f, hw1, hw2, hew']
  have hα_out : ∀ u, ¬ inHalf hTree v w1 u → ¬ inHalf hTree v w2 u → α u = u := by
    intro u h1u h2u
    simp [α, f, h1u, h2u]
  have hα_adj_fwd : ∀ u x, L.Adj u x → L.Adj (α u) (α x) := by
    intro u x hux
    by_cases hu1 : inHalf hTree v w1 u
    · by_cases hx1 : inHalf hTree v w1 x
      · change L.Adj (f u) (f x)
        dsimp only [f]
        rw [dif_pos hu1, dif_pos hx1]
        exact (headj ⟨u, hu1⟩ ⟨x, hx1⟩).mp hux
      · obtain ⟨rfl, rfl⟩ := inHalf_boundary hTree h1 hux hu1 hx1
        rw [hα_w1, hα_v]
        exact h2.symm
    · by_cases hx1 : inHalf hTree v w1 x
      · obtain ⟨rfl, rfl⟩ := inHalf_boundary hTree h1 hux.symm hx1 hu1
        rw [hα_v, hα_w1]
        exact h2
      · by_cases hu2 : inHalf hTree v w2 u
        · by_cases hx2 : inHalf hTree v w2 x
          · change L.Adj (f u) (f x)
            dsimp only [f]
            rw [dif_neg hu1, dif_pos hu2, dif_neg hx1, dif_pos hx2]
            have h := (headj (e.symm ⟨u, hu2⟩) (e.symm ⟨x, hx2⟩)).mpr
            rw [e.apply_symm_apply, e.apply_symm_apply] at h
            exact h hux
          · obtain ⟨rfl, rfl⟩ := inHalf_boundary hTree h2 hux hu2 hx2
            rw [hα_w2, hα_v]
            exact h1.symm
        · by_cases hx2 : inHalf hTree v w2 x
          · obtain ⟨rfl, rfl⟩ := inHalf_boundary hTree h2 hux.symm hx2 hu2
            rw [hα_v, hα_w2]
            exact h1
          · rw [hα_out u hu1 hu2, hα_out x hx1 hx2]
            exact hux
  have hα_adj : ∀ u x, L.Adj u x ↔ L.Adj (α u) (α x) := by
    intro u x
    refine ⟨hα_adj_fwd u x, fun h => ?_⟩
    have h' := hα_adj_fwd (α u) (α x) h
    simpa [α, hf_inv] using h'
  have hα_col : ∀ u, d (α u) = d u :=
    color_preserve_of_adj_and_one hTree hd hα_adj (by rw [hα_v])
  exact ⟨α, hα_adj, hα_col, hα_v, hα_w1, hα_w2, hα_out⟩

/-- Existence of a translation by 2 along a bi-infinite geodesic `ℓ : ℤ → U` avoiding `inHalf v w`. -/
private lemma exists_geodesic_shift (hTree : L.IsTree) (hd : ∀ u v, L.Adj u v → d u ≠ d v)
    (hdeg : ∀ u, (L.neighborSet u).Finite ∧ Nat.card (L.neighborSet u) = k)
    (hk : 6 ≤ k) {v w : U} (hvw : L.Adj v w) :
    ∃ (t : Perm U) (proj : U → ℤ),
      (∀ u x, L.Adj u x ↔ L.Adj (t u) (t x)) ∧
      (∀ u, d (t u) = d u) ∧
      proj v = 0 ∧
      (∀ u, inHalf hTree v w u → proj u = 0) ∧
      (∀ u, proj (t u) = proj u + 2) := by
  classical
  have hex_two : ∀ (u x : U), ∃ y z : U, L.Adj u y ∧ L.Adj u z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z := by
    intro u x
    have _ : Finite (L.neighborSet u) := (hdeg u).1.to_subtype
    have hne1 : ∃ y : L.neighborSet u, y.1 ≠ x := by
      by_contra hno
      push Not at hno
      have hsub : Set.range (Subtype.val : L.neighborSet u → U) ⊆ ({x} : Set U) := by
        rintro _ ⟨y, rfl⟩
        exact Set.mem_singleton_iff.mpr (hno y)
      have hle : Nat.card (L.neighborSet u) ≤ Nat.card ({x} : Set U) := by
        rw [← Nat.card_range_of_injective Subtype.val_injective]
        exact Nat.card_mono (Set.toFinite _) hsub
      have h1 : Nat.card ({x} : Set U) = 1 := by simp
      have hku := (hdeg u).2
      omega
    obtain ⟨⟨y, hy⟩, hyx⟩ := hne1
    have hne2 : ∃ z : L.neighborSet u, z.1 ≠ x ∧ z.1 ≠ y := by
      by_contra hno
      push Not at hno
      have hsub : Set.range (Subtype.val : L.neighborSet u → U) ⊆ ({x, y} : Set U) := by
        rintro _ ⟨z, rfl⟩
        by_cases hzx : z.1 = x
        · exact Or.inl hzx
        · exact Or.inr (hno z hzx)
      have hle : Nat.card (L.neighborSet u) ≤ Nat.card ({x, y} : Set U) := by
        rw [← Nat.card_range_of_injective Subtype.val_injective]
        exact Nat.card_mono (Set.toFinite _) hsub
      have h2 : Nat.card ({x, y} : Set U) ≤ 2 := by
        have hfin2 : ({x, y} : Set U) = (({x, y} : Finset U) : Set U) := by simp
        rw [hfin2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
        exact Finset.card_le_two
      have hku := (hdeg u).2
      omega
    obtain ⟨⟨z, hz⟩, hzx, hzy⟩ := hne2
    exact ⟨y, z, hy, hz, hyx, hzx, hzy.symm⟩
  obtain ⟨a, b, hva, hvb, haw, hbw, hab⟩ := hex_two v w
  have hnext : ∀ (prev cur : U), ∃ nxt : U, L.Adj cur nxt ∧ nxt ≠ prev := fun prev cur =>
    let h := hex_two cur prev
    ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.1⟩
  let stepP : U × U → U × U := fun p => (p.2, (hnext p.1 p.2).choose)
  let rayPos : ℕ → U × U := fun n => Nat.rec (v, a) (fun _ p => stepP p) n
  let rayNeg : ℕ → U × U := fun n => Nat.rec (v, b) (fun _ p => stepP p) n
  let ℓ : ℤ → U := fun n =>
    if 0 ≤ n then (rayPos n.toNat).1 else (rayNeg (-n).toNat).1
  have hpos_adj : ∀ n : ℕ, L.Adj (rayPos n).1 (rayPos (n + 1)).1 := by
    intro n
    cases n with
    | zero => exact hva
    | succ m => exact (hnext (rayPos m).1 (rayPos m).2).choose_spec.1
  have hpos_snd : ∀ n : ℕ, (rayPos n).2 = (rayPos (n + 1)).1 := fun _ => rfl
  have hpos_nb : ∀ n : ℕ, (rayPos (n + 2)).1 ≠ (rayPos n).1 := fun n =>
    (hnext (rayPos n).1 (rayPos n).2).choose_spec.2
  have hneg_adj : ∀ n : ℕ, L.Adj (rayNeg n).1 (rayNeg (n + 1)).1 := by
    intro n
    cases n with
    | zero => exact hvb
    | succ m => exact (hnext (rayNeg m).1 (rayNeg m).2).choose_spec.1
  have hneg_nb : ∀ n : ℕ, (rayNeg (n + 2)).1 ≠ (rayNeg n).1 := fun n =>
    (hnext (rayNeg n).1 (rayNeg n).2).choose_spec.2
  have hℓ_adj : ∀ n : ℤ, L.Adj (ℓ n) (ℓ (n + 1)) := by
    intro n
    by_cases hn : 0 ≤ n
    · have hn1 : 0 ≤ n + 1 := by omega
      have htn : (n + 1).toNat = n.toNat + 1 := by omega
      simp only [ℓ, hn, hn1, ↓reduceIte, htn]
      exact hpos_adj n.toNat
    · by_cases hn1 : 0 ≤ n + 1
      · have hneq : n = -1 := by omega
        subst hneq
        simpa [ℓ, rayPos, rayNeg] using hvb.symm
      · have htn : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
        simp only [ℓ, hn, hn1, ↓reduceIte, htn]
        exact (hneg_adj (-(n + 1)).toNat).symm
  have hℓ_nb : ∀ n : ℤ, ℓ (n + 2) ≠ ℓ n := by
    intro n
    by_cases hn : 0 ≤ n
    · have hn2 : 0 ≤ n + 2 := by omega
      have htn : (n + 2).toNat = n.toNat + 2 := by omega
      simp only [ℓ, hn, hn2, ↓reduceIte, htn]
      exact hpos_nb n.toNat
    · by_cases hn1 : n = -1
      · subst hn1
        simpa [ℓ, rayPos, rayNeg] using hab
      · by_cases hn2 : n = -2
        · subst hn2
          simpa [ℓ, rayPos, rayNeg] using (hneg_nb 0).symm
        · have hn2' : ¬ 0 ≤ n + 2 := by omega
          have htn : (-n).toNat = (-(n + 2)).toNat + 2 := by
            have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
            have h2 : ((-(n + 2)).toNat : ℤ) = -(n + 2) := Int.toNat_of_nonneg (by omega)
            omega
          simp only [ℓ, hn, hn2', ↓reduceIte, htn]
          exact (hneg_nb (-(n + 2)).toNat).symm
  have hℓ_walk : ∀ (d0 : ℕ) (n : ℤ), ∃ p : L.Walk (ℓ n) (ℓ (n + d0)), p.IsPath ∧ p.length = d0 ∧
      (d0 = 0 ∨ ∃ p' : L.Walk (ℓ (n + 1)) (ℓ (n + d0)), p = SimpleGraph.Walk.cons (hℓ_adj n) p') := by
    intro d0
    induction d0 with
    | zero =>
      intro n
      refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp, by simp, Or.inl rfl⟩
    | succ m ih =>
      intro n
      obtain ⟨p, hp, hplen, hshape⟩ := ih (n + 1)
      have hnotmem : ℓ n ∉ p.support := by
        intro hmem
        rcases hshape with rfl | ⟨p', rfl⟩
        · have h0 : (n + 1 + ((0 : ℕ) : ℤ)) = n + 1 := by omega
          have heq_p : p = SimpleGraph.Walk.nil.copy rfl (congrArg ℓ h0.symm) :=
            (tpath_unique hTree p hp).trans (tpath_unique hTree _ (by simp)).symm
          have hnil2 : p.support = [ℓ (n + 1)] := by rw [heq_p]; simp
          rw [hnil2, List.mem_singleton] at hmem
          exact (hℓ_adj n).ne hmem
        · have htu : (SimpleGraph.Walk.cons (hℓ_adj (n + 1)) p').takeUntil (ℓ n) hmem =
              (hℓ_adj n).symm.toWalk :=
            (tpath_unique hTree _ (hp.takeUntil hmem)).trans
              (tpath_unique hTree _ (hℓ_adj n).symm.isPath_toWalk).symm
          have hmem' : ℓ n ∈ p'.support := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            exact hmem.resolve_left (hℓ_adj n).ne
          rw [SimpleGraph.Walk.takeUntil_cons hmem' (hℓ_adj n).ne.symm] at htu
          have hsup := congrArg SimpleGraph.Walk.support htu
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
            SimpleGraph.Walk.support_nil, List.cons.injEq] at hsup
          have hsup2 : ℓ (n + 1 + 1) :: (p'.takeUntil (ℓ n) hmem').support.tail = [ℓ n] := by
            rw [SimpleGraph.Walk.cons_tail_support]
            exact hsup.2
          have h2 : ℓ (n + 2) = ℓ n := by
            rw [show n + 2 = n + 1 + 1 by omega]
            exact (List.cons.inj hsup2).1
          exact hℓ_nb n h2
      have hEq : (n + 1 + (m : ℤ)) = n + ((m + 1 : ℕ) : ℤ) := by omega
      let p2 : L.Walk (ℓ (n + 1)) (ℓ (n + ((m + 1 : ℕ) : ℤ))) := p.copy rfl (congrArg ℓ hEq)
      have hp2 : p2.IsPath := by simpa [p2] using hp
      have hnot2 : ℓ n ∉ p2.support := by simpa [p2] using hnotmem
      exact ⟨SimpleGraph.Walk.cons (hℓ_adj n) p2, SimpleGraph.Walk.IsPath.cons hp2 hnot2,
        by simp [p2, hplen], Or.inr ⟨p2, rfl⟩⟩
  have hℓ_dist : ∀ (d0 : ℕ) (a : ℤ), tdist hTree (ℓ a) (ℓ (a + d0)) = d0 := by
    intro d0 a
    obtain ⟨p, hp, hplen, _⟩ := hℓ_walk d0 a
    unfold tdist
    rw [← tpath_unique hTree p hp, hplen]
  have hℓ_inHalf_right : ∀ (n : ℤ) (m : ℕ), inHalf hTree (ℓ n) (ℓ (n + 1)) (ℓ (n + 1 + m)) := by
    intro n m
    obtain ⟨p, hp, _, hshape⟩ := hℓ_walk (m + 1) n
    rcases hshape with h0 | ⟨p', rfl⟩
    · exact False.elim (Nat.succ_ne_zero m h0)
    · have hEq : n + ((m + 1 : ℕ) : ℤ) = n + 1 + m := by omega
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hp' : p'.copy rfl (congrArg ℓ hEq) = tpath hTree (ℓ (n + 1)) (ℓ (n + 1 + m)) :=
        tpath_unique hTree _ (by simpa using hp.of_cons)
      intro hmem
      rw [← hp', SimpleGraph.Walk.support_copy] at hmem
      exact hnd.1 hmem
  have hℓ_inHalf_left : ∀ (n : ℤ) (m : ℕ), inHalf hTree (ℓ n) (ℓ (n - 1)) (ℓ (n - 1 - m)) := by
    intro n m
    have hEdge : L.Adj (ℓ (n - 1)) (ℓ n) := by
      have := hℓ_adj (n - 1); rwa [show n - 1 + 1 = n by omega] at this
    rw [inHalf_iff_not_inHalf_symm hTree hEdge.symm]
    intro hbad
    have hd_m : tdist hTree (ℓ (n - 1 - m)) (ℓ (n - 1)) = m := by
      have h := hℓ_dist m (n - 1 - m)
      rwa [show n - 1 - m + (m : ℤ) = n - 1 by omega] at h
    have hd_m1 : tdist hTree (ℓ (n - 1 - m)) (ℓ n) = m + 1 := by
      have h := hℓ_dist (m + 1) (n - 1 - m)
      rwa [show n - 1 - m + ((m + 1 : ℕ) : ℤ) = n by omega] at h
    have hbad_d := tdist_of_inHalf hTree hEdge hbad
    rw [tdist_symm hTree (ℓ (n - 1)), tdist_symm hTree (ℓ n)] at hbad_d
    omega
  have hℓ_inj : Injective ℓ := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, n = m + 1 + d0 := ⟨(n - m - 1).toNat, by omega⟩
      have hin := hℓ_inHalf_right m d0
      rw [← hd0, ← hmn] at hin
      exact not_inHalf_base hTree hin
    · obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, m = n + 1 + d0 := ⟨(m - n - 1).toNat, by omega⟩
      have hin := hℓ_inHalf_right n d0
      rw [← hd0, hmn] at hin
      exact not_inHalf_base hTree hin
  -- Hanging neighbors at ℓ n
  let hang : ℤ → Set U := fun n => {z | L.Adj (ℓ n) z ∧ z ≠ ℓ (n - 1) ∧ z ≠ ℓ (n + 1)}
  have hhang_card : ∀ n : ℤ, (hang n).Finite ∧ Nat.card (hang n) = k - 2 := by
    intro n
    have hsub : hang n ⊆ L.neighborSet (ℓ n) := fun z hz => hz.1
    have hfin : (hang n).Finite := (hdeg (ℓ n)).1.subset hsub
    have h1 : L.Adj (ℓ n) (ℓ (n + 1)) := hℓ_adj n
    have h2 : L.Adj (ℓ n) (ℓ (n - 1)) := by
      have := hℓ_adj (n - 1); rw [show n - 1 + 1 = n by omega] at this; exact this.symm
    have hne12 : ℓ (n - 1) ≠ ℓ (n + 1) := fun h => by have := hℓ_inj h; omega
    have hnot1 : ℓ (n + 1) ∉ hang n := fun h => h.2.2 rfl
    have hnot2 : ℓ (n - 1) ∉ insert (ℓ (n + 1)) (hang n) := by
      rintro (h | h)
      · exact hne12 h
      · exact h.2.1 rfl
    have hunion : L.neighborSet (ℓ n) = insert (ℓ (n - 1)) (insert (ℓ (n + 1)) (hang n)) := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, hang, Set.mem_ofPred_eq]
      constructor
      · intro hz
        by_cases hzm : z = ℓ (n - 1)
        · exact Or.inl hzm
        · by_cases hzp : z = ℓ (n + 1)
          · exact Or.inr (Or.inl hzp)
          · exact Or.inr (Or.inr ⟨hz, hzm, hzp⟩)
      · rintro (rfl | rfl | ⟨hz, _, _⟩)
        · exact h2
        · exact h1
        · exact hz
    have hcard : Nat.card (L.neighborSet (ℓ n)) = Nat.card (hang n) + 2 := by
      rw [hunion, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot2 (hfin.insert _),
        Set.ncard_insert_of_notMem hnot1 hfin, ← Nat.card_coe_set_eq]
    have hkn := (hdeg (ℓ n)).2
    exact ⟨hfin, by omega⟩
  -- Every vertex u has a unique n : ℤ such that u = ℓ n or u ∈ inHalf (ℓ n) z for some z ∈ hang n
  have hdecomp : ∀ u : U, ∃ n : ℤ, u = ℓ n ∨ ∃ z ∈ hang n, inHalf hTree (ℓ n) z u := by
    intro u
    set p := tpath hTree (ℓ 0) u
    have hp : p.IsPath := tpath_isPath hTree (ℓ 0) u
    -- Find the vertex on p closest to u that lies in Set.range ℓ
    have hex_min : ∃ m : ℕ, ∃ n : ℤ, tdist hTree (ℓ n) u = m := ⟨tdist hTree (ℓ 0) u, 0, rfl⟩
    let m0 := Nat.find hex_min
    obtain ⟨n, hn⟩ := Nat.find_spec hex_min
    have hmin : ∀ n' : ℤ, m0 ≤ tdist hTree (ℓ n') u := fun n' => Nat.find_min' hex_min ⟨n', rfl⟩
    refine ⟨n, ?_⟩
    by_cases hu : u = ℓ n
    · exact Or.inl hu
    · right
      obtain ⟨z, hnz, hzu⟩ := exists_unique_branch hTree hu
      have hz_ne_p : z ≠ ℓ (n + 1) := by
        rintro rfl
        have hd1 := tdist_of_inHalf hTree hnz hzu
        have := hmin (n + 1)
        omega
      have hz_ne_m : z ≠ ℓ (n - 1) := by
        rintro rfl
        have hd1 := tdist_of_inHalf hTree hnz hzu
        have := hmin (n - 1)
        omega
      exact ⟨z, ⟨hnz, hz_ne_m, hz_ne_p⟩, hzu⟩
  -- Uniqueness of n in the decomposition
  have hdecomp_uniq : ∀ {u : U} {n1 n2 : ℤ},
      (u = ℓ n1 ∨ ∃ z ∈ hang n1, inHalf hTree (ℓ n1) z u) →
      (u = ℓ n2 ∨ ∃ z ∈ hang n2, inHalf hTree (ℓ n2) z u) → n1 = n2 := by
    -- Helper: if n1 < n2, any u in fiber n2 lies in inHalf (ℓ n1) (ℓ (n1 + 1))
    have hright : ∀ {u : U} {n1 n2 : ℤ}, n1 < n2 →
        (u = ℓ n2 ∨ ∃ z ∈ hang n2, inHalf hTree (ℓ n2) z u) →
        inHalf hTree (ℓ n1) (ℓ (n1 + 1)) u := by
      intro u n1 n2 hlt h2
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n2 = n1 + 1 + m := ⟨(n2 - n1 - 1).toNat, by omega⟩
      rcases h2 with rfl | ⟨z, hz, hzu⟩
      · rw [hm]
        exact hℓ_inHalf_right n1 m
      · have h_in_n2 : inHalf hTree (ℓ n1) (ℓ (n1 + 1)) (ℓ n2) := hm ▸ hℓ_inHalf_right n1 m
        -- path from ℓ (n1 + 1) to u passes through ℓ n2 and then z without hitting ℓ n1
        -- equivalently, ¬ inHalf (ℓ n2) z (ℓ n1) and ¬ inHalf (ℓ n2) z (ℓ (n1 + 1))
        -- Prove by contraposition on boundary? Even simpler:
        -- inHalf (ℓ n2) (ℓ (n2 - 1)) (ℓ n1) is true!
        have h_n1_left : inHalf hTree (ℓ n2) (ℓ (n2 - 1)) (ℓ n1) := by
          obtain ⟨m', hm'⟩ : ∃ m' : ℕ, n1 = n2 - 1 - m' := ⟨(n2 - 1 - n1).toNat, by omega⟩
          rw [hm']
          exact hℓ_inHalf_left n2 m'
        have h_n2_adj_m : L.Adj (ℓ n2) (ℓ (n2 - 1)) := by
          have := hℓ_adj (n2 - 1); rw [show n2 - 1 + 1 = n2 by omega] at this; exact this.symm
        -- Since z ≠ ℓ (n2 - 1), inHalf (ℓ n2) z u and inHalf (ℓ n2) (ℓ (n2 - 1)) (ℓ n1)
        -- implies ℓ n2 ∈ (tpath (ℓ n1) u).support!
        have h_n1_not_z : ¬ inHalf hTree (ℓ n2) z (ℓ n1) :=
          inHalf_disjoint_branches hTree h_n2_adj_m hz.1 (Ne.symm hz.2.1) h_n1_left
        -- Since u ∈ inHalf (ℓ n2) z and ℓ n1 ∉ inHalf (ℓ n2) z, look at tpath (ℓ n1) u:
        -- wait: show ℓ n1 ∉ (tpath (ℓ (n1+1)) u).support directly via concatenation of paths!
        have h_n1p_not_z : ¬ inHalf hTree (ℓ n2) z (ℓ (n1 + 1)) := by
          by_cases heq : n1 + 1 = n2
          · rw [heq]; exact not_inHalf_base hTree
          · obtain ⟨m', hm'⟩ : ∃ m' : ℕ, n1 + 1 = n2 - 1 - m' := ⟨(n2 - 2 - n1).toNat, by omega⟩
            have hleft := hm' ▸ hℓ_inHalf_left n2 m'
            exact inHalf_disjoint_branches hTree h_n2_adj_m hz.1 (Ne.symm hz.2.1) hleft
        -- Now prove: if y ∉ inHalf a b, x ∈ inHalf a b, and a ∈ inHalf c d (with y = c or d):
        -- Actually, since ℓ (n1 + 1) ∉ inHalf (ℓ n2) z and u ∈ inHalf (ℓ n2) z:
        -- Consider the walk p1 := tpath (ℓ (n1 + 1)) (ℓ n2) and p2 := tpath (ℓ n2) u.
        -- Wait: p2 = cons hz.1 (tpath z u), and every vertex of (tpath z u) is in inHalf (ℓ n2) z!
        -- While NO vertex of p1 is in inHalf (ℓ n2) z (because p1 goes from ℓ (n1+1) to ℓ n2 along ℓ)!
        -- Let's prove: for any a, b, x, y with L.Adj a b, ¬ inHalf a b y, inHalf a b x:
        -- (tpath y a).append (tpath a x) is a path!
        have hdisj_supp : ∀ w0 ∈ (tpath hTree (ℓ (n1 + 1)) (ℓ n2)).support,
            w0 ∉ (tpath hTree z u).support := by
          intro w0 hw0 hzu0
          have hw0_in : inHalf hTree (ℓ n2) z w0 := by
            intro hmem
            have htu := tpath_unique hTree ((tpath hTree z u).takeUntil w0 hzu0)
              ((tpath_isPath hTree z u).takeUntil hzu0)
            rw [← htu] at hmem
            exact hzu (SimpleGraph.Walk.support_takeUntil_subset_support _ hzu0 hmem)
          have hw0_not : ¬ inHalf hTree (ℓ n2) z w0 := by
            intro hw0_in'
            have htu := tpath_unique hTree ((tpath hTree (ℓ (n1 + 1)) (ℓ n2)).takeUntil w0 hw0)
              ((tpath_isPath hTree (ℓ (n1 + 1)) (ℓ n2)).takeUntil hw0)
            -- w0 ∈ inHalf (ℓ n2) z and ℓ (n1 + 1) ∉ inHalf (ℓ n2) z ⇒ ℓ n2 ∈ (tpath (ℓ (n1+1)) w0).support
            have hp_w0 := tpath_of_inHalf hTree hz.1 hw0_in'
            have h_w0_to_n1p : ℓ n2 ∈ (tpath hTree (ℓ (n1 + 1)) w0).support := by
              -- reverse of tpath w0 (ℓ (n1+1)): if ℓ n2 ∉ support, then tpath (ℓ (n1+1)) w0 stays outside?
              -- Actually easier: use inHalf_boundary by induction on walk!
              have hcross : ∀ {a b : U} (q : L.Walk a b),
                  ¬ inHalf hTree (ℓ n2) z a → inHalf hTree (ℓ n2) z b → ℓ n2 ∈ q.support := by
                intro a b q
                induction q with
                | nil => intro ha hb; exact False.elim (ha hb)
                | @cons x y c hxy q' ih =>
                  intro hx hc
                  by_cases hy : inHalf hTree (ℓ n2) z y
                  · obtain ⟨rfl, rfl⟩ := inHalf_boundary hTree hz.1 hxy.symm hy hx
                    exact SimpleGraph.Walk.start_mem_support _
                  · rw [SimpleGraph.Walk.support_cons]
                    exact List.mem_cons_of_mem _ (ih hy hc)
              exact hcross (tpath hTree (ℓ (n1 + 1)) w0) h_n1p_not_z hw0_in'
            rw [← htu] at h_w0_to_n1p
            have hne_w0 : w0 ≠ ℓ n2 := fun h => not_inHalf_base hTree (h ▸ hw0_in')
            exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil
              (tpath_isPath hTree (ℓ (n1 + 1)) (ℓ n2)) hw0 hne_w0.symm h_w0_to_n1p
          exact hw0_not hw0_in
        have hconcat_path : ((tpath hTree (ℓ (n1 + 1)) (ℓ n2)).append
            (SimpleGraph.Walk.cons hz.1 (tpath hTree z u))).IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          rw [SimpleGraph.Walk.support_append, List.nodup_append]
          refine ⟨(tpath_isPath hTree (ℓ (n1 + 1)) (ℓ n2)).support_nodup, ?_, ?_⟩
          · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact (tpath_isPath hTree z u).support_nodup
          · intro w0 hw0 x hx hwx
            subst hwx
            rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
            exact hdisj_supp w0 hw0 hx
        have hpath_eq := tpath_unique hTree _ hconcat_path
        intro hmem
        rw [← hpath_eq, SimpleGraph.Walk.support_append, List.mem_append] at hmem
        rcases hmem with hleft | hright'
        · exact h_in_n2 hleft
        · rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hright'
          have h_n1_in : inHalf hTree (ℓ n2) z (ℓ n1) := by
            intro hbad
            have htu := tpath_unique hTree ((tpath hTree z u).takeUntil (ℓ n1) hright')
              ((tpath_isPath hTree z u).takeUntil hright')
            rw [← htu] at hbad
            exact hzu (SimpleGraph.Walk.support_takeUntil_subset_support _ hright' hbad)
          exact h_n1_not_z h_n1_in
    intro u n1 n2 h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h_in := hright hlt h2
      rcases h1 with rfl | ⟨z, hz, hzu⟩
      · exact not_inHalf_base hTree h_in
      · exact inHalf_disjoint_branches hTree (hℓ_adj n1) hz.1 hz.2.2.symm h_in hzu
    · have h_in := hright hgt h1
      rcases h2 with rfl | ⟨z, hz, hzu⟩
      · exact not_inHalf_base hTree h_in
      · exact inHalf_disjoint_branches hTree (hℓ_adj n2) hz.1 hz.2.2.symm h_in hzu
  let proj : U → ℤ := fun u => (hdecomp u).choose
  have hproj_spec : ∀ u, u = ℓ (proj u) ∨ ∃ z ∈ hang (proj u), inHalf hTree (ℓ (proj u)) z u :=
    fun u => (hdecomp u).choose_spec
  have hproj_eq : ∀ {u : U} {n : ℤ},
      (u = ℓ n ∨ ∃ z ∈ hang n, inHalf hTree (ℓ n) z u) → proj u = n :=
    fun h => hdecomp_uniq (hproj_spec _) h
  have hproj_line : ∀ n : ℤ, proj (ℓ n) = n := fun n => hproj_eq (Or.inl rfl)
  have hproj_hang : ∀ (n : ℤ) (z : hang n) (u : U), inHalf hTree (ℓ n) z.1 u → proj u = n :=
    fun n z u hu => hproj_eq (Or.inr ⟨z.1, z.2, hu⟩)
  -- For each n, pick bijection hang n ≃ hang (n + 2) and half-tree isos
  let hangEquiv : ∀ n : ℤ, hang n ≃ hang (n + 2) := fun n =>
    have _ : Finite (hang n) := (hhang_card n).1.to_subtype
    have _ : Finite (hang (n + 2)) := (hhang_card (n + 2)).1.to_subtype
    (Finite.equivFinOfCardEq (hhang_card n).2).trans
      (Finite.equivFinOfCardEq (hhang_card (n + 2)).2).symm
  let isoH : ∀ (n : ℤ) (z : hang n),
      {u // inHalf hTree (ℓ n) z.1 u} ≃ {u // inHalf hTree (ℓ (n + 2)) (hangEquiv n z).1 u} :=
    fun n z => (exists_halfTree_iso hTree hdeg (by omega) z.2.1 (hangEquiv n z).2.1).choose
  have hisoH_root : ∀ (n : ℤ) (z : hang n),
      isoH n z ⟨z.1, inHalf_self hTree z.2.1⟩ =
        ⟨(hangEquiv n z).1, inHalf_self hTree (hangEquiv n z).2.1⟩ :=
    fun n z => (exists_halfTree_iso hTree hdeg (by omega) z.2.1 (hangEquiv n z).2.1).choose_spec.1
  have hisoH_adj : ∀ (n : ℤ) (z : hang n) x y,
      L.Adj x.1 y.1 ↔ L.Adj (isoH n z x).1 (isoH n z y).1 :=
    fun n z => (exists_halfTree_iso hTree hdeg (by omega) z.2.1 (hangEquiv n z).2.1).choose_spec.2
  -- Define forward map tf and backward map tb via fiber helper
  let tf_at : ∀ (n : ℤ) (u : U), (u = ℓ n ∨ ∃ z ∈ hang n, inHalf hTree (ℓ n) z u) → U :=
    fun n u hu =>
      if hcond : u = ℓ n then ℓ (n + 2)
      else
        let hex := hu.resolve_left hcond
        let z : hang n := ⟨hex.choose, hex.choose_spec.1⟩
        (isoH n z ⟨u, hex.choose_spec.2⟩).1
  let tf : U → U := fun u => tf_at (proj u) u (hproj_spec u)
  let tb_at : ∀ (n : ℤ) (u : U),
      (u = ℓ (n + 2) ∨ ∃ z' ∈ hang (n + 2), inHalf hTree (ℓ (n + 2)) z' u) → U :=
    fun n u hu =>
      if hcond : u = ℓ (n + 2) then ℓ n
      else
        let hex := hu.resolve_left hcond
        let z' : hang (n + 2) := ⟨hex.choose, hex.choose_spec.1⟩
        let z : hang n := (hangEquiv n).symm z'
        have hz' : hangEquiv n z = z' := (hangEquiv n).apply_symm_apply z'
        ((isoH n z).symm ⟨u, hz'.symm ▸ hex.choose_spec.2⟩).1
  let tb : U → U := fun u =>
    have hmn : proj u - 2 + 2 = proj u := by omega
    tb_at (proj u - 2) u (hmn.symm ▸ hproj_spec u)
  have htf_eq_of : ∀ (n : ℤ) (u : U) (hu : u = ℓ n ∨ ∃ z ∈ hang n, inHalf hTree (ℓ n) z u),
      tf u = tf_at n u hu := by
    intro n u hu
    suffices ∀ (m : ℤ) (_ : m = n) (hsp : u = ℓ m ∨ ∃ z ∈ hang m, inHalf hTree (ℓ m) z u),
        tf_at m u hsp = tf_at n u hu from this (proj u) (hproj_eq hu) (hproj_spec u)
    rintro _ rfl _
    rfl
  have htb_eq_of : ∀ (n : ℤ) (u : U)
      (hu : u = ℓ (n + 2) ∨ ∃ z' ∈ hang (n + 2), inHalf hTree (ℓ (n + 2)) z' u),
      tb u = tb_at n u hu := by
    intro n u hu
    have hpm : proj u = n + 2 := hproj_eq hu
    have hsub : proj u - 2 = n := by omega
    have hmn : proj u - 2 + 2 = proj u := by omega
    suffices ∀ (m : ℤ) (_ : m = n)
        (hsp : u = ℓ (m + 2) ∨ ∃ z' ∈ hang (m + 2), inHalf hTree (ℓ (m + 2)) z' u),
        tb_at m u hsp = tb_at n u hu from this (proj u - 2) hsub (hmn.symm ▸ hproj_spec u)
    rintro _ rfl _
    rfl
  have htf_line : ∀ n : ℤ, tf (ℓ n) = ℓ (n + 2) := by
    intro n
    rw [htf_eq_of n (ℓ n) (Or.inl rfl)]
    simp [tf_at]
  have htf_hang : ∀ (n : ℤ) (z : hang n) (u : U) (hu : inHalf hTree (ℓ n) z.1 u),
      tf u = (isoH n z ⟨u, hu⟩).1 := by
    intro n z u hu
    have hne : u ≠ ℓ n := fun h => not_inHalf_base hTree (h ▸ hu)
    rw [htf_eq_of n u (Or.inr ⟨z.1, z.2, hu⟩)]
    dsimp only [tf_at]
    rw [dif_neg hne]
    set hex := (Or.inr ⟨z.1, z.2, hu⟩ : u = ℓ n ∨ ∃ z0 ∈ hang n, inHalf hTree (ℓ n) z0 u).resolve_left hne
    have hz_eq : (⟨hex.choose, hex.choose_spec.1⟩ : hang n) = z := by
      apply Subtype.ext
      by_contra hzne
      exact inHalf_disjoint_branches hTree z.2.1 hex.choose_spec.1.1 (Ne.symm hzne) hu hex.choose_spec.2
    suffices ∀ (z1 : hang n) (h1 : inHalf hTree (ℓ n) z1.1 u),
        z1 = z → (isoH n z1 ⟨u, h1⟩).1 = (isoH n z ⟨u, hu⟩).1 from
      this ⟨hex.choose, hex.choose_spec.1⟩ hex.choose_spec.2 hz_eq
    rintro _ _ rfl
    rfl
  have htb_line : ∀ n : ℤ, tb (ℓ (n + 2)) = ℓ n := by
    intro n
    rw [htb_eq_of n (ℓ (n + 2)) (Or.inl rfl)]
    simp [tb_at]
  have htb_hang : ∀ (n : ℤ) (z : hang n) (u : U)
      (hu : inHalf hTree (ℓ (n + 2)) (hangEquiv n z).1 u),
      tb u = ((isoH n z).symm ⟨u, hu⟩).1 := by
    intro n z u hu
    have hne : u ≠ ℓ (n + 2) := fun h => not_inHalf_base hTree (h ▸ hu)
    rw [htb_eq_of n u (Or.inr ⟨(hangEquiv n z).1, (hangEquiv n z).2, hu⟩)]
    dsimp only [tb_at]
    rw [dif_neg hne]
    set hex := (Or.inr ⟨(hangEquiv n z).1, (hangEquiv n z).2, hu⟩ :
      u = ℓ (n + 2) ∨ ∃ z' ∈ hang (n + 2), inHalf hTree (ℓ (n + 2)) z' u).resolve_left hne
    have hz'_eq : (⟨hex.choose, hex.choose_spec.1⟩ : hang (n + 2)) = hangEquiv n z := by
      apply Subtype.ext
      by_contra hzne
      exact inHalf_disjoint_branches hTree (hangEquiv n z).2.1 hex.choose_spec.1.1
        (Ne.symm hzne) hu hex.choose_spec.2
    have hz_eq : (hangEquiv n).symm ⟨hex.choose, hex.choose_spec.1⟩ = z := by
      rw [hz'_eq, (hangEquiv n).symm_apply_apply]
    suffices ∀ (z1 : hang n) (h1 : inHalf hTree (ℓ (n + 2)) (hangEquiv n z1).1 u),
        z1 = z → ((isoH n z1).symm ⟨u, h1⟩).1 = ((isoH n z).symm ⟨u, hu⟩).1 from
      this ((hangEquiv n).symm ⟨hex.choose, hex.choose_spec.1⟩) _ hz_eq
    rintro _ _ rfl
    rfl
  have htf_tb : ∀ u, tf (tb u) = u := by
    intro u
    rcases hproj_spec u with hu | ⟨z', hz', hzu⟩
    · set m := proj u
      have hm : m = (m - 2) + 2 := by omega
      rw [hu, hm, htb_line (m - 2), htf_line (m - 2)]
    · set m := proj u
      have hm : m = (m - 2) + 2 := by omega
      have hex' : ∃ w' ∈ hang ((m - 2) + 2), inHalf hTree (ℓ ((m - 2) + 2)) w' u := by
        rw [← hm]; exact ⟨z', hz', hzu⟩
      rcases hex' with ⟨w', hw', hwu⟩
      let z : hang (m - 2) := (hangEquiv (m - 2)).symm ⟨w', hw'⟩
      have hzw' : hangEquiv (m - 2) z = ⟨w', hw'⟩ := (hangEquiv (m - 2)).apply_symm_apply ⟨w', hw'⟩
      have hzu' : inHalf hTree (ℓ ((m - 2) + 2)) (hangEquiv (m - 2) z).1 u := by
        rw [hzw']; exact hwu
      rw [htb_hang (m - 2) z u hzu']
      rw [htf_hang (m - 2) z _ ((isoH (m - 2) z).symm ⟨u, hzu'⟩).2]
      exact congrArg Subtype.val ((isoH (m - 2) z).apply_symm_apply ⟨u, hzu'⟩)
  have htb_tf : ∀ u, tb (tf u) = u := by
    intro u
    rcases hproj_spec u with hu | ⟨z, hz, hzu⟩
    · conv_lhs => rw [hu]
      rw [htf_line (proj u), htb_line (proj u), ← hu]
    · rw [htf_hang (proj u) ⟨z, hz⟩ u hzu]
      rw [htb_hang (proj u) ⟨z, hz⟩ _ (isoH (proj u) ⟨z, hz⟩ ⟨u, hzu⟩).2]
      exact congrArg Subtype.val ((isoH (proj u) ⟨z, hz⟩).symm_apply_apply ⟨u, hzu⟩)
  let t : Perm U := ⟨tf, tb, htb_tf, htf_tb⟩
  have hproj_t : ∀ u, proj (t u) = proj u + 2 := by
    intro u
    rcases hproj_spec u with hu | ⟨z, hz, hzu⟩
    · change proj (tf u) = proj u + 2
      conv_lhs => rw [hu]
      rw [htf_line (proj u), hproj_line]
    · change proj (tf u) = proj u + 2
      rw [htf_hang (proj u) ⟨z, hz⟩ u hzu]
      exact hproj_hang (proj u + 2) (hangEquiv (proj u) ⟨z, hz⟩) _
        (isoH (proj u) ⟨z, hz⟩ ⟨u, hzu⟩).2
  have ht_adj_fwd : ∀ u x, L.Adj u x → L.Adj (t u) (t x) := by
    intro u x hux
    change L.Adj (tf u) (tf x)
    rcases hproj_spec u with hu | ⟨zu, hzu_hang, hzu⟩
    · rcases hproj_spec x with hx | ⟨zx, hzx_hang, hzx⟩
      · -- Both on the line ℓ
        rw [hu, hx, htf_line, htf_line]
        rw [hu, hx] at hux
        have hd1 : tdist hTree (ℓ (proj u)) (ℓ (proj x)) = 1 := tdist_adj hTree hux
        -- Two adjacent vertices on ℓ must differ by ±1 in index
        have hdiff : proj x = proj u + 1 ∨ proj u = proj x + 1 := by
          by_contra hno
          push Not at hno
          have hne : proj u ≠ proj x := fun h => hux.ne (congrArg ℓ h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hge2 : proj u + 2 ≤ proj x := by omega
            obtain ⟨m, hm⟩ : ∃ m : ℕ, proj x = proj u + 1 + ((m + 1 : ℕ) : ℤ) := by
              refine ⟨(proj x - proj u - 2).toNat, ?_⟩
              have htn : ((proj x - proj u - 2).toNat : ℤ) = proj x - proj u - 2 :=
                Int.toNat_of_nonneg (by omega)
              omega
            have hin1 := hℓ_inHalf_right (proj u) (m + 1)
            rw [← hm] at hin1
            have hd_ge := tdist_of_inHalf hTree (hℓ_adj (proj u)) hin1
            have hneq_mid : ℓ (proj u + 1) ≠ ℓ (proj x) := fun h => by have := hℓ_inj h; omega
            have hd_pos : 0 < tdist hTree (ℓ (proj u + 1)) (ℓ (proj x)) := by
              by_contra h0
              have := (tdist_eq_zero hTree).mp (Nat.eq_zero_of_not_pos h0)
              exact hneq_mid this
            omega
          · have hge2 : proj x + 2 ≤ proj u := by omega
            obtain ⟨m, hm⟩ : ∃ m : ℕ, proj u = proj x + 1 + ((m + 1 : ℕ) : ℤ) := by
              refine ⟨(proj u - proj x - 2).toNat, ?_⟩
              have htn : ((proj u - proj x - 2).toNat : ℤ) = proj u - proj x - 2 :=
                Int.toNat_of_nonneg (by omega)
              omega
            have hin1 := hℓ_inHalf_right (proj x) (m + 1)
            rw [← hm] at hin1
            have hd_ge := tdist_of_inHalf hTree (hℓ_adj (proj x)) hin1
            have hneq_mid : ℓ (proj x + 1) ≠ ℓ (proj u) := fun h => by have := hℓ_inj h; omega
            have hd_pos : 0 < tdist hTree (ℓ (proj x + 1)) (ℓ (proj u)) := by
              by_contra h0
              have := (tdist_eq_zero hTree).mp (Nat.eq_zero_of_not_pos h0)
              exact hneq_mid this
            rw [tdist_symm hTree (ℓ (proj x))] at hd_ge
            omega
        rcases hdiff with h1 | h2
        · rw [h1, show proj u + 1 + 2 = (proj u + 2) + 1 by omega]
          exact hℓ_adj (proj u + 2)
        · rw [h2, show proj x + 1 + 2 = (proj x + 2) + 1 by omega]
          exact (hℓ_adj (proj x + 2)).symm
      · -- u on line, x in hanging half-tree
        have hu_not : ¬ inHalf hTree (ℓ (proj x)) zx u := by
          intro hin
          have hp := hproj_hang (proj x) ⟨zx, hzx_hang⟩ u hin
          rw [hu, hp] at hin
          exact not_inHalf_base hTree hin
        obtain ⟨hx_eq, hu_eq⟩ := inHalf_boundary hTree hzx_hang.1 hux.symm hzx hu_not
        have hpx : proj u = proj x := hℓ_inj (hu.symm.trans hu_eq)
        rw [hu, hpx, htf_line, htf_hang (proj x) ⟨zx, hzx_hang⟩ x hzx]
        have hroot : (isoH (proj x) ⟨zx, hzx_hang⟩ ⟨x, hzx⟩).1 = (hangEquiv (proj x) ⟨zx, hzx_hang⟩).1 := by
          have := hisoH_root (proj x) ⟨zx, hzx_hang⟩
          subst hx_eq
          exact congrArg Subtype.val this
        rw [hroot]
        exact (hangEquiv (proj x) ⟨zx, hzx_hang⟩).2.1
    · -- u in hanging half-tree
      by_cases hx_same : inHalf hTree (ℓ (proj u)) zu x
      · rw [htf_hang (proj u) ⟨zu, hzu_hang⟩ u hzu, htf_hang (proj u) ⟨zu, hzu_hang⟩ x hx_same]
        exact (hisoH_adj (proj u) ⟨zu, hzu_hang⟩ ⟨u, hzu⟩ ⟨x, hx_same⟩).mp hux
      · obtain ⟨hu_eq, hx_eq⟩ := inHalf_boundary hTree hzu_hang.1 hux hzu hx_same
        rw [hx_eq, htf_line, htf_hang (proj u) ⟨zu, hzu_hang⟩ u hzu]
        have hroot : (isoH (proj u) ⟨zu, hzu_hang⟩ ⟨u, hzu⟩).1 = (hangEquiv (proj u) ⟨zu, hzu_hang⟩).1 := by
          have := hisoH_root (proj u) ⟨zu, hzu_hang⟩
          subst hu_eq
          exact congrArg Subtype.val this
        rw [hroot]
        exact (hangEquiv (proj u) ⟨zu, hzu_hang⟩).2.1.symm
  have ht_adj_bwd : ∀ u x, L.Adj (t u) (t x) → L.Adj u x := by
    -- Symmetrically, tb preserves adjacency? Even easier: apply the exact same check to t⁻¹?
    -- Wait: check L.Adj (t u) (t x) → L.Adj u x by case split on fibers of t u and t x!
    intro u x htx
    by_contra hno
    -- Wait: every vertex u has k neighbors, and t maps N(u) injectively into N(t u) which ALSO has k neighbors!
    -- So t maps N(u) BIJECTIVELY onto N(t u)!!
    have hfin_u : (L.neighborSet u).Finite := (hdeg u).1
    have hfin_tu : (L.neighborSet (t u)).Finite := (hdeg (t u)).1
    let fN : L.neighborSet u → L.neighborSet (t u) := fun y => ⟨t y.1, ht_adj_fwd u y.1 y.2⟩
    have hfN_inj : Injective fN := fun a b hab => Subtype.ext (t.injective (congrArg Subtype.val hab))
    have _ : Fintype (L.neighborSet u) := hfin_u.fintype
    have _ : Fintype (L.neighborSet (t u)) := hfin_tu.fintype
    have hcard_eq : Fintype.card (L.neighborSet u) = Fintype.card (L.neighborSet (t u)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, (hdeg u).2, (hdeg (t u)).2]
    have hfN_surj : Surjective fN := (Fintype.bijective_iff_injective_and_card fN).mpr ⟨hfN_inj, hcard_eq⟩ |>.2
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := hfN_surj ⟨t x, htx⟩
    have hyx : y = x := t.injective (congrArg Subtype.val hy_eq)
    exact hno (hyx ▸ hy)
  have ht_adj : ∀ u x, L.Adj u x ↔ L.Adj (t u) (t x) := fun u x =>
    ⟨ht_adj_fwd u x, ht_adj_bwd u x⟩
  have ht_col : ∀ u, d (t u) = d u := by
    apply color_preserve_of_adj_and_one hTree hd ht_adj (v0 := ℓ 0)
    change d (tf (ℓ 0)) = d (ℓ 0)
    rw [htf_line 0]
    change d (ℓ 2) = d (ℓ 0)
    have h1 : d (ℓ 0) ≠ d (ℓ 1) := hd (ℓ 0) (ℓ 1) (hℓ_adj 0)
    have h2 : d (ℓ 1) ≠ d (ℓ 2) := hd (ℓ 1) (ℓ 2) (hℓ_adj 1)
    revert h1 h2
    cases d (ℓ 0) <;> cases d (ℓ 1) <;> cases d (ℓ 2) <;> decide
  have hproj_vw : ∀ u, inHalf hTree v w u → proj u = 0 := by
    intro u hu
    have hw_hang : w ∈ hang 0 := by
      have hℓ0 : ℓ 0 = v := rfl
      have hℓ1 : ℓ (0 + 1) = a := rfl
      have hℓm1 : ℓ (0 - 1) = b := rfl
      exact ⟨hℓ0.symm ▸ hvw, hℓm1.symm ▸ hbw.symm, hℓ1.symm ▸ haw.symm⟩
    exact hproj_hang 0 ⟨w, hw_hang⟩ u hu
  have hproj_v : proj v = 0 := by
    change proj (ℓ 0) = 0
    exact hproj_line 0
  exact ⟨t, proj, ht_adj, ht_col, hproj_v, hproj_vw, hproj_t⟩

end TreeAut

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H2

open Function Equiv Subgroup OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro U L d k hTree hd hk hdeg A hA
  have hA_adj : ∀ α : A, ∀ u v, L.Adj u v ↔ L.Adj (α.1 u) (α.1 v) := fun α => (hA α.1).mp α.2 |>.1
  have hA_col : ∀ α : A, ∀ u, d (α.1 u) = d u := fun α => (hA α.1).mp α.2 |>.2
  have hmkA : ∀ α : Perm U, (∀ u v, L.Adj u v ↔ L.Adj (α u) (α v)) → (∀ u, d (α u) = d u) → α ∈ A :=
    fun α h1 h2 => (hA α).mpr ⟨h1, h2⟩
  have hperm_inv : ∀ (p : Perm U) (z : U), p (p⁻¹ z) = z := fun p z => p.apply_symm_apply z
  have hinv_perm : ∀ (p : Perm U) (z : U), p⁻¹ (p z) = z := fun p z => p.symm_apply_apply z
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Every finite-index subgroup K ≤ A equals ⊤ (Tits swindle)
    intro K hK
    have _ : K.FiniteIndex := hK
    let M : Subgroup A := K.normalCore
    have hM_norm : M.Normal := Subgroup.normalCore_normal K
    have _ : M.FiniteIndex := Subgroup.finiteIndex_normalCore K
    let Q := A ⧸ M
    have _ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype Q := Fintype.ofFinite Q
    let q : A →* Q := QuotientGroup.mk' M
    let m : ℕ := Nat.card Q
    have hm_pos : 0 < m := Nat.card_pos
    have hpow_one : ∀ x : Q, x ^ m = 1 := fun x => by
      rw [show m = Fintype.card Q from Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    suffices hq_triv : ∀ g : A, q g = 1 by
      rw [eq_top_iff]
      intro g _
      have hgM : g ∈ M := (QuotientGroup.eq_one_iff g).mp (hq_triv g)
      exact Subgroup.normalCore_le K hgM
    -- Step 1: Every h ∈ A supported on a half-tree inHalf v w lies in ker q
    have hhalf_ker : ∀ {v w : U} (hvw : L.Adj v w) (h : A),
        (∀ u, ¬ inHalf hTree v w u → h.1 u = u) → q h = 1 := by
      intro v w hvw h hsupp
      obtain ⟨t, proj, ht_adj, ht_col, hproj_v, hproj_vw, hproj_t⟩ :=
        exists_geodesic_shift hTree hd hdeg hk hvw
      let tA : A := ⟨t, hmkA t ht_adj ht_col⟩
      let sA : A := tA ^ m
      have hqs : q sA = 1 := by
        simp [sA, map_pow, hpow_one]
      have hproj_tzpow : ∀ (r : ℤ) (u : U), proj ((t ^ r) u) = proj u + 2 * r := by
        intro r
        induction r using Int.induction_on with
        | zero => intro u; simp
        | succ n ih =>
          intro u
          rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hproj_t, ih]
          ring
        | pred n ih =>
          intro u
          have hinv : ∀ z, proj (t⁻¹ z) = proj z - 2 := fun z => by
            have := hproj_t (t⁻¹ z)
            rw [hperm_inv t z] at this
            omega
          rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih]
          ring
      have hs_val : sA.1 = t ^ (m : ℤ) := by
        change (tA ^ m).1 = t ^ (m : ℤ)
        simp [tA, zpow_natCast]
      have hproj_szpow : ∀ (j : ℤ) (u : U), proj ((sA.1 ^ j) u) = proj u + 2 * (m : ℤ) * j := by
        intro j u
        rw [hs_val, ← zpow_mul, hproj_tzpow]
        ring
      -- For u : U, check whether u ∈ C_j for some j : ℕ (unique j since proj u = 2*m*j)
      let inC : ℕ → U → Prop := fun j u => inHalf hTree v w ((sA.1 ^ (-(j : ℤ))) u)
      have hinC_proj : ∀ (j : ℕ) (u : U), inC j u → proj u = 2 * (m : ℤ) * (j : ℤ) := by
        intro j u hj
        have h0 := hproj_vw _ hj
        have h1 := hproj_szpow (-(j : ℤ)) u
        linarith
      have hinC_uniq : ∀ {j1 j2 : ℕ} {u : U}, inC j1 u → inC j2 u → j1 = j2 := by
        intro j1 j2 u h1 h2
        have hp1 := hinC_proj j1 u h1
        have hp2 := hinC_proj j2 u h2
        have h2m : (0 : ℤ) < 2 * (m : ℤ) := by omega
        have hj : (j1 : ℤ) = (j2 : ℤ) := mul_left_cancel₀ (ne_of_gt h2m) (hp1.symm.trans hp2)
        exact Int.ofNat.inj hj
      have hh_pres : ∀ u, inHalf hTree v w u → inHalf hTree v w (h.1 u) := by
        intro u hu
        by_contra hnot
        -- h fixes v and w (since h fixes v and maps neighbors of v; if h w ≠ w then h w ∉ inHalf? Wait!)
        -- Wait: h fixes every u ∉ inHalf v w, so h fixes v AND every neighbor z ≠ w of v!
        -- Since h is a bijection on N(v), h MUST fix w!
        -- And h maps paths from w to u without hitting v to paths from h w = w to h u without hitting h v = v!
        have hv_fix : h.1 v = v := hsupp v (not_inHalf_base hTree)
        have hw_fix : h.1 w = w := by
          by_contra hne
          have hhw_adj : L.Adj v (h.1 w) := by rw [← hv_fix]; exact (hA_adj h v w).mp hvw
          have hhw_out : ¬ inHalf hTree v w (h.1 w) := by
            intro hin
            have h1 := tdist_of_inHalf hTree hvw hin
            have h2 := tdist_adj hTree hhw_adj
            have h0 : tdist hTree w (h.1 w) = 0 := by omega
            exact hne ((tdist_eq_zero hTree).mp h0).symm
          have hfix2 := hsupp (h.1 w) hhw_out
          exact hne (h.1.injective hfix2)
        have hwalk_stay : ∀ {b : U} (p : L.Walk w b), v ∉ p.support → inHalf hTree v w (h.1 b) := by
          intro b p
          -- Use reverse induction (SimpleGraph.Walk.rec on p from w):
          -- Better: prove for ALL a b (p : Walk a b), inHalf v w (h a) → v ∉ p.support → inHalf v w (h b)!
          have hgen : ∀ {a b : U} (q : L.Walk a b),
              inHalf hTree v w (h.1 a) → v ∉ q.support → inHalf hTree v w (h.1 b) := by
            intro a b q
            induction q with
            | nil => intro ha _; exact ha
            | @cons x y c hxy q' ih =>
              intro hx hvq
              have hvy : y ≠ v := by
                intro rfl
                exact hvq (by simp [SimpleGraph.Walk.support_cons])
              have hhy : h.1 y ≠ v := fun heq => hvy (h.1.injective (heq.trans hv_fix.symm))
              have hxy' : L.Adj (h.1 x) (h.1 y) := (hA_adj h x y).mp hxy
              have hy_in : inHalf hTree v w (h.1 y) := by
                by_contra hynot
                obtain ⟨_, hbad⟩ := inHalf_boundary hTree hvw hxy' hx hynot
                exact hhy hbad
              have hvq' : v ∉ q'.support := fun hm => hvq (by simp [SimpleGraph.Walk.support_cons, hm])
              exact ih hy_in hvq'
          intro hv_not
          exact hgen p (by rw [hw_fix]; exact inHalf_self hTree hvw) hv_not
        exact hnot (hwalk_stay (tpath hTree w u) hu)
      have hh_inv_pres : ∀ u, inHalf hTree v w u → inHalf hTree v w (h.1⁻¹ u) := by
        intro u hu
        by_contra hnot
        have hfix := hsupp (h.1⁻¹ u) hnot
        rw [hperm_inv h.1 u] at hfix
        exact hnot (hfix ▸ hu)
      have hh_root : h.1 w = w ∧ h.1 v = v := by
        have hv_fix : h.1 v = v := hsupp v (not_inHalf_base hTree)
        refine ⟨?_, hv_fix⟩
        by_contra hne
        have hhw_adj : L.Adj v (h.1 w) := by rw [← hv_fix]; exact (hA_adj h v w).mp hvw
        have hhw_out : ¬ inHalf hTree v w (h.1 w) := by
          intro hin
          have h1 := tdist_of_inHalf hTree hvw hin
          have h2 := tdist_adj hTree hhw_adj
          have h0 : tdist hTree w (h.1 w) = 0 := by omega
          exact hne ((tdist_eq_zero hTree).mp h0).symm
        exact hne (h.1.injective (hsupp (h.1 w) hhw_out))
      -- Define xf and xb on U
      let xf : U → U := fun u =>
        if hex : ∃ j : ℕ, inC j u then
          let j := hex.choose
          (sA.1 ^ (j : ℤ)) (h.1 ((sA.1 ^ (-(j : ℤ))) u))
        else u
      let xb : U → U := fun u =>
        if hex : ∃ j : ℕ, inC j u then
          let j := hex.choose
          (sA.1 ^ (j : ℤ)) (h.1⁻¹ ((sA.1 ^ (-(j : ℤ))) u))
        else u
      have hxf_in : ∀ (j : ℕ) (u : U), inC j u →
          xf u = (sA.1 ^ (j : ℤ)) (h.1 ((sA.1 ^ (-(j : ℤ))) u)) := by
        intro j u hj
        have hex : ∃ j' : ℕ, inC j' u := ⟨j, hj⟩
        simp only [xf, hex, ↓reduceDIte]
        rw [hinC_uniq hex.choose_spec hj]
      have hxb_in : ∀ (j : ℕ) (u : U), inC j u →
          xb u = (sA.1 ^ (j : ℤ)) (h.1⁻¹ ((sA.1 ^ (-(j : ℤ))) u)) := by
        intro j u hj
        have hex : ∃ j' : ℕ, inC j' u := ⟨j, hj⟩
        simp only [xb, hex, ↓reduceDIte]
        rw [hinC_uniq hex.choose_spec hj]
      have hxf_out : ∀ u, (∀ j : ℕ, ¬ inC j u) → xf u = u := by
        intro u hout
        have hnot : ¬ ∃ j : ℕ, inC j u := fun ⟨j, hj⟩ => hout j hj
        simp [xf, hnot]
      have hxb_out : ∀ u, (∀ j : ℕ, ¬ inC j u) → xb u = u := by
        intro u hout
        have hnot : ¬ ∃ j : ℕ, inC j u := fun ⟨j, hj⟩ => hout j hj
        simp [xb, hnot]
      have hxf_pres_inC : ∀ (j : ℕ) (u : U), inC j u → inC j (xf u) := by
        intro j u hj
        rw [hxf_in j u hj]
        change inHalf hTree v w ((sA.1 ^ (-(j : ℤ))) ((sA.1 ^ (j : ℤ)) (h.1 ((sA.1 ^ (-(j : ℤ))) u))))
        rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
        exact hh_pres _ hj
      have hxb_pres_inC : ∀ (j : ℕ) (u : U), inC j u → inC j (xb u) := by
        intro j u hj
        rw [hxb_in j u hj]
        change inHalf hTree v w ((sA.1 ^ (-(j : ℤ))) ((sA.1 ^ (j : ℤ)) (h.1⁻¹ ((sA.1 ^ (-(j : ℤ))) u))))
        rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
        exact hh_inv_pres _ hj
      have hxb_xf : ∀ u, xb (xf u) = u := by
        intro u
        by_cases hex : ∃ j : ℕ, inC j u
        · rcases hex with ⟨j, hj⟩
          rw [hxb_in j (xf u) (hxf_pres_inC j u hj), hxf_in j u hj]
          rw [← Perm.mul_apply (sA.1 ^ (-(j : ℤ))) (sA.1 ^ (j : ℤ)), ← zpow_add, neg_add_cancel,
            zpow_zero, Perm.one_apply, hinv_perm h.1,
            ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
        · push Not at hex
          rw [hxf_out u hex, hxb_out u hex]
      have hxf_xb : ∀ u, xf (xb u) = u := by
        intro u
        by_cases hex : ∃ j : ℕ, inC j u
        · rcases hex with ⟨j, hj⟩
          rw [hxf_in j (xb u) (hxb_pres_inC j u hj), hxb_in j u hj]
          rw [← Perm.mul_apply (sA.1 ^ (-(j : ℤ))) (sA.1 ^ (j : ℤ)), ← zpow_add, neg_add_cancel,
            zpow_zero, Perm.one_apply, hperm_inv h.1,
            ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
        · push Not at hex
          rw [hxb_out u hex, hxf_out u hex]
      let xP : Perm U := ⟨xf, xb, hxb_xf, hxf_xb⟩
      have hszpow_adj : ∀ (r : ℤ) (a b : U), L.Adj a b ↔ L.Adj ((sA.1 ^ r) a) ((sA.1 ^ r) b) := by
        intro r a b
        have hr : sA ^ r ∈ (⊤ : Subgroup A) := trivial
        have := hA_adj (sA ^ r) a b
        simpa [Subgroup.coe_zpow] using this
      have hx_adj_fwd : ∀ a b, L.Adj a b → L.Adj (xf a) (xf b) := by
        intro a b hab
        by_cases ha : ∃ j : ℕ, inC j a
        · rcases ha with ⟨j, hja⟩
          by_cases hjb : inC j b
          · rw [hxf_in j a hja, hxf_in j b hjb]
            rw [← hszpow_adj (j : ℤ), ← hA_adj h, ← hszpow_adj (-(j : ℤ))]
            exact hab
          · -- Boundary of C_j: pull back by s^{-j}
            have hab' : L.Adj ((sA.1 ^ (-(j : ℤ))) a) ((sA.1 ^ (-(j : ℤ))) b) :=
              (hszpow_adj (-(j : ℤ)) a b).mp hab
            obtain ⟨ha_w, hb_v⟩ := inHalf_boundary hTree hvw hab' hja hjb
            have hxf_a : xf a = a := by
              rw [hxf_in j a hja, ha_w, hh_root.1, ← ha_w,
                ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
            have hxb_out_b : ∀ j' : ℕ, ¬ inC j' b := by
              intro j' hj'
              have hpb := hinC_proj j' b hj'
              have hpb2 : proj b = 2 * (m : ℤ) * (j : ℤ) := by
                have h1 := hproj_szpow (-(j : ℤ)) b
                rw [hb_v, hproj_v] at h1
                linarith
              have h2m : (0 : ℤ) < 2 * (m : ℤ) := by omega
              have hjj' : (j' : ℤ) = (j : ℤ) := mul_left_cancel₀ (ne_of_gt h2m) (hpb.symm.trans hpb2)
              have hj_eq : j' = j := Int.ofNat.inj hjj'
              exact hjb (hj_eq ▸ hj')
            rw [hxf_a, hxf_out b hxb_out_b]
            exact hab
        · push Not at ha
          by_cases hb : ∃ j : ℕ, inC j b
          · rcases hb with ⟨j, hjb⟩
            have hab' : L.Adj ((sA.1 ^ (-(j : ℤ))) b) ((sA.1 ^ (-(j : ℤ))) a) :=
              (hszpow_adj (-(j : ℤ)) b a).mp hab.symm
            obtain ⟨hb_w, _⟩ := inHalf_boundary hTree hvw hab' hjb (ha j)
            have hxf_b : xf b = b := by
              rw [hxf_in j b hjb, hb_w, hh_root.1, ← hb_w,
                ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
            rw [hxf_out a ha, hxf_b]
            exact hab
          · push Not at hb
            rw [hxf_out a ha, hxf_out b hb]
            exact hab
      -- Check adj backward by symmetry (same argument for xb or finiteness of neighbors)
      have hx_adj : ∀ a b, L.Adj a b ↔ L.Adj (xP a) (xP b) := by
        intro a b
        refine ⟨hx_adj_fwd a b, fun h => ?_⟩
        by_contra hno
        have hfin_a : (L.neighborSet a).Finite := (hdeg a).1
        have hfin_xa : (L.neighborSet (xP a)).Finite := (hdeg (xP a)).1
        let fN : L.neighborSet a → L.neighborSet (xP a) := fun y => ⟨xP y.1, hx_adj_fwd a y.1 y.2⟩
        have hfN_inj : Injective fN := fun u1 u2 hu => Subtype.ext (xP.injective (congrArg Subtype.val hu))
        have _ : Fintype (L.neighborSet a) := hfin_a.fintype
        have _ : Fintype (L.neighborSet (xP a)) := hfin_xa.fintype
        have hcard_eq : Fintype.card (L.neighborSet a) = Fintype.card (L.neighborSet (xP a)) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, (hdeg a).2, (hdeg (xP a)).2]
        have hfN_surj := (Fintype.bijective_iff_injective_and_card fN).mpr ⟨hfN_inj, hcard_eq⟩ |>.2
        obtain ⟨⟨y, hy⟩, hy_eq⟩ := hfN_surj ⟨xP b, h⟩
        exact hno (xP.injective (congrArg Subtype.val hy_eq) ▸ hy)
      have hx_col : ∀ u, d (xP u) = d u := by
        intro u
        by_cases hex : ∃ j : ℕ, inC j u
        · rcases hex with ⟨j, hj⟩
          change d (xf u) = d u
          rw [hxf_in j u hj]
          have h1 : ∀ (r : ℤ) (z : U), d ((sA.1 ^ r) z) = d z := fun r z => by
            have := hA_col (sA ^ r) z
            simpa [Subgroup.coe_zpow] using this
          rw [h1, hA_col h, h1]
        · push Not at hex
          change d (xf u) = d u
          rw [hxf_out u hex]
      let xA : A := ⟨xP, hmkA xP hx_adj hx_col⟩
      -- Prove the swindle identity: xA * sA * xA⁻¹ * sA⁻¹ = h
      have hswindle : xA * sA * xA⁻¹ * sA⁻¹ = h := by
        apply Subtype.ext
        ext u
        change xf (sA.1 (xb (sA.1⁻¹ u))) = h.1 u
        have hs_inv : sA.1⁻¹ u = (sA.1 ^ (-1 : ℤ)) u := by simp
        have hs_pos : ∀ z, sA.1 z = (sA.1 ^ (1 : ℤ)) z := fun z => by simp
        by_cases h0 : inHalf hTree v w u
        · -- u ∈ C_0: s⁻¹ u is in C_{-1}, so ∉ ⋃_{j≥0} C_j
          have hnot_sinv : ∀ j : ℕ, ¬ inC j (sA.1⁻¹ u) := by
            intro j hj
            have hp1 := hinC_proj j (sA.1⁻¹ u) hj
            have hp2 : proj (sA.1⁻¹ u) = proj u + 2 * (m : ℤ) * (-1) := by
              rw [hs_inv]; exact hproj_szpow (-1) u
            have hp0 := hproj_vw u h0
            have hm_z : (1 : ℤ) ≤ (m : ℤ) := by omega
            have hj_z : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
            nlinarith
          rw [hxb_out (sA.1⁻¹ u) hnot_sinv, hperm_inv sA.1 u]
          have hj0 : inC 0 u := by
            change inHalf hTree v w ((sA.1 ^ (-(0 : ℤ))) u)
            simpa using h0
          rw [hxf_in 0 u hj0]
          simp
        · by_cases hex : ∃ j : ℕ, inC (j + 1) u
          · rcases hex with ⟨j, hj1⟩
            have hj_sinv : inC j (sA.1⁻¹ u) := by
              change inHalf hTree v w ((sA.1 ^ (-(j : ℤ))) (sA.1⁻¹ u))
              rw [hs_inv, ← Perm.mul_apply, ← zpow_add]
              have heq_exp : (-(j : ℤ)) + (-1) = -((j + 1 : ℕ) : ℤ) := by omega
              rw [heq_exp]
              exact hj1
            rw [hxb_in j (sA.1⁻¹ u) hj_sinv]
            have hstep : sA.1 ((sA.1 ^ (j : ℤ)) (h.1⁻¹ ((sA.1 ^ (-(j : ℤ))) (sA.1⁻¹ u)))) =
                (sA.1 ^ ((j + 1 : ℕ) : ℤ)) (h.1⁻¹ ((sA.1 ^ (-((j + 1 : ℕ) : ℤ))) u)) := by
              rw [hs_pos, ← Perm.mul_apply (sA.1 ^ (1 : ℤ)), ← zpow_add,
                hs_inv, ← Perm.mul_apply (sA.1 ^ (-(j : ℤ))), ← zpow_add]
              simp only [show (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega,
                show (-(j : ℤ)) + (-1) = -((j + 1 : ℕ) : ℤ) by omega]
            rw [hstep]
            have hin_j1 : inC (j + 1) ((sA.1 ^ ((j + 1 : ℕ) : ℤ))
                (h.1⁻¹ ((sA.1 ^ (-((j + 1 : ℕ) : ℤ))) u))) := by
              change inHalf hTree v w ((sA.1 ^ (-((j + 1 : ℕ) : ℤ)))
                ((sA.1 ^ ((j + 1 : ℕ) : ℤ)) (h.1⁻¹ ((sA.1 ^ (-((j + 1 : ℕ) : ℤ))) u))))
              rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
              exact hh_inv_pres _ hj1
            rw [hxf_in (j + 1) _ hin_j1]
            rw [← Perm.mul_apply (sA.1 ^ (-((j + 1 : ℕ) : ℤ))) (sA.1 ^ ((j + 1 : ℕ) : ℤ)),
              ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply, hperm_inv h.1,
              ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
            exact (hsupp u h0).symm
          · -- u ∉ ⋃_{j≥0} C_j and s⁻¹ u ∉ ⋃_{j≥0} C_j
            push Not at hex
            have hnot_sinv : ∀ j : ℕ, ¬ inC j (sA.1⁻¹ u) := by
              intro j hj
              apply hex j
              change inHalf hTree v w ((sA.1 ^ (-((j + 1 : ℕ) : ℤ))) u)
              rw [show (-((j + 1 : ℕ) : ℤ)) = (-(j : ℤ)) + (-1) by omega, zpow_add, Perm.mul_apply,
                ← hs_inv]
              exact hj
            have hnot_u : ∀ j : ℕ, ¬ inC j u := by
              intro j
              cases j with
              | zero =>
                intro hbad
                change inHalf hTree v w ((sA.1 ^ (-(0 : ℤ))) u) at hbad
                simp only [neg_zero, zpow_zero, Perm.one_apply] at hbad
                exact h0 hbad
              | succ j' => exact hex j'
            rw [hxb_out (sA.1⁻¹ u) hnot_sinv, hperm_inv sA.1 u, hxf_out u hnot_u]
            exact (hsupp u h0).symm
      rw [← hswindle]
      simp [map_mul, map_inv, hqs]
    -- Step 2: Every vertex stabilizer lies in ker q
    have hstab_ker : ∀ (v : U) (g : A), g.1 v = v → q g = 1 := by
      intro v g hgv
      have hswap_ker : ∀ {w1 w2 : U} (h1 : L.Adj v w1) (h2 : L.Adj v w2) (hne : w1 ≠ w2),
          ∃ τ : A, q τ = 1 ∧ τ.1 v = v ∧ τ.1 w1 = w2 ∧ τ.1 w2 = w1 ∧
            ∀ u, ¬ inHalf hTree v w1 u → ¬ inHalf hTree v w2 u → τ.1 u = u := by
        intro w1 w2 h1 h2 hne
        obtain ⟨α, hα_adj, hα_col, hαv, hα1, hα2, hαout⟩ :=
          exists_swapHalf hTree hd hdeg (by omega) h1 h2 hne
        let τ : A := ⟨α, hmkA α hα_adj hα_col⟩
        -- Pick a third neighbor w3 ∈ N(v) \ {w1, w2}
        have h3_ex : ∃ w3 : U, L.Adj v w3 ∧ w3 ≠ w1 ∧ w3 ≠ w2 := by
          have _ : Finite (L.neighborSet v) := (hdeg v).1.to_subtype
          by_contra hno
          push Not at hno
          have hsub : Set.range (Subtype.val : L.neighborSet v → U) ⊆ ({w1, w2} : Set U) := by
            rintro _ ⟨⟨z, hz⟩, rfl⟩
            by_cases hzw1 : z = w1
            · exact Or.inl hzw1
            · exact Or.inr (hno z hz hzw1)
          have hle : Nat.card (L.neighborSet v) ≤ Nat.card ({w1, w2} : Set U) := by
            rw [← Nat.card_range_of_injective Subtype.val_injective]
            exact Nat.card_mono (Set.toFinite _) hsub
          have hcard2 : Nat.card ({w1, w2} : Set U) ≤ 2 := by
            have hfin2 : ({w1, w2} : Set U) = (({w1, w2} : Finset U) : Set U) := by simp
            rw [hfin2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
            exact Finset.card_le_two
          have hkv := (hdeg v).2
          omega
        obtain ⟨w3, h3, h31, h32⟩ := h3_ex
        -- τ is supported on inHalf w3 v!
        have hτ_supp : ∀ u, ¬ inHalf hTree w3 v u → τ.1 u = u := by
          intro u hu
          rw [← inHalf_iff_not_inHalf_symm hTree h3] at hu
          exact hαout u
            (inHalf_disjoint_branches hTree h3 h1 h31 hu)
            (inHalf_disjoint_branches hTree h3 h2 h32 hu)
        exact ⟨τ, hhalf_ker h3.symm τ hτ_supp, hαv, hα1, hα2, hαout⟩
      -- Reduce g to fixing all neighbors of v by multiplying by swaps in ker q
      have hfin_nv : (L.neighborSet v).Finite := (hdeg v).1
      let nvFin : Finset U := hfin_nv.toFinset
      have hmem_nv : ∀ w, w ∈ nvFin ↔ L.Adj v w := fun w => by simp [nvFin]
      have hfix_all_nv : ∀ (S : Finset U), S ⊆ nvFin →
          ∀ g0 : A, g0.1 v = v → (∀ w ∈ nvFin, w ∉ S → g0.1 w = w) →
          ∃ g1 : A, q g1 = q g0 ∧ g1.1 v = v ∧ ∀ w ∈ nvFin, g1.1 w = w := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _ g0 hg0v hfix
          exact ⟨g0, rfl, hg0v, fun w hw => hfix w hw (by simp)⟩
        | @insert a S' ha ih =>
          intro hsub g0 hg0v hfix
          have ha_adj : L.Adj v a := (hmem_nv a).mp (hsub (Finset.mem_insert_self a S'))
          have hS'_sub : S' ⊆ nvFin := Finset.Subset.trans (Finset.subset_insert a S') hsub
          by_cases hga : g0.1 a = a
          · exact ih hS'_sub g0 hg0v (fun w hw hnot => by
              by_cases hwa : w = a
              · exact hwa ▸ hga
              · exact hfix w hw (by simp [hwa, hnot]))
          · have hga_adj : L.Adj v (g0.1 a) := by
              rw [← hg0v]; exact (hA_adj g0 v a).mp ha_adj
            obtain ⟨τ, hqτ, hτv, hτ1, hτ2, hτout⟩ := hswap_ker ha_adj hga_adj (Ne.symm hga)
            have hτ_fix_other : ∀ w, L.Adj v w → w ≠ a → w ≠ g0.1 a → τ.1 w = w := by
              intro w hw hwa hwga
              exact hτout w
                (inHalf_disjoint_branches hTree hw ha_adj hwa (inHalf_self hTree hw))
                (inHalf_disjoint_branches hTree hw hga_adj hwga (inHalf_self hTree hw))
            let g' : A := τ * g0
            have hqg' : q g' = q g0 := by simp [g', map_mul, hqτ]
            have hg'v : g'.1 v = v := by simp [g', hg0v, hτv]
            have hg'a : g'.1 a = a := by simp [g', hτ2]
            have hfix' : ∀ w ∈ nvFin, w ∉ S' → g'.1 w = w := by
              intro w hw hnot
              by_cases hwa : w = a
              · exact hwa ▸ hg'a
              · have hgw : g0.1 w = w := hfix w hw (by simp [hwa, hnot])
                have hwga : w ≠ g0.1 a := fun heq => hwa (g0.1.injective (hgw.trans heq))
                change τ.1 (g0.1 w) = w
                rw [hgw]
                exact hτ_fix_other w ((hmem_nv w).mp hw) hwa hwga
            obtain ⟨g1, hqg1, hg1v, hg1fix⟩ := ih hS'_sub g' hg'v hfix'
            exact ⟨g1, hqg1.trans hqg', hg1v, hg1fix⟩
      obtain ⟨g1, hqg1, hg1v, hg1fix⟩ :=
        hfix_all_nv nvFin (Finset.Subset.refl _) g hgv (fun _ h1 h2 => False.elim (h2 h1))
      -- Now g1 fixes v and every neighbor w of v, so g1 is a finite product of half-tree automorphisms!
      have hg1_pres_half : ∀ w, L.Adj v w → ∀ u, inHalf hTree v w u → inHalf hTree v w (g1.1 u) := by
        intro w hvw u hu
        have hgen : ∀ {a b : U} (p : L.Walk a b),
            inHalf hTree v w (g1.1 a) → v ∉ p.support → inHalf hTree v w (g1.1 b) := by
          intro a b p
          induction p with
          | nil => intro ha _; exact ha
          | @cons x y c hxy q' ih =>
            intro hx hvp
            have hyv : y ≠ v := fun hyv =>
              hvp (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (hyv ▸ SimpleGraph.Walk.start_mem_support q'))
            have hgyv : g1.1 y ≠ v := fun heq => hyv (g1.1.injective (heq.trans hg1v.symm))
            have hy_in : inHalf hTree v w (g1.1 y) := by
              by_contra hynot
              obtain ⟨_, hbad⟩ := inHalf_boundary hTree hvw ((hA_adj g1 x y).mp hxy) hx hynot
              exact hgyv hbad
            exact ih hy_in (fun hm => hvp (by simp [SimpleGraph.Walk.support_cons, hm]))
        exact hgen (tpath hTree w u)
          (by rw [hg1fix w ((hmem_nv w).mpr hvw)]; exact inHalf_self hTree hvw) hu
      have hg1_inv_pres_half : ∀ w, L.Adj v w → ∀ u, inHalf hTree v w u → inHalf hTree v w (g1.1⁻¹ u) := by
        intro w hvw u hu
        have hgen : ∀ {a b : U} (p : L.Walk a b),
            inHalf hTree v w (g1.1⁻¹ a) → v ∉ p.support → inHalf hTree v w (g1.1⁻¹ b) := by
          intro a b p
          induction p with
          | nil => intro ha _; exact ha
          | @cons x y c hxy q' ih =>
            intro hx hvp
            have hyv : y ≠ v := fun hyv =>
              hvp (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (hyv ▸ SimpleGraph.Walk.start_mem_support q'))
            have hgv_inv : g1.1⁻¹ v = v := by conv_lhs => rw [← hg1v]; exact hinv_perm g1.1 v
            have hgyv : g1.1⁻¹ y ≠ v := fun heq => hyv (g1.1⁻¹.injective (heq.trans hgv_inv.symm))
            have hxy' : L.Adj (g1.1⁻¹ x) (g1.1⁻¹ y) := by
              have := hA_adj g1⁻¹ x y; exact this.mp hxy
            have hy_in : inHalf hTree v w (g1.1⁻¹ y) := by
              by_contra hynot
              obtain ⟨_, hbad⟩ := inHalf_boundary hTree hvw hxy' hx hynot
              exact hgyv hbad
            exact ih hy_in (fun hm => hvp (by simp [SimpleGraph.Walk.support_cons, hm]))
        have hgw_inv : g1.1⁻¹ w = w := by
          have := hg1fix w ((hmem_nv w).mpr hvw)
          conv_lhs => rw [← this]
          exact hinv_perm g1.1 w
        exact hgen (tpath hTree w u) (by rw [hgw_inv]; exact inHalf_self hTree hvw) hu
      -- For each w ∈ nvFin, define the restriction of g1 to inHalf v w
      have hrestrict : ∀ w, L.Adj v w → ∃ hw : A, q hw = 1 ∧
          (∀ u, inHalf hTree v w u → hw.1 u = g1.1 u) ∧
          (∀ u, ¬ inHalf hTree v w u → hw.1 u = u) := by
        intro w hvw
        let rf : U → U := fun u => if inHalf hTree v w u then g1.1 u else u
        let rb : U → U := fun u => if inHalf hTree v w u then g1.1⁻¹ u else u
        have hrb_rf : ∀ u, rb (rf u) = u := by
          intro u
          by_cases hu : inHalf hTree v w u
          · simp only [rf, rb, hu, hg1_pres_half w hvw u hu, ↓reduceIte]
            exact g1.1.symm_apply_apply u
          · simp [rf, rb, hu]
        have hrf_rb : ∀ u, rf (rb u) = u := by
          intro u
          by_cases hu : inHalf hTree v w u
          · simp only [rf, rb, hu, hg1_inv_pres_half w hvw u hu, ↓reduceIte]
            exact g1.1.apply_symm_apply u
          · simp [rf, rb, hu]
        let rP : Perm U := ⟨rf, rb, hrb_rf, hrf_rb⟩
        have hr_adj_fwd : ∀ a b, L.Adj a b → L.Adj (rf a) (rf b) := by
          intro a b hab
          by_cases ha : inHalf hTree v w a
          · by_cases hb : inHalf hTree v w b
            · simp only [rf, ha, hb, ↓reduceIte]
              exact (hA_adj g1 a b).mp hab
            · obtain ⟨haw, hbv⟩ := inHalf_boundary hTree hvw hab ha hb
              simp only [rf, ha, hb, ↓reduceIte]
              rw [haw, hbv, hg1fix w ((hmem_nv w).mpr hvw)]
              exact hvw.symm
          · by_cases hb : inHalf hTree v w b
            · obtain ⟨hbw, hav⟩ := inHalf_boundary hTree hvw hab.symm hb ha
              simp only [rf, ha, hb, ↓reduceIte]
              rw [hbw, hav, hg1fix w ((hmem_nv w).mpr hvw)]
              exact hvw
            · simp only [rf, ha, hb, ↓reduceIte]
              exact hab
        have hr_adj : ∀ a b, L.Adj a b ↔ L.Adj (rP a) (rP b) := by
          intro a b
          refine ⟨hr_adj_fwd a b, fun h => ?_⟩
          by_contra hno
          have hfin_a := (hdeg a).1
          have hfin_ra := (hdeg (rP a)).1
          let fN : L.neighborSet a → L.neighborSet (rP a) := fun y => ⟨rP y.1, hr_adj_fwd a y.1 y.2⟩
          have hfN_inj : Injective fN := fun u1 u2 hu => Subtype.ext (rP.injective (congrArg Subtype.val hu))
          have _ : Fintype (L.neighborSet a) := hfin_a.fintype
          have _ : Fintype (L.neighborSet (rP a)) := hfin_ra.fintype
          have hcard_eq : Fintype.card (L.neighborSet a) = Fintype.card (L.neighborSet (rP a)) := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, (hdeg a).2, (hdeg (rP a)).2]
          have hfN_surj := (Fintype.bijective_iff_injective_and_card fN).mpr ⟨hfN_inj, hcard_eq⟩ |>.2
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hfN_surj ⟨rP b, h⟩
          exact hno (rP.injective (congrArg Subtype.val hy_eq) ▸ hy)
        have hr_col : ∀ u, d (rP u) = d u := by
          intro u
          change d (rf u) = d u
          by_cases hu : inHalf hTree v w u
          · simp only [rf, hu, ↓reduceIte]; exact hA_col g1 u
          · simp only [rf, hu, ↓reduceIte]
        let hw : A := ⟨rP, hmkA rP hr_adj hr_col⟩
        refine ⟨hw, hhalf_ker hvw hw (fun u hu => by simp [hw, rP, rf, hu]),
          fun u hu => by simp [hw, rP, rf, hu], fun u hu => by simp [hw, rP, rf, hu]⟩
      -- Induct over Finset S ⊆ nvFin to kill g1 on all branches in S
      have hkill_branches : ∀ (S : Finset U), S ⊆ nvFin →
          ∃ p : A, q p = 1 ∧ p.1 v = v ∧
            (∀ w ∈ S, ∀ u, inHalf hTree v w u → p.1 u = g1.1 u) ∧
            (∀ w ∈ nvFin, w ∉ S → ∀ u, inHalf hTree v w u → p.1 u = u) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨1, map_one q, rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
            fun _ _ _ _ _ => rfl⟩
        | @insert w S' hw ih =>
          intro hsub
          have hw_adj : L.Adj v w := (hmem_nv w).mp (hsub (Finset.mem_insert_self w S'))
          obtain ⟨p, hqp, hpv, hp_in, hp_out⟩ :=
            ih (Finset.Subset.trans (Finset.subset_insert w S') hsub)
          obtain ⟨rwA, hqrw, hrw_in, hrw_out⟩ := hrestrict w hw_adj
          refine ⟨rwA * p, by simp [map_mul, hqrw, hqp], ?_, ?_, ?_⟩
          · change rwA.1 (p.1 v) = v
            rw [hpv, hrw_out v (not_inHalf_base hTree)]
          · intro w' hw' u hu
            rcases Finset.mem_insert.mp hw' with hw'w | hw'S
            · subst hw'w
              change rwA.1 (p.1 u) = g1.1 u
              rw [hp_out w' ((hmem_nv w').mpr hw_adj) hw u hu, hrw_in u hu]
            · have hw'ne : w' ≠ w := fun h => hw (h ▸ hw'S)
              have hw'_adj : L.Adj v w' := (hmem_nv w').mp (hsub (Finset.mem_insert_of_mem hw'S))
              change rwA.1 (p.1 u) = g1.1 u
              rw [hp_in w' hw'S u hu]
              exact hrw_out (g1.1 u)
                (inHalf_disjoint_branches hTree hw'_adj hw_adj hw'ne (hg1_pres_half w' hw'_adj u hu))
          · intro w' hw' hnot u hu
            have hw'ne : w' ≠ w := fun h => hnot (h ▸ Finset.mem_insert_self w S')
            have hw'notS : w' ∉ S' := fun h => hnot (Finset.mem_insert_of_mem h)
            have hw'_adj : L.Adj v w' := (hmem_nv w').mp hw'
            change rwA.1 (p.1 u) = u
            rw [hp_out w' hw' hw'notS u hu]
            exact hrw_out u (inHalf_disjoint_branches hTree hw'_adj hw_adj hw'ne hu)
      obtain ⟨p, hqp, hpv, hp_in, _⟩ := hkill_branches nvFin (Finset.Subset.refl _)
      have hp_eq : p = g1 := by
        apply Subtype.ext
        ext u
        by_cases huv : u = v
        · rw [huv, hpv, hg1v]
        · obtain ⟨w, hvw, huw⟩ := exists_unique_branch hTree huv
          exact hp_in w ((hmem_nv w).mpr hvw) u huw
      rw [← hqg1, ← hp_eq, hqp]
    -- Step 3: Every g ∈ A lies in ker q by induction on (tdist v0 (g v0)) / 2
    obtain ⟨v0⟩ := hTree.connected.nonempty
    have hgen_even : ∀ (r : ℕ) (g : A), tdist hTree v0 (g.1 v0) = 2 * r → q g = 1 := by
      intro r
      induction r with
      | zero =>
        intro g hg
        exact hstab_ker v0 g ((tdist_eq_zero hTree).mp hg).symm
      | succ r ih =>
        intro g hg
        have hstep2 : ∀ {y : U} (p : L.Walk v0 y), p.IsPath → p.length = 2 * (r + 1) →
            y = g.1 v0 → q g = 1 := by
          intro y p hp hplen hy
          cases p with
          | nil => simp at hplen
          | @cons _ v1 _ hv01 p1 =>
            cases p1 with
            | nil => simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hplen; omega
            | @cons _ v2 _ hv12 p2 =>
              have hne02 : v0 ≠ v2 := by
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro heq
                exact hnd.1 (Or.inr (heq ▸ SimpleGraph.Walk.start_mem_support p2))
              obtain ⟨α, hα_adj, hα_col, hα1, hα0, hα2, _⟩ :=
                exists_swapHalf hTree hd hdeg (by omega) hv01.symm hv12 hne02
              let τ : A := ⟨α, hmkA α hα_adj hα_col⟩
              have hqτ : q τ = 1 := hstab_ker v1 τ hα1
              have hp2_len : p2.length = 2 * r := by
                simp only [SimpleGraph.Walk.length_cons] at hplen
                omega
              let fHom : L →g L := ⟨τ.1, fun h => (hA_adj τ _ _).mp h⟩
              have hwalk_img : (p2.map fHom).IsPath := by
                apply SimpleGraph.Walk.IsPath.mk'
                rw [SimpleGraph.Walk.support_map]
                exact hp.of_cons.of_cons.support_nodup.map τ.1.injective
              have hdist_img : tdist hTree v0 ((τ * g).1 v0) = 2 * r := by
                have hend : fHom y = (τ * g).1 v0 := by change τ.1 y = τ.1 (g.1 v0); rw [hy]
                have hcopy := tpath_unique hTree ((p2.map fHom).copy hα2 hend)
                  (SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_copy]; exact hwalk_img.support_nodup))
                unfold tdist
                rw [← hcopy, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hp2_len]
              have hq_prod : q (τ * g) = 1 := ih (τ * g) hdist_img
              simpa [map_mul, hqτ] using hq_prod
        exact hstep2 (tpath hTree v0 (g.1 v0)) (tpath_isPath hTree v0 (g.1 v0)) hg rfl
    intro g
    have hpar : Even (tdist hTree v0 (g.1 v0)) :=
      (walk_color_parity hd (tpath hTree v0 (g.1 v0))).mp (hA_col g v0).symm
    rcases hpar with ⟨r, hr⟩
    exact hgen_even r g (by omega)
  · -- Part 2: Local 2-transitivity of A
    intro v a b a' b' hva hvb hab hva' hvb' ha'b'
    have hswap1 : ∃ α1 ∈ A, α1 v = v ∧ α1 a = a' := by
      by_cases haa' : a = a'
      · exact ⟨1, A.one_mem, rfl, haa'⟩
      · obtain ⟨α, h1, h2, hv, ha, _, _⟩ := exists_swapHalf hTree hd hdeg (by omega) hva hva' haa'
        exact ⟨α, hmkA α h1 h2, hv, ha⟩
    obtain ⟨α1, hα1, hα1v, hα1a⟩ := hswap1
    let b1 : U := α1 b
    have hvb1 : L.Adj v b1 := by rw [← hα1v]; exact ((hA α1).mp hα1).1 v b |>.mp hvb
    have hb1a' : b1 ≠ a' := fun h => hab (α1.injective (hα1a.trans h.symm))
    by_cases hb1b' : b1 = b'
    · exact ⟨α1, hα1, hα1v, hα1a, hb1b'⟩
    · obtain ⟨α2, h1, h2, hα2v, hα2b1, _, hα2out⟩ :=
        exists_swapHalf hTree hd hdeg (by omega) hvb1 hvb' hb1b'
      have hα2a' : α2 a' = a' :=
        hα2out a'
          (inHalf_disjoint_branches hTree hva' hvb1 hb1a'.symm (inHalf_self hTree hva'))
          (inHalf_disjoint_branches hTree hva' hvb' ha'b' (inHalf_self hTree hva'))
      refine ⟨α2 * α1, A.mul_mem (hmkA α2 h1 h2) hα1, ?_, ?_, ?_⟩
      · simp [Perm.mul_apply, hα1v, hα2v]
      · simp [Perm.mul_apply, hα1a, hα2a']
      · simp [Perm.mul_apply, b1, hα2b1]
  · -- Part 3: Infinite vertex stabilizers in A
    intro v
    have hnext2 : ∀ (prev cur : U), ∃ c1 c2 : U,
        L.Adj cur c1 ∧ L.Adj cur c2 ∧ c1 ≠ prev ∧ c2 ≠ prev ∧ c1 ≠ c2 := by
      intro prev cur
      have _ : Finite (L.neighborSet cur) := (hdeg cur).1.to_subtype
      have h1 : ∃ c1 : L.neighborSet cur, c1.1 ≠ prev := by
        by_contra hno; push Not at hno
        have hsub : Set.range (Subtype.val : L.neighborSet cur → U) ⊆ ({prev} : Set U) := by
          rintro _ ⟨y, rfl⟩; exact Set.mem_singleton_iff.mpr (hno y)
        have hle : Nat.card (L.neighborSet cur) ≤ Nat.card ({prev} : Set U) := by
          rw [← Nat.card_range_of_injective Subtype.val_injective]
          exact Nat.card_mono (Set.toFinite _) hsub
        have h1' : Nat.card ({prev} : Set U) = 1 := by simp
        have hc := (hdeg cur).2
        omega
      obtain ⟨⟨c1, hc1⟩, hc1p⟩ := h1
      have h2 : ∃ c2 : L.neighborSet cur, c2.1 ≠ prev ∧ c2.1 ≠ c1 := by
        by_contra hno; push Not at hno
        have hsub : Set.range (Subtype.val : L.neighborSet cur → U) ⊆ ({prev, c1} : Set U) := by
          rintro _ ⟨z, rfl⟩
          by_cases hzp : z.1 = prev
          · exact Or.inl hzp
          · exact Or.inr (hno z hzp)
        have hle : Nat.card (L.neighborSet cur) ≤ Nat.card ({prev, c1} : Set U) := by
          rw [← Nat.card_range_of_injective Subtype.val_injective]
          exact Nat.card_mono (Set.toFinite _) hsub
        have h2' : Nat.card ({prev, c1} : Set U) ≤ 2 := by
          have hfin2 : ({prev, c1} : Set U) = (({prev, c1} : Finset U) : Set U) := by simp
          rw [hfin2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
          exact Finset.card_le_two
        have hc := (hdeg cur).2
        omega
      obtain ⟨⟨c2, hc2⟩, hc2p, hc21⟩ := h2
      exact ⟨c1, c2, hc1, hc2, hc1p, hc2p, hc21.symm⟩
    -- Build ray starting at v with tdist v (ray n) = n
    let stepR : U × U → U × U := fun p => (p.2, (hnext2 p.1 p.2).choose)
    let rpair : ℕ → U × U := fun n => Nat.rec (v, (hnext2 v v).choose) (fun _ p => stepR p) n
    let ray : ℕ → U := fun n => (rpair n).1
    have hray0 : ray 0 = v := rfl
    have hray_adj : ∀ n, L.Adj (ray n) (ray (n + 1)) := by
      intro n
      cases n with
      | zero => exact (hnext2 v v).choose_spec.choose_spec.1
      | succ m => exact (hnext2 (rpair m).1 (rpair m).2).choose_spec.choose_spec.1
    have hray_nb : ∀ n, ray (n + 2) ≠ ray n := fun n =>
      (hnext2 (rpair n).1 (rpair n).2).choose_spec.choose_spec.2.2.1
    have hray_dist : ∀ n, tdist hTree v (ray n) = n ∧
        ∀ m < n, ray m ≠ ray n := by
      have hwalk : ∀ d0 a : ℕ, ∃ p : L.Walk (ray a) (ray (a + d0)), p.IsPath ∧ p.length = d0 ∧
          (d0 = 0 ∨ ∃ p' : L.Walk (ray (a + 1)) (ray (a + d0)),
            p = SimpleGraph.Walk.cons (hray_adj a) p') := by
        intro d0
        induction d0 with
        | zero => intro a; exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, Or.inl rfl⟩
        | succ d1 ih =>
          intro a
          obtain ⟨p, hp, hplen, hshape⟩ := ih (a + 1)
          have hnotmem : ray a ∉ p.support := by
            intro hmem
            rcases hshape with rfl | ⟨p', rfl⟩
            · have hpnil := tpath_unique hTree p hp |>.trans (tpath_self hTree _ )
              rw [hpnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
              exact (hray_adj a).ne hmem
            · have htu : (SimpleGraph.Walk.cons (hray_adj (a + 1)) p').takeUntil (ray a) hmem =
                  (hray_adj a).symm.toWalk :=
                (tpath_unique hTree _ (hp.takeUntil hmem)).trans
                  (tpath_unique hTree _ (hray_adj a).symm.isPath_toWalk).symm
              have hmem' : ray a ∈ p'.support := by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
                exact hmem.resolve_left (hray_adj a).ne
              rw [SimpleGraph.Walk.takeUntil_cons hmem' (hray_adj a).ne.symm] at htu
              have hsup := congrArg SimpleGraph.Walk.support htu
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
                SimpleGraph.Walk.support_nil, List.cons.injEq] at hsup
              have hsup2 : ray (a + 2) :: (p'.takeUntil (ray a) hmem').support.tail = [ray a] := by
                rw [SimpleGraph.Walk.cons_tail_support]
                exact hsup.2
              exact hray_nb a (List.cons.inj hsup2).1
          have hEq : a + 1 + d1 = a + (d1 + 1) := by omega
          let p2 : L.Walk (ray (a + 1)) (ray (a + (d1 + 1))) := p.copy rfl (congrArg ray hEq)
          have hp2 : p2.IsPath := by simpa [p2] using hp
          have hnot2 : ray a ∉ p2.support := by simpa [p2] using hnotmem
          exact ⟨SimpleGraph.Walk.cons (hray_adj a) p2, SimpleGraph.Walk.IsPath.cons hp2 hnot2,
            by simp [p2, hplen], Or.inr ⟨p2, rfl⟩⟩
      intro n
      obtain ⟨p, hp, hplen, _⟩ := hwalk n 0
      have hd_eq : tdist hTree v (ray n) = n := by
        have hp' : p.copy hray0 (by simp) = tpath hTree v (ray n) :=
          tpath_unique hTree _ (by simpa using hp)
        unfold tdist
        rw [← hp', SimpleGraph.Walk.length_copy, hplen]
      refine ⟨hd_eq, fun m hm heq => ?_⟩
      obtain ⟨q, hq, hqlen, _⟩ := hwalk m 0
      have hq' : q.copy hray0 (by simp) = tpath hTree v (ray m) :=
        tpath_unique hTree _ (by simpa using hq)
      have hdm : tdist hTree v (ray m) = m := by
        unfold tdist
        rw [← hq', SimpleGraph.Walk.length_copy, hqlen]
      rw [heq, hd_eq] at hdm
      omega
    -- For each n : ℕ, at u = ray (n + 1), pick two distinct children c1 n, c2 n at distance n + 2 from v
    let c1 : ℕ → U := fun n => (hnext2 (ray n) (ray (n + 1))).choose
    let c2 : ℕ → U := fun n => (hnext2 (ray n) (ray (n + 1))).choose_spec.choose
    have hc_spec : ∀ n, L.Adj (ray (n + 1)) (c1 n) ∧ L.Adj (ray (n + 1)) (c2 n) ∧
        c1 n ≠ ray n ∧ c2 n ≠ ray n ∧ c1 n ≠ c2 n :=
      fun n => (hnext2 (ray n) (ray (n + 1))).choose_spec.choose_spec
    have hc_dist : ∀ n, tdist hTree v (c1 n) = n + 2 ∧ tdist hTree v (c2 n) = n + 2 := by
      intro n
      have hne_v : ray (n + 1) ≠ v := by
        intro h
        have := (hray_dist (n + 1)).1
        rw [h, tdist_self] at this
        omega
      obtain ⟨par, hpar_adj, hpar_d, hall⟩ := parent_and_children hTree hne_v
      have hpar_eq : par = ray n := by
        have h_adj_n : L.Adj (ray (n + 1)) (ray n) := (hray_adj n).symm
        rcases hall (ray n) h_adj_n with h | hbad
        · exact h.symm
        · have h1 := (hray_dist n).1
          have h2 := (hray_dist (n + 1)).1
          omega
      subst hpar_eq
      constructor
      · rcases hall (c1 n) (hc_spec n).1 with hbad | hd1
        · exact False.elim ((hc_spec n).2.2.1 hbad)
        · rw [hd1, (hray_dist (n + 1)).1]
      · rcases hall (c2 n) (hc_spec n).2.1 with hbad | hd2
        · exact False.elim ((hc_spec n).2.2.2.1 hbad)
        · rw [hd2, (hray_dist (n + 1)).1]
    -- Define α n = swapHalf (ray (n + 1)) (c1 n) (c2 n)
    have hα_ex : ∀ n : ℕ, ∃ α : {α : A // α.1 v = v},
        α.1.1 (c1 n) = c2 n ∧ ∀ u, tdist hTree v u ≤ n + 1 → α.1.1 u = u := by
      intro n
      obtain ⟨α, h1, h2, hαr, hαc1, _, hαout⟩ :=
        exists_swapHalf hTree hd hdeg (by omega) (hc_spec n).1 (hc_spec n).2.1 (hc_spec n).2.2.2.2
      have hdist_in : ∀ (w0 : U) (hw0 : L.Adj (ray (n + 1)) w0),
          tdist hTree v w0 = n + 2 → ∀ u, inHalf hTree (ray (n + 1)) w0 u →
          n + 2 ≤ tdist hTree v u := by
        intro w0 hw0 hdw0 u hu
        -- Notice ¬ inHalf (ray (n + 1)) w0 v (since tdist v w0 = n + 2 > n + 1 = tdist v (ray (n + 1)))
        have hv_not : ¬ inHalf hTree (ray (n + 1)) w0 v := by
          intro hvin
          have := tdist_of_inHalf hTree hw0 hvin
          rw [tdist_symm hTree (ray (n + 1)), tdist_symm hTree w0, (hray_dist (n + 1)).1, hdw0] at this
          omega
        -- By boundary along tpath v u, ray (n + 1) ∈ (tpath v u).support, so tdist v u ≥ n + 2
        have hcross : ∀ {a b : U} (q : L.Walk a b),
            ¬ inHalf hTree (ray (n + 1)) w0 a → inHalf hTree (ray (n + 1)) w0 b →
            w0 ∈ q.support := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact False.elim (ha hb)
          | @cons x y c hxy q' ih =>
            intro hx hc
            by_cases hy : inHalf hTree (ray (n + 1)) w0 y
            · obtain ⟨rfl, _⟩ := inHalf_boundary hTree hw0 hxy.symm hy hx
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
            · rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (ih hy hc)
        have hw0_mem : w0 ∈ (tpath hTree v u).support := hcross (tpath hTree v u) hv_not hu
        have htu := tpath_unique hTree ((tpath hTree v u).takeUntil w0 hw0_mem)
          ((tpath_isPath hTree v u).takeUntil hw0_mem)
        have hlen_le := SimpleGraph.Walk.length_takeUntil_le_length (tpath hTree v u) hw0_mem
        rw [htu] at hlen_le
        change tdist hTree v w0 ≤ tdist hTree v u at hlen_le
        omega
      have hfix_le : ∀ u, tdist hTree v u ≤ n + 1 → α u = u := by
        intro u hdu
        refine hαout u ?_ ?_
        · intro h; have := hdist_in (c1 n) (hc_spec n).1 (hc_dist n).1 u h; omega
        · intro h; have := hdist_in (c2 n) (hc_spec n).2.1 (hc_dist n).2 u h; omega
      have hαv : α v = v := hfix_le v (by rw [tdist_self]; omega)
      exact ⟨⟨⟨α, hmkA α h1 h2⟩, hαv⟩, hαc1, hfix_le⟩
    let fα : ℕ → {α : A // α.1 v = v} := fun n => (hα_ex n).choose
    refine Infinite.of_injective fα ?_
    intro m n hmn
    have hmn' : (fα m).1.1 = (fα n).1.1 := congrArg (fun x => x.1.1) hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (fα m).1.1 (c1 m) = c2 m := (hα_ex m).choose_spec.1
      have h2 : (fα n).1.1 (c1 m) = c1 m := (hα_ex n).choose_spec.2 (c1 m) (by rw [(hc_dist m).1]; omega)
      rw [hmn'] at h1
      exact (hc_spec m).2.2.2.2 (h1.symm.trans h2).symm
    · have h1 : (fα n).1.1 (c1 n) = c2 n := (hα_ex n).choose_spec.1
      have h2 : (fα m).1.1 (c1 n) = c1 n := (hα_ex m).choose_spec.2 (c1 n) (by rw [(hc_dist n).1]; omega)
      rw [← hmn'] at h1
      exact (hc_spec n).2.2.2.2 (h1.symm.trans h2).symm
