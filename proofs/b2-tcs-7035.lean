import OMAStatements.S_b2_tcs_7035
import Mathlib

namespace OMA.S_b2_tcs_7035

/-! ### Section 1: DAG ↔ Topological Ordering Equivalence -/

private lemma transGen_ord_lt {n : ℕ} {G : Digraph n} {S : Finset (Fin n)} {ord : Fin n → ℕ}
    (hord : ∀ u v : Fin n, u ∉ S → v ∉ S → G.adj u v = true → ord u < ord v)
    {x y : Fin n} (h : Relation.TransGen (inducedRel G S) x y) :
    ord x < ord y := by
  induction h with
  | single hxy => exact hord _ _ hxy.1 hxy.2.1 hxy.2.2
  | tail _ hyz ih => exact lt_trans ih (hord _ _ hyz.1 hyz.2.1 hyz.2.2)

private lemma isDFVS_iff_topo {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) :
    IsDFVS G S ↔
      ∃ ord : Fin n → ℕ, ∀ u v : Fin n, u ∉ S → v ∉ S → G.adj u v = true → ord u < ord v := by
  classical
  constructor
  · intro hDFVS
    refine ⟨fun v => (Finset.univ.filter (fun x : Fin n =>
      Relation.TransGen (inducedRel G S) x v)).card, ?_⟩
    intro u v hu hv huv
    have hR : inducedRel G S u v := ⟨hu, hv, huv⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Relation.TransGen.tail hx hR
    · intro heq
      have hu_in_v : u ∈ Finset.univ.filter (fun x : Fin n =>
          Relation.TransGen (inducedRel G S) x v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.TransGen.single hR
      rw [← heq] at hu_in_v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in_v
      exact hDFVS u hu_in_v
  · rintro ⟨ord, hord⟩ v hcyc
    exact Nat.lt_irrefl _ (transGen_ord_lt hord hcyc)

/-! ### Section 2: General-Digraph Reduction Rules and Cycle-Packing Lower Bound -/

private lemma transGen_mono {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {a b : α} (hp : Relation.TransGen r a b) :
    Relation.TransGen s a b := by
  induction hp with
  | single h1 => exact Relation.TransGen.single (h _ _ h1)
  | tail _ h2 ih => exact Relation.TransGen.tail ih (h _ _ h2)

private lemma forced_self_loop {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (v : Fin n)
    (hloop : G.adj v v = true) (hDFVS : IsDFVS G S) : v ∈ S := by
  by_contra hv
  exact hDFVS v (Relation.TransGen.single ⟨hv, hv, hloop⟩)

private lemma source_sink_erase_iff {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (v : Fin n)
    (hdeg : (∀ u : Fin n, G.adj u v = false) ∨ (∀ w : Fin n, G.adj v w = false)) :
    IsDFVS G S ↔ IsDFVS G (S.erase v) := by
  have hsub : ∀ {x y : Fin n}, inducedRel G S x y → inducedRel G (S.erase v) x y := by
    intro x y h
    exact ⟨fun hx => h.1 (Finset.mem_of_mem_erase hx),
      fun hy => h.2.1 (Finset.mem_of_mem_erase hy), h.2.2⟩
  constructor
  · intro hDFVS x hcyc
    have hno_v : ∀ {a b : Fin n}, inducedRel G (S.erase v) a b →
        a ≠ v → b ≠ v → inducedRel G S a b := by
      intro a b h ha hb
      refine ⟨fun haS => h.1 (Finset.mem_erase.mpr ⟨ha, haS⟩),
        fun hbS => h.2.1 (Finset.mem_erase.mpr ⟨hb, hbS⟩), h.2.2⟩
    rcases hdeg with hin | hout
    · have hrel_ne_right : ∀ {a b : Fin n}, inducedRel G (S.erase v) a b → b ≠ v := by
        intro a b h hb
        subst hb
        have hadj := h.2.2
        rw [hin a] at hadj
        exact Bool.false_ne_true hadj
      have hx_ne : x ≠ v := by
        cases hcyc with
        | single hxx => exact hrel_ne_right hxx
        | tail _ hbx => exact hrel_ne_right hbx
      have hlift : ∀ {a b : Fin n}, a ≠ v →
          Relation.TransGen (inducedRel G (S.erase v)) a b →
          Relation.TransGen (inducedRel G S) a b := by
        intro a b ha hwalk
        induction hwalk with
        | single hab =>
          exact Relation.TransGen.single (hno_v hab ha (hrel_ne_right hab))
        | @tail c d h1 h2 ih =>
          have hc_ne : c ≠ v := by
            cases h1 with
            | single hac => exact hrel_ne_right hac
            | tail _ hzc => exact hrel_ne_right hzc
          exact Relation.TransGen.tail ih (hno_v h2 hc_ne (hrel_ne_right h2))
      exact hDFVS x (hlift hx_ne hcyc)
    · have hrel_ne_left : ∀ {a b : Fin n}, inducedRel G (S.erase v) a b → a ≠ v := by
        intro a b h ha
        subst ha
        have hadj := h.2.2
        rw [hout b] at hadj
        exact Bool.false_ne_true hadj
      have hlift : ∀ {a b : Fin n}, b ≠ v →
          Relation.TransGen (inducedRel G (S.erase v)) a b →
          Relation.TransGen (inducedRel G S) a b := by
        intro a b hb hwalk
        induction hwalk with
        | single hab =>
          exact Relation.TransGen.single (hno_v hab (hrel_ne_left hab) hb)
        | @tail c d h1 h2 ih =>
          have hc_ne : c ≠ v := hrel_ne_left h2
          exact Relation.TransGen.tail (ih hc_ne) (hno_v h2 hc_ne hb)
      have hx_ne : x ≠ v := by
        cases hcyc using Relation.TransGen.head_induction_on with
        | single hxx => exact hrel_ne_left hxx
        | head hxz _ _ => exact hrel_ne_left hxz
      exact hDFVS x (hlift hx_ne hcyc)
  · intro hDFVS x hcyc
    exact hDFVS x (transGen_mono (fun _ _ h => hsub h) hcyc)

private lemma disjoint_cycles_lower_bound {n m : ℕ} (G : Digraph n) (F : Fin m → Finset (Fin n))
    (hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (F i) (F j))
    (hcyc : ∀ i : Fin m, ∃ v ∈ F i,
      Relation.TransGen (fun a b => a ∈ F i ∧ b ∈ F i ∧ G.adj a b = true) v v)
    (S : Finset (Fin n)) (hDFVS : IsDFVS G S) : m ≤ S.card := by
  have hhit : ∀ i : Fin m, ∃ u ∈ F i, u ∈ S := by
    intro i
    by_contra hno
    push Not at hno
    obtain ⟨v, _, hvcyc⟩ := hcyc i
    have hlift : Relation.TransGen (inducedRel G S) v v :=
      transGen_mono (fun a b hab => ⟨hno a hab.1, hno b hab.2.1, hab.2.2⟩) hvcyc
    exact hDFVS v hlift
  choose f hfF hfS using hhit
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    have hfi : f i ∈ F i := hfF i
    have hfj : f i ∈ F j := hij ▸ hfF j
    exact Finset.disjoint_left.mp hd hfi hfj
  have himg_sub : (Finset.univ : Finset (Fin m)).image f ⊆ S := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact hfS i
  calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = ((Finset.univ : Finset (Fin m)).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ S.card := Finset.card_le_card himg_sub

/-! ### Section 3: Moon's Tournament 3-Cycle Characterization -/

private def ReachIn {n : ℕ} (R : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => R u v
  | m + 1, u, v => ∃ w, R u w ∧ ReachIn R m w v

private lemma transGen_iff_exists_reachIn {n : ℕ} (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Relation.TransGen R u v ↔ ∃ m : ℕ, ReachIn R m u v := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single huv => exact ⟨0, huv⟩
    | head hab _ ih =>
      rcases ih with ⟨m, hm⟩
      exact ⟨m + 1, _, hab, hm⟩
  · rintro ⟨m, hm⟩
    induction m generalizing u with
    | zero => exact Relation.TransGen.single hm
    | succ m ih =>
      rcases hm with ⟨w, huw, hrest⟩
      exact Relation.TransGen.head huw (ih w hrest)

private lemma tournament_reachIn_cycle_has_triangle {n : ℕ} {G : Digraph n}
    (hT : IsTournament G) (S : Finset (Fin n)) :
    ∀ (m : ℕ), (∃ v : Fin n, ReachIn (inducedRel G S) m v v) →
      ∃ a b c : Fin n, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧
        G.adj a b = true ∧ G.adj b c = true ∧ G.adj c a = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro ⟨v, hv⟩
    match m with
    | 0 =>
      have hadj : G.adj v v = true := hv.2.2
      rw [hT.1 v] at hadj
      exact absurd hadj Bool.false_ne_true
    | 1 =>
      rcases hv with ⟨w, hvw, hwv⟩
      by_cases hEq : v = w
      · subst hEq
        have hadj : G.adj v v = true := hvw.2.2
        rw [hT.1 v] at hadj
        exact absurd hadj Bool.false_ne_true
      · have hfalse := (hT.2 v w hEq).mp hvw.2.2
        have hadj : G.adj w v = true := hwv.2.2
        rw [hfalse] at hadj
        exact absurd hadj Bool.false_ne_true
    | 2 =>
      rcases hv with ⟨w, hvw, z, hwz, hzv⟩
      exact ⟨v, w, z, hvw.1, hvw.2.1, hwz.2.1, hvw.2.2, hwz.2.2, hzv.2.2⟩
    | m' + 3 =>
      rcases hv with ⟨w, hvw, z, hwz, hrest⟩
      by_cases hvz : v = z
      · subst hvz
        by_cases hvw_eq : v = w
        · subst hvw_eq
          have hadj : G.adj v v = true := hvw.2.2
          rw [hT.1 v] at hadj
          exact absurd hadj Bool.false_ne_true
        · have hfalse := (hT.2 v w hvw_eq).mp hvw.2.2
          have hadj : G.adj w v = true := hwz.2.2
          rw [hfalse] at hadj
          exact absurd hadj Bool.false_ne_true
      · cases hzv : G.adj z v with
        | true =>
          exact ⟨v, w, z, hvw.1, hvw.2.1, hwz.2.1, hvw.2.2, hwz.2.2, hzv⟩
        | false =>
          have hvz_adj : G.adj v z = true := (hT.2 v z hvz).mpr hzv
          have hshort : ReachIn (inducedRel G S) (m' + 2) v v :=
            ⟨z, ⟨hvw.1, hwz.2.1, hvz_adj⟩, hrest⟩
          exact ih (m' + 2) (by omega) ⟨v, hshort⟩

private lemma tournament_isDFVS_iff_no_triangle {n : ℕ} {G : Digraph n}
    (hT : IsTournament G) (S : Finset (Fin n)) :
    IsDFVS G S ↔
      ¬ ∃ a b c : Fin n, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧
        G.adj a b = true ∧ G.adj b c = true ∧ G.adj c a = true := by
  constructor
  · rintro hDFVS ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩
    have hcyc : Relation.TransGen (inducedRel G S) a a :=
      Relation.TransGen.head ⟨ha, hb, hab⟩
        (Relation.TransGen.head ⟨hb, hc, hbc⟩
          (Relation.TransGen.single ⟨hc, ha, hca⟩))
    exact hDFVS a hcyc
  · intro hnot v hv
    obtain ⟨m, hm⟩ := (transGen_iff_exists_reachIn _ v v).mp hv
    exact hnot (tournament_reachIn_cycle_has_triangle hT S m ⟨v, hm⟩)

/-! ### Section 4: Exactness & Single-Exponential `3^(k+1)` Bound of `solveTournamentDFVS` -/

private lemma findTriangle_some {n : ℕ} {G : Digraph n} {S : Finset (Fin n)} {a b c : Fin n}
    (h : findTriangle G S = some (a, b, c)) :
    a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ G.adj a b = true ∧ G.adj b c = true ∧ G.adj c a = true := by
  unfold findTriangle at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.1.1.1.1.1, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

private lemma findTriangle_none {n : ℕ} {G : Digraph n} {S : Finset (Fin n)}
    (h : findTriangle G S = none) :
    ¬ ∃ a b c : Fin n, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧
      G.adj a b = true ∧ G.adj b c = true ∧ G.adj c a = true := by
  unfold findTriangle at h
  rw [List.find?_eq_none] at h
  rintro ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩
  have hmem : (a, (b, c)) ∈
      (List.finRange n).product ((List.finRange n).product (List.finRange n)) := by
    simp [List.mem_finRange]
  have hfalse := h (a, (b, c)) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfalse
  exact hfalse ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩

private lemma solveTournamentDFVS_spec {n : ℕ} {G : Digraph n} (hT : IsTournament G) :
    ∀ (k : ℕ) (S : Finset (Fin n)),
      ((solveTournamentDFVS G k S).1 = true ↔
        ∃ T : Finset (Fin n), S ⊆ T ∧ (T \ S).card ≤ k ∧ IsDFVS G T) ∧
      2 * (solveTournamentDFVS G k S).2 + 1 ≤ 3 ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro S
    unfold solveTournamentDFVS
    cases hfind : findTriangle G S with
    | none =>
      have hDFVS : IsDFVS G S :=
        (tournament_isDFVS_iff_no_triangle hT S).mpr (findTriangle_none hfind)
      refine ⟨⟨fun _ => ⟨S, Finset.Subset.refl _, by simp, hDFVS⟩, fun _ => rfl⟩, by norm_num⟩
    | some t =>
      rcases t with ⟨a, b, c⟩
      obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := findTriangle_some hfind
      refine ⟨⟨fun h => absurd h Bool.false_ne_true, ?_⟩, by norm_num⟩
      rintro ⟨T, hST, hcard, hDFVS⟩
      have hdiff_empty : T \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hTS : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty
      have hEq : T = S := Finset.Subset.antisymm hTS hST
      subst hEq
      exact False.elim
        ((tournament_isDFVS_iff_no_triangle hT T).mp hDFVS ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩)
  | succ k ih =>
    intro S
    unfold solveTournamentDFVS
    cases hfind : findTriangle G S with
    | none =>
      have hDFVS : IsDFVS G S :=
        (tournament_isDFVS_iff_no_triangle hT S).mpr (findTriangle_none hfind)
      have hpow : 3 ≤ 3 ^ (k + 2) := by
        calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨⟨fun _ => ⟨S, Finset.Subset.refl _, by simp, hDFVS⟩, fun _ => rfl⟩, hpow⟩
    | some t =>
      rcases t with ⟨a, b, c⟩
      obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := findTriangle_some hfind
      obtain ⟨hiff1, hbound1⟩ := ih (insert a S)
      obtain ⟨hiff2, hbound2⟩ := ih (insert b S)
      obtain ⟨hiff3, hbound3⟩ := ih (insert c S)
      have hstep_branch : ∀ (x : Fin n), x ∉ S →
          (∃ T : Finset (Fin n), insert x S ⊆ T ∧ (T \ insert x S).card ≤ k ∧ IsDFVS G T) →
          ∃ T : Finset (Fin n), S ⊆ T ∧ (T \ S).card ≤ k + 1 ∧ IsDFVS G T := by
        rintro x _ ⟨T, hxT, hcard, hDFVS⟩
        refine ⟨T, Finset.Subset.trans (Finset.subset_insert x S) hxT, ?_, hDFVS⟩
        have hsub : T \ S ⊆ insert x (T \ insert x S) := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          by_cases hyx : y = x
          · subst hyx; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy.1, by simp [hyx, hy.2]⟩)
        calc
          (T \ S).card ≤ (insert x (T \ insert x S)).card := Finset.card_le_card hsub
          _ ≤ (T \ insert x S).card + 1 := Finset.card_insert_le _ _
          _ ≤ k + 1 := Nat.add_le_add_right hcard 1
      have hstep_inv : ∀ (x : Fin n) (T : Finset (Fin n)),
          x ∉ S → x ∈ T → S ⊆ T → (T \ S).card ≤ k + 1 →
          insert x S ⊆ T ∧ (T \ insert x S).card ≤ k := by
        intro x T hxS hxT hST hcard
        refine ⟨Finset.insert_subset hxT hST, ?_⟩
        have heq : T \ insert x S = (T \ S).erase x := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
          tauto
        have hx_in_diff : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
        rw [heq, Finset.card_erase_of_mem hx_in_diff]
        omega
      refine ⟨?_, ?_⟩
      · simp only [Bool.or_eq_true]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact hstep_branch a ha (hiff1.mp h1)
          · exact hstep_branch b hb (hiff2.mp h2)
          · exact hstep_branch c hc (hiff3.mp h3)
        · rintro ⟨T, hST, hcard, hDFVS⟩
          have hhit : a ∈ T ∨ b ∈ T ∨ c ∈ T := by
            by_contra hnone
            push Not at hnone
            exact (tournament_isDFVS_iff_no_triangle hT T).mp hDFVS
              ⟨a, b, c, hnone.1, hnone.2.1, hnone.2.2, hab, hbc, hca⟩
          rcases hhit with haT | hbT | hcT
          · left; left
            obtain ⟨h1, h2⟩ := hstep_inv a T ha haT hST hcard
            exact hiff1.mpr ⟨T, h1, h2, hDFVS⟩
          · left; right
            obtain ⟨h1, h2⟩ := hstep_inv b T hb hbT hST hcard
            exact hiff2.mpr ⟨T, h1, h2, hDFVS⟩
          · right
            obtain ⟨h1, h2⟩ := hstep_inv c T hc hcT hST hcard
            exact hiff3.mpr ⟨T, h1, h2, hDFVS⟩
      · dsimp only
        have hpow_eq : 3 ^ (k + 2) = 3 ^ (k + 1) + 3 ^ (k + 1) + 3 ^ (k + 1) := by
          rw [pow_succ]; omega
        omega

theorem main_proof :
    (∀ {n : ℕ} (G : Digraph n) (k : ℕ), IsTournament G →
      ((solveTournamentDFVS G k ∅).1 = true ↔
        ∃ T : Finset (Fin n), T.card ≤ k ∧ IsDFVS G T) ∧
      2 * (solveTournamentDFVS G k ∅).2 + 1 ≤ 3 ^ (k + 1)) ∧
    (∀ {n : ℕ} (G : Digraph n) (S : Finset (Fin n)),
      IsDFVS G S ↔
        ∃ ord : Fin n → ℕ, ∀ u v : Fin n, u ∉ S → v ∉ S → G.adj u v = true → ord u < ord v) ∧
    (∀ {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (v : Fin n),
      (G.adj v v = true → IsDFVS G S → v ∈ S) ∧
      (((∀ u : Fin n, G.adj u v = false) ∨ (∀ w : Fin n, G.adj v w = false)) →
        (IsDFVS G S ↔ IsDFVS G (S.erase v)))) ∧
    (∀ {n m : ℕ} (G : Digraph n) (F : Fin m → Finset (Fin n)),
      (∀ i j : Fin m, i ≠ j → Disjoint (F i) (F j)) →
      (∀ i : Fin m, ∃ v ∈ F i,
        Relation.TransGen (fun a b => a ∈ F i ∧ b ∈ F i ∧ G.adj a b = true) v v) →
      ∀ S : Finset (Fin n), IsDFVS G S → m ≤ S.card) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n G k hT
    obtain ⟨hiff, hbound⟩ := solveTournamentDFVS_spec hT k ∅
    refine ⟨?_, hbound⟩
    rw [hiff]
    constructor
    · rintro ⟨T, _, hcard, hDFVS⟩
      exact ⟨T, by simpa using hcard, hDFVS⟩
    · rintro ⟨T, hcard, hDFVS⟩
      exact ⟨T, Finset.empty_subset _, by simpa using hcard, hDFVS⟩
  · exact fun G S => isDFVS_iff_topo G S
  · exact fun G S v => ⟨forced_self_loop G S v, source_sink_erase_iff G S v⟩
  · exact fun G F hdisj hcyc S hDFVS => disjoint_cycles_lower_bound G F hdisj hcyc S hDFVS

end OMA.S_b2_tcs_7035

theorem OMA.solution :
    type_of% @OMA.S_b2_tcs_7035.main :=
  OMA.S_b2_tcs_7035.main_proof
