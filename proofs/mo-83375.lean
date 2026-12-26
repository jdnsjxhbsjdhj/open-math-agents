import OMAStatements.S_mo_83375

open OMA.S_mo_83375

namespace OMA.P_mo_83375

theorem search_spec (x : ℕ) (r : Word) : ((search x r).1 = true ↔ ∃ b ∈ r, b.1 = x) ∧
    (search x r).2 ≤ r.length := by
  induction r with
  | nil => simp [search]
  | cons a l ih =>
    unfold search
    split_ifs with h
    · exact ⟨⟨fun _ => ⟨a, List.mem_cons_self, h⟩, fun _ => rfl⟩, by simp⟩
    · refine ⟨?_, by simp only [List.length_cons]; omega⟩
      rw [ih.1]
      constructor
      · rintro ⟨b, hb, hx⟩; exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩
      · rintro ⟨b, hb, hx⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd hx h
        · exact ⟨b, hb, hx⟩

theorem apart_spec (u r : Word) : ((apart u r).1 = true ↔ Apart u r) ∧
    (apart u r).2 ≤ u.length * r.length := by
  induction u with
  | nil => exact ⟨⟨fun _ a ha => absurd ha List.not_mem_nil, fun _ => rfl⟩, by simp [apart]⟩
  | cons a u ih =>
    have hs := search_spec a.1 r
    unfold apart
    split_ifs with h
    · refine ⟨⟨fun h' => absurd h' (by simp), fun h' => ?_⟩, ?_⟩
      · obtain ⟨b, hb, hab⟩ := hs.1.1 h
        exact absurd hab.symm (h' a List.mem_cons_self b hb)
      · simp only [List.length_cons]; nlinarith [hs.2]
    · refine ⟨?_, by simp only [List.length_cons]; nlinarith [hs.2, ih.2]⟩
      rw [ih.1]
      constructor
      · intro h' c hc b hb
        rcases List.mem_cons.1 hc with rfl | hc
        · exact fun hcb => h (hs.1.2 ⟨b, hb, hcb.symm⟩)
        · exact h' c hc b hb
      · exact fun h' c hc => h' c (List.mem_cons_of_mem _ hc)

theorem mem_cuts (w p u q : Word) : (p, u, q) ∈ cuts w ↔ w = p ++ u ++ q := by
  unfold cuts
  constructor
  · intro h
    obtain ⟨i, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, _, h⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro rfl
    refine List.mem_flatMap.2 ⟨p.length, by simp only [List.mem_range, List.length_append]; omega,
      List.mem_map.2 ⟨u.length, by simp only [List.mem_range, List.length_append]; omega, ?_⟩⟩
    simp [List.append_assoc]

theorem length_cuts (w : Word) : (cuts w).length = (w.length + 1) * (w.length + 1) := by
  unfold cuts
  simp [List.length_flatMap]

theorem find_spec (l : List (Word × Word × Word)) :
    ((find l).1 = none → ∀ p u q, (p, u, q) ∈ l → Apart u (p ++ q) → u = [] ∨ p ++ q = []) ∧
    (∀ p u q, (find l).1 = some (p, u, q) → (p, u, q) ∈ l ∧ u ≠ [] ∧ p ++ q ≠ [] ∧ Apart u (p ++ q)) := by
  induction l with
  | nil => exact ⟨fun _ p u q h => absurd h List.not_mem_nil, fun p u q h => by simp [find] at h⟩
  | cons x l ih =>
    obtain ⟨p, u, q⟩ := x
    unfold find
    split_ifs with h1 h2
    · constructor
      · intro hn p' u' q' hm ha
        rcases List.mem_cons.1 hm with he | hm
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact h1
        · exact ih.1 hn p' u' q' hm ha
      · intro p' u' q' hs
        obtain ⟨a, b⟩ := ih.2 p' u' q' hs
        exact ⟨List.mem_cons_of_mem _ a, b⟩
    · constructor
      · intro hn; simp at hn
      · intro p' u' q' hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        push Not at h1
        exact ⟨List.mem_cons_self, h1.1, h1.2, (apart_spec _ _).1.1 h2⟩
    · constructor
      · intro hn p' u' q' hm ha
        rcases List.mem_cons.1 hm with he | hm
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact absurd ((apart_spec _ _).1.2 ha) h2
        · exact ih.1 hn p' u' q' hm ha
      · intro p' u' q' hs
        obtain ⟨a, b⟩ := ih.2 p' u' q' hs
        exact ⟨List.mem_cons_of_mem _ a, b⟩

theorem find_cost (N : ℕ) (l : List (Word × Word × Word))
    (h : ∀ p u q, (p, u, q) ∈ l → (p ++ u ++ q).length ≤ N) : (find l).2 ≤ l.length * (N * N) := by
  induction l with
  | nil => simp [find]
  | cons x l ih =>
    obtain ⟨p, u, q⟩ := x
    have h0 := h p u q List.mem_cons_self
    have h1 := ih fun p u q hm => h p u q (List.mem_cons_of_mem _ hm)
    have h2 := (apart_spec u (p ++ q)).2
    simp only [List.length_append] at h0 h2
    have h3 : u.length * (p.length + q.length) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    unfold find
    rw [List.length_cons, Nat.add_mul, one_mul]
    split_ifs
    · omega
    · change (apart u (p ++ q)).2 ≤ _; omega
    · change (apart u (p ++ q)).2 + (find l).2 ≤ _; omega

/-- Upper bound for one search. -/
def X (N : ℕ) : ℕ := (N + 1) * (N + 1) * (N * N)

theorem X_mono {a b : ℕ} (h : a ≤ b) : X a ≤ X b :=
  Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul h h)

theorem find_cuts (w : Word) : (find (cuts w)).2 ≤ X w.length := by
  have := find_cost w.length (cuts w) (fun p u q hm => by rw [← (mem_cuts w p u q).1 hm])
  rwa [length_cuts] at this

theorem split_spec (n : ℕ) : ∀ w : Word, w.length ≤ n →
    Built (split n w).1 w ∧ (∀ v ∈ (split n w).1, PrimeWord v) ∧
      (split n w).2 ≤ (2 * w.length - 1) * X w.length := by
  induction n with
  | zero =>
    intro w hw
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨Built.nil, fun v hv => absurd hv List.not_mem_nil, Nat.zero_le _⟩
  | succ n ih =>
    intro w hw
    unfold split
    split_ifs with h0
    · subst h0
      exact ⟨Built.nil, fun v hv => absurd hv List.not_mem_nil, Nat.zero_le _⟩
    · have hpos : 1 ≤ w.length := List.length_pos_iff.2 h0
      have hc := find_cuts w
      have hs := find_spec (cuts w)
      rcases hf : find (cuts w) with ⟨_ | ⟨p, u, q⟩, c⟩
      · rw [hf] at hc hs
        refine ⟨Built.one w, fun v hv => ?_, ?_⟩
        · rw [List.mem_singleton.1 hv]
          exact ⟨h0, fun p u q hw => hs.1 rfl p u q ((mem_cuts w p u q).2 hw)⟩
        · change c ≤ _
          exact hc.trans (Nat.le_mul_of_pos_left _ (by omega))
      · rw [hf] at hc hs
        obtain ⟨hm, hu, hpq, ha⟩ := hs.2 p u q rfl
        have hw' := (mem_cuts w p u q).1 hm
        have l1 : 1 ≤ u.length := List.length_pos_iff.2 hu
        have l2 : 1 ≤ (p ++ q).length := List.length_pos_iff.2 hpq
        have l3 : w.length = (p ++ q).length + u.length := by
          rw [hw']; simp only [List.length_append]; omega
        obtain ⟨a1, a2, a3⟩ := ih (p ++ q) (by omega)
        obtain ⟨b1, b2, b3⟩ := ih u (by omega)
        refine ⟨?_, ?_, ?_⟩
        · conv_rhs => rw [hw']
          exact Built.sum a1 b1 ha
        · intro v hv
          rcases List.mem_append.1 hv with hv | hv
          · exact a2 v hv
          · exact b2 v hv
        · change c + _ + _ ≤ _
          have c1 := a3.trans (Nat.mul_le_mul_left _ (X_mono (show (p ++ q).length ≤ w.length by omega)))
          have c2 := b3.trans (Nat.mul_le_mul_left _ (X_mono (show u.length ≤ w.length by omega)))
          have c3 : (1 + (2 * (p ++ q).length - 1) + (2 * u.length - 1)) * X w.length =
              (2 * w.length - 1) * X w.length := by congr 1; omega
          rw [← c3, Nat.add_mul, Nat.add_mul, one_mul]
          change c ≤ X w.length at hc
          omega

/-- The labels of a word. -/
def lab (v : Word) : List ℕ := v.map Prod.fst

theorem mem_lab {v : Word} {x : ℕ} : x ∈ lab v ↔ ∃ a ∈ v, a.1 = x := List.mem_map

/-- The part of w with the labels of v. -/
def res (v w : Word) : Word := w.filter fun a => decide (a.1 ∈ lab v)

theorem res_append (v a b : Word) : res v (a ++ b) = res v a ++ res v b := List.filter_append ..

theorem mem_res {v w : Word} {a : Letter} : a ∈ res v w ↔ a ∈ w ∧ a.1 ∈ lab v := by
  unfold res; rw [List.mem_filter, decide_eq_true_iff]

theorem res_nil {v w : Word} (h : ∀ a ∈ w, ∀ b ∈ v, b.1 ≠ a.1) : res v w = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  obtain ⟨h1, h2⟩ := mem_res.1 ha
  obtain ⟨b, hb, hab⟩ := mem_lab.1 h2
  exact h a h1 b hb hab

theorem part {A : List Word} {w : Word} (h : Built A w) : ∀ v ∈ A, res v w = v := by
  induction h with
  | nil => intro v hv; exact absurd hv List.not_mem_nil
  | one w =>
    intro v hv
    rw [List.mem_singleton.1 hv]
    exact List.filter_eq_self.2 fun a ha => decide_eq_true (mem_lab.2 ⟨a, ha, rfl⟩)
  | @sum A B p u q _ _ hap ihA ihB =>
    intro v hv
    rw [res_append, res_append]
    rcases List.mem_append.1 hv with hv | hv
    · have h1 := ihA v hv
      have h2 : ∀ b ∈ v, b ∈ p ++ q := fun b hb => (mem_res.1 (show b ∈ res v (p ++ q) by rw [h1]; exact hb)).1
      rw [res_nil (w := u) fun a ha b hb => (hap a ha b (h2 b hb)).symm, List.append_nil,
        ← res_append, h1]
    · have h1 := ihB v hv
      have h2 : ∀ b ∈ v, b ∈ u := fun b hb => (mem_res.1 (show b ∈ res v u by rw [h1]; exact hb)).1
      rw [res_nil (w := p) fun a ha b hb => hap b (h2 b hb) a (List.mem_append_left _ ha),
        res_nil (w := q) fun a ha b hb => hap b (h2 b hb) a (List.mem_append_right _ ha), h1]
      simp

theorem sub_of_part {v w : Word} (h : res v w = v) : ∀ b ∈ v, b ∈ w :=
  fun b hb => (mem_res.1 (show b ∈ res v w by rw [h]; exact hb)).1

theorem apart_symm {u v : Word} (h : Apart u v) : Apart v u := fun a ha b hb => (h b hb a ha).symm

theorem disjoint {A : List Word} {w : Word} (h : Built A w) : A.Pairwise Apart := by
  induction h with
  | nil => exact List.Pairwise.nil
  | one w => exact List.pairwise_singleton _ _
  | @sum A B p u q hA hB hap ihA ihB =>
    refine List.pairwise_append.2 ⟨ihA, ihB, fun a ha b hb x hx y hy => ?_⟩
    exact (hap y (sub_of_part (part hB b hb) y hy) x (sub_of_part (part hA a ha) x hx)).symm

theorem inside {B : List Word} {w : Word} (h : Built B w) : ∀ v, PrimeWord v → res v w = v →
    ∃ b ∈ B, ∀ a ∈ v, a ∈ b := by
  induction h with
  | nil => intro v hv h; exact absurd h.symm hv.1
  | one w => intro v _ h; exact ⟨w, List.mem_singleton_self w, sub_of_part h⟩
  | @sum A B p u q _ _ hap ihA ihB =>
    intro v hv h
    rw [res_append, res_append] at h
    have hcl : Apart (res v u) (res v p ++ res v q) := by
      intro a ha b hb
      refine hap a (mem_res.1 ha).1 b ?_
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (mem_res.1 hb).1
      · exact List.mem_append_right _ (mem_res.1 hb).1
    rcases hv.2 _ _ _ h.symm hcl with h1 | h1
    · obtain ⟨b, hb, hs⟩ := ihA v hv (by rw [res_append]; rw [h1, List.append_nil] at h; exact h)
      exact ⟨b, List.mem_append_left _ hb, hs⟩
    · obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.1 h1
      obtain ⟨b, hb, hs⟩ := ihB v hv (by rw [h2, h3, List.append_nil, List.nil_append] at h; exact h)
      exact ⟨b, List.mem_append_right _ hb, hs⟩

theorem subset {A B : List Word} {w : Word} (hA : Built A w) (hB : Built B w)
    (pA : ∀ v ∈ A, PrimeWord v) (pB : ∀ v ∈ B, PrimeWord v) : ∀ v ∈ A, v ∈ B := by
  intro v hv
  obtain ⟨b, hb, h1⟩ := inside hB v (pA v hv) (part hA v hv)
  obtain ⟨a, ha, h2⟩ := inside hA b (pB b hb) (part hB b hb)
  have hva : v = a := by
    by_contra hne
    haveI : Std.Symm Apart := ⟨fun _ _ => apart_symm⟩
    have hap : Apart v a := (disjoint hA).forall hv ha hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil v (pA v hv).1
    exact hap x hx x (h2 x (h1 x hx)) rfl
  have hlab : ∀ x, x ∈ lab v ↔ x ∈ lab b := by
    intro x
    rw [mem_lab, mem_lab]
    constructor
    · rintro ⟨y, hy, hxy⟩; exact ⟨y, h1 y hy, hxy⟩
    · rintro ⟨y, hy, hxy⟩; exact ⟨y, hva ▸ h2 y hy, hxy⟩
  have : v = b := by
    rw [← part hA v hv, ← part hB b hb]
    unfold res
    exact List.filter_congr fun a _ => by simp only [hlab a.1]
  rw [this]; exact hb

theorem nodup {A : List Word} {w : Word} (hA : Built A w) (pA : ∀ v ∈ A, PrimeWord v) : A.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ (disjoint hA)
  rintro a b ha _ hap rfl
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a (pA a ha).1
  exact hap x hx x hx rfl

theorem gauss_part {v w : Word} (hw : Gauss w) (h : res v w = v) : Gauss v := by
  intro a ha
  have h1 := hw a (sub_of_part h a ha)
  rw [← h1]
  conv_lhs => rw [← h]
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map, List.countP_map]
  unfold res
  rw [List.countP_filter]
  refine List.countP_congr fun b _ => ?_
  simp only [Function.comp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, mem_lab.2 ⟨a, ha, h.symm⟩⟩

theorem gauss_split {p u q : Word} (h : Gauss (p ++ u ++ q)) (hap : Apart u (p ++ q)) :
    Gauss (p ++ q) ∧ Gauss u := by
  have hb := part (Built.sum (Built.one (p ++ q)) (Built.one u) hap)
  exact ⟨gauss_part h (hb _ (by simp)), gauss_part h (hb _ (by simp))⟩

theorem gauss_even {w : Word} (h : Gauss w) : ∃ k, w.length = 2 * k := by
  refine ⟨(w.map Prod.fst).toFinset.card, ?_⟩
  have h1 := List.sum_toFinset_count_eq_length (w.map Prod.fst)
  rw [List.length_map] at h1
  rw [← h1, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  exact h a ha

/-- Alternation with a given start. -/
def alt : Bool → Word → Prop
  | _, [] => True
  | c, a :: l => a.2.1 = c ∧ alt (!c) l

theorem alt_append (p q : Word) : ∀ c, alt c (p ++ q) ↔ alt c p ∧ alt (Bool.not^[p.length] c) q := by
  induction p with
  | nil => intro c; simp [alt]
  | cons a p ih =>
    intro c
    rw [List.cons_append, List.length_cons, Function.iterate_succ_apply]
    change a.2.1 = c ∧ alt (!c) (p ++ q) ↔ (a.2.1 = c ∧ alt (!c) p) ∧ _
    rw [ih, and_assoc]

theorem alt_iff (w : Word) : Alternating w ↔ ∃ c, alt c w := by
  unfold Alternating
  induction w with
  | nil => simp [alt]
  | cons a l ih =>
    cases l with
    | nil => simp [alt]
    | cons b l =>
      rw [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, c, hb, hl⟩
        refine ⟨a.2.1, rfl, ?_, ?_⟩
        · revert hab; cases a.2.1 <;> cases b.2.1 <;> simp
        · have : (!a.2.1) = c := by rw [← hb]; revert hab; cases a.2.1 <;> cases b.2.1 <;> simp
          rw [this]; exact hl
      · rintro ⟨c, ha, hb, hl⟩
        exact ⟨by rw [ha, hb]; cases c <;> simp, !c, hb, hl⟩

theorem alt_part {A : List Word} {w : Word} (h : Built A w) :
    Gauss w → Alternating w → ∀ v ∈ A, Alternating v := by
  induction h with
  | nil => intro _ _ v hv; exact absurd hv List.not_mem_nil
  | one w => intro _ h v hv; rw [List.mem_singleton.1 hv]; exact h
  | @sum A B p u q _ _ hap ihA ihB =>
    intro hg ha v hv
    obtain ⟨g1, g2⟩ := gauss_split hg hap
    obtain ⟨k, hk⟩ := gauss_even g2
    obtain ⟨c, hc⟩ := (alt_iff _).1 ha
    rw [alt_append, alt_append, List.length_append, add_comm, Function.iterate_add_apply, hk,
      Function.iterate_mul] at hc
    have hid : Bool.not^[2] = id := by funext b; cases b <;> rfl
    rw [hid, Function.iterate_id, id] at hc
    rcases List.mem_append.1 hv with hv | hv
    · exact ihA g1 ((alt_iff _).2 ⟨c, (alt_append _ _ _).2 ⟨hc.1.1, hc.2⟩⟩) v hv
    · exact ihB g2 ((alt_iff _).2 ⟨_, hc.1.2⟩) v hv

theorem reduced {v : Word} (hg : Gauss v) (hp : PrimeWord v) (hl : 2 < v.length) : Reduced v := by
  intro p a u b q hv hab hap
  have h1 := hg a (by rw [hv]; simp)
  have h2 : ∀ c ∈ u ++ (p ++ q), c.1 ≠ a.1 := by
    intro c hc hca
    have h3 : 0 < ((u ++ (p ++ q)).map Prod.fst).count a.1 :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨c, hc, hca⟩)
    rw [hv] at h1
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, hab, beq_self_eq_true,
      if_true] at h1 h3
    omega
  have hu : u = [] := by
    refine (hp.2 (p ++ [a]) u (b :: q) (by rw [hv]; simp) ?_).resolve_right (by simp)
    intro c hc d hd
    have hca := h2 c (List.mem_append_left _ hc)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hd | rfl) | rfl | hd
    · exact hap c hc d (List.mem_append_left _ hd)
    · exact hca
    · exact hab ▸ hca
    · exact hap c hc d (List.mem_append_right _ hd)
  subst hu
  have hpq : p ++ q = [] := by
    refine (hp.2 p [a, b] q (by rw [hv]; simp) ?_).resolve_left (by simp)
    intro c hc d hd
    have hda := h2 d (List.mem_append_right _ hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hda.symm
    · exact hab ▸ hda.symm
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hpq
  rw [hv] at hl
  simp at hl

end OMA.P_mo_83375

open OMA.P_mo_83375

theorem OMA.solution : type_of% @OMA.S_mo_83375.main := by
  intro w
  obtain ⟨h1, h2, h3⟩ := split_spec w.length w le_rfl
  have huniq : ∀ B : List Word, Built B w → (∀ v ∈ B, PrimeWord v) → B.Perm (factor w).1 := fun B hB pB =>
    (List.perm_ext_iff_of_nodup (nodup hB pB) (nodup h1 h2)).2 fun v =>
      ⟨subset hB h1 pB h2 v, subset h1 hB h2 pB v⟩
  refine ⟨h1, h2, ?_, fun hg v hv => ⟨gauss_part hg (part h1 v hv),
    reduced (gauss_part hg (part h1 v hv)) (h2 v hv), fun ha => alt_part h1 hg ha v hv⟩, huniq, ?_, ?_⟩
  · refine h3.trans ?_
    unfold X
    set N := w.length
    calc (2 * N - 1) * ((N + 1) * (N + 1) * (N * N))
        ≤ (2 * (N + 1)) * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * (N + 1) ^ 5 := by ring
  · intro hp
    have := huniq [w] (Built.one w) (fun v hv => by rw [List.mem_singleton.1 hv]; exact hp)
    exact (List.singleton_perm.1 this).symm
  · intro h
    exact h2 w (by change w ∈ (factor w).1; rw [h]; exact List.mem_singleton_self w)
