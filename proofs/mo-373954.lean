import OMAStatements.S_mo_373954

open OMA.S_mo_373954 Nat.Partrec

namespace OMA.P373954

/-! ### Stages -/

lemma stage {α : Type} [Primcodable α] {P : α → Prop} (h : REPred P) :
    ∃ c : Code, ∀ a, P a ↔ ∃ s, (Code.evaln s c (Encodable.encode a)).isSome = true := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 h
  refine ⟨c, fun a => ?_⟩
  have h1 : (Code.eval c (Encodable.encode a)).Dom ↔ P a := by
    rw [hc]; simp [Part.assert]
  rw [← h1, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hy
    exact ⟨s, by rw [Option.mem_def.1 hs]; rfl⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨y, Code.evaln_sound hy⟩

/-- At stage `s` the number `y` is seen to be the output of a program with index less than `m`. -/
def Seen (m : ℕ) (q : ℕ × ℕ) : Prop :=
  ∃ d < m, Code.evaln q.1 (Denumerable.ofNat Code d) 0 = some q.2

lemma primrec_two_pow : Primrec fun n : ℕ => 2 ^ n := by
  refine (Primrec.nat_rec₁ (f := fun _ r => 2 * r) 1
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; ring

lemma primrec_seen : PrimrecRel Seen := by
  have h : PrimrecRel fun (d : ℕ) (q : ℕ × ℕ) =>
      Code.evaln q.1 (Denumerable.ofNat Code d) 0 = some q.2 := by
    refine Primrec.eq.comp (f := fun p : ℕ × ℕ × ℕ =>
      Code.evaln p.2.1 (Denumerable.ofNat Code p.1) 0) (g := fun p : ℕ × ℕ × ℕ => some p.2.2) ?_ ?_
    · exact Code.primrec_evaln.comp (((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0))
    · exact Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)
  have h2 : PrimrecRel fun (L : List ℕ) (q : ℕ × ℕ) => ∃ d ∈ L,
      Code.evaln q.1 (Denumerable.ofNat Code d) 0 = some q.2 := h.exists_mem_list
  exact (h2.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq fun p => by
    simp [Seen]

open Classical in
/-- The numbers `y ≤ 2 ^ k` that are seen at stage `s` to have complexity at most `k`. -/
noncomputable def seenList (k s : ℕ) : List ℕ :=
  (List.range (2 ^ k + 1)).filter fun y => Seen (2 ^ k) (s, y)

lemma primrec_seenList : Primrec₂ seenList := by
  classical
  have h : PrimrecRel fun (y : ℕ) (q : ℕ × ℕ) => Seen (2 ^ q.1) (q.2, y) :=
    primrec_seen.comp (primrec_two_pow.comp (Primrec.fst.comp Primrec.snd))
      ((Primrec.snd.comp Primrec.snd).pair Primrec.fst)
  have h2 := h.listFilter.comp
    (Primrec.list_range.comp (Primrec.succ.comp (primrec_two_pow.comp Primrec.fst)))
    (Primrec.id (α := ℕ × ℕ))
  refine h2.of_eq fun p => ?_
  unfold seenList
  apply List.filter_congr
  intro y _
  simp

/-- The witnesses: a level, a statement `(k, j)` proved at that level by stage `s`, and an output
`x`. -/
abbrev Wit := (ℕ × ℕ × ℕ) × ℕ × ℕ

/-- The test of the searching program with index `e`. -/
def Chk (c : Code) (e : ℕ) (w : Wit) : Prop :=
  (e < 2 ^ w.1.2.1 ∧ (Code.evaln w.2.1 c (Encodable.encode w.1)).isSome = true) ∧
  (2 ^ w.1.2.1 + 1 ≤ (seenList w.1.2.1 w.2.1).length + w.1.2.2) ∧
  (w.2.2 < 2 ^ w.1.2.1 + 1 ∧ ¬ Seen (2 ^ w.1.2.1) (w.2.1, w.2.2))

lemma primrec_chk (c : Code) : PrimrecRel (Chk c) := by
  have hw : Primrec fun p : ℕ × Wit => p.2 := Primrec.snd
  have hw1 : Primrec fun p : ℕ × Wit => p.2.1 := Primrec.fst.comp hw
  have hk : Primrec fun p : ℕ × Wit => 2 ^ p.2.1.2.1 :=
    primrec_two_pow.comp (Primrec.fst.comp (Primrec.snd.comp hw1))
  have hk0 : Primrec fun p : ℕ × Wit => p.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hw1)
  have hj : Primrec fun p : ℕ × Wit => p.2.1.2.2 := Primrec.snd.comp (Primrec.snd.comp hw1)
  have hs : Primrec fun p : ℕ × Wit => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp hw)
  have hx : Primrec fun p : ℕ × Wit => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp hw)
  have h1 : PrimrecPred fun p : ℕ × Wit => p.1 < 2 ^ p.2.1.2.1 :=
    Primrec.nat_lt.comp Primrec.fst hk
  have h2 : PrimrecPred fun p : ℕ × Wit =>
      (Code.evaln p.2.2.1 c (Encodable.encode p.2.1)).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((hs.pair (Primrec.const c)).pair (Primrec.encode.comp hw1)))) (Primrec.const true)
  have h3 : PrimrecPred fun p : ℕ × Wit =>
      2 ^ p.2.1.2.1 + 1 ≤ (seenList p.2.1.2.1 p.2.2.1).length + p.2.1.2.2 :=
    Primrec.nat_le.comp (Primrec.succ.comp hk)
      (Primrec.nat_add.comp (Primrec.list_length.comp (primrec_seenList.comp hk0 hs)) hj)
  have h4 : PrimrecPred fun p : ℕ × Wit => p.2.2.2 < 2 ^ p.2.1.2.1 + 1 :=
    Primrec.nat_lt.comp hx (Primrec.succ.comp hk)
  have h5 : PrimrecPred fun p : ℕ × Wit => ¬ Seen (2 ^ p.2.1.2.1) (p.2.2.1, p.2.2.2) :=
    (primrec_seen.comp hk (hs.pair hx)).not
  exact (h1.and h2).and (h3.and (h4.and h5))

open Classical in
/-- The program with index `e` tries the witnesses one after the other. -/
noncomputable def attempt (c : Code) (e n : ℕ) : Option ℕ :=
  (Encodable.decode (α := Wit) n).bind fun w => if Chk c e w then some w.2.2 else none

lemma primrec_attempt (c : Code) : Primrec₂ (attempt c) := by
  classical
  refine Primrec.option_bind (f := fun p : ℕ × ℕ => Encodable.decode (α := Wit) p.2)
    (g := fun (p : ℕ × ℕ) (w : Wit) => if Chk c p.1 w then some w.2.2 else none)
    (Primrec.decode.comp Primrec.snd) ?_
  refine Primrec.ite ?_ ?_ (Primrec.const none)
  · exact (primrec_chk c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  · exact Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

lemma attempt_spec {c : Code} {e n x : ℕ} (h : x ∈ attempt c e n) :
    ∃ w : Wit, Chk c e w ∧ w.2.2 = x := by
  unfold attempt at h
  obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at hw with hc
  exact ⟨w, hc, Option.some.inj hw⟩

/-- A program that performs the search with its own index. -/
lemma exists_search (c : Code) : ∃ e : ℕ, Code.eval (Denumerable.ofNat Code e) 0 =
    Nat.rfindOpt (attempt c e) := by
  have h : Partrec₂ fun (d : Code) (_ : ℕ) => Nat.rfindOpt (attempt c (Encodable.encode d)) := by
    refine Partrec.rfindOpt (f := fun (p : Code × ℕ) n => attempt c (Encodable.encode p.1) n) ?_
    exact ((primrec_attempt c).comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).to_comp
  obtain ⟨d, hd⟩ := Code.fixed_point₂ h
  exact ⟨Encodable.encode d, by rw [Denumerable.ofNat_encode, hd]⟩

/-! ### Counting -/

lemma simple_iff {k x : ℕ} : Simple k x ↔ ∃ s, Seen (2 ^ k) (s, x) := by
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hx
    exact ⟨s, e, Nat.size_le.1 he, hs⟩
  · rintro ⟨s, e, he, hs⟩
    exact ⟨e, Nat.size_le.2 he, Code.evaln_sound hs⟩

lemma seen_mono {m s s' y : ℕ} (h : s ≤ s') (hs : Seen m (s, y)) : Seen m (s', y) := by
  obtain ⟨d, hd, h1⟩ := hs
  exact ⟨d, hd, Code.evaln_mono h h1⟩

lemma finite_hard (k : ℕ) : {x : ℕ | x ≤ 2 ^ k ∧ ¬ Simple k x}.Finite :=
  (Set.finite_Iic (2 ^ k)).subset fun _ hx => hx.1

open Classical in
lemma count (k : ℕ) :
    ((Finset.range (2 ^ k + 1)).filter fun x => Simple k x).card + N k = 2 ^ k + 1 := by
  have h1 : N k = ((Finset.range (2 ^ k + 1)).filter fun x => ¬ Simple k x).card := by
    unfold N
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_range]

open Classical in
lemma seenList_card (k s : ℕ) : (seenList k s).length =
    ((Finset.range (2 ^ k + 1)).filter fun x => Seen (2 ^ k) (s, x)).card := by
  unfold seenList
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext x
  simp

lemma one_le (k : ℕ) : 1 ≤ N k := by
  classical
  have h1 : ((Finset.range (2 ^ k + 1)).filter fun x => Simple k x).card ≤ 2 ^ k := by
    let f : ℕ → ℕ := fun x => if h : Simple k x then h.choose else 0
    have hf : ∀ x, Simple k x → Nat.size (f x) ≤ k ∧
        x ∈ Code.eval (Denumerable.ofNat Code (f x)) 0 := by
      intro x hx
      simp only [f, dif_pos hx]
      exact hx.choose_spec
    have h2 := Finset.card_le_card_of_injOn (s := (Finset.range (2 ^ k + 1)).filter fun x =>
      Simple k x) (t := Finset.range (2 ^ k)) f
      (fun x hx => by
        have := (hf x (Finset.mem_filter.1 hx).2).1
        exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.size_le.1 this)))
      (fun x hx y hy hxy => by
        have h3 := (hf x (Finset.mem_filter.1 hx).2).2
        have h4 := (hf y (Finset.mem_filter.1 hy).2).2
        rw [← hxy] at h4
        exact Part.mem_unique h3 h4)
    simpa using h2
  have := count k
  omega

/-- If the statement proved is true, a successful test outputs a number of high complexity. -/
lemma chk_hard {c : Code} {e : ℕ} {w : Wit} (h : Chk c e w) (hj : w.1.2.2 ≤ N w.1.2.1) :
    ¬ Simple w.1.2.1 w.2.2 := by
  classical
  obtain ⟨-, h2, h3, h4⟩ := h
  intro hs
  rw [seenList_card] at h2
  have h5 := count w.1.2.1
  have hsub : ((Finset.range (2 ^ w.1.2.1 + 1)).filter fun x => Seen (2 ^ w.1.2.1) (w.2.1, x)) ⊆
      (Finset.range (2 ^ w.1.2.1 + 1)).filter fun x => Simple w.1.2.1 x := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, simple_iff.2 ⟨_, hx.2⟩⟩
  have h6 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h7 : w.2.2 ∈ (Finset.range (2 ^ w.1.2.1 + 1)).filter fun x => Simple w.1.2.1 x :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 h3, hs⟩
  rw [← h6] at h7
  exact h4 (Finset.mem_filter.1 h7).2

/-- If the exact statement is proved at some level, the test succeeds for some witness. -/
lemma exists_chk {c : Code} {e k l : ℕ} (he : e < 2 ^ k)
    (h : ∃ s, (Code.evaln s c (Encodable.encode (l, k, N k))).isSome = true) :
    ∃ w, Chk c e w := by
  classical
  obtain ⟨s, hs⟩ := h
  have h1 : ∃ s', ∀ x ∈ Finset.range (2 ^ k + 1), Simple k x → Seen (2 ^ k) (s', x) := by
    have h2 : ∀ x, ∃ s', Simple k x → Seen (2 ^ k) (s', x) := by
      intro x
      by_cases hx : Simple k x
      · obtain ⟨s', hs'⟩ := simple_iff.1 hx
        exact ⟨s', fun _ => hs'⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose g hg using h2
    exact ⟨(Finset.range (2 ^ k + 1)).sup g, fun x hx hx' => seen_mono (Finset.le_sup hx) (hg x hx')⟩
  obtain ⟨s', hs'⟩ := h1
  obtain ⟨x, hx1, hx2⟩ : ∃ x, x ≤ 2 ^ k ∧ ¬ Simple k x := by
    have h3 : {x : ℕ | x ≤ 2 ^ k ∧ ¬ Simple k x}.ncard ≠ 0 := by
      have := one_le k
      unfold N at this
      omega
    exact Set.nonempty_of_ncard_ne_zero h3
  refine ⟨((l, k, N k), max s s', x), ⟨he, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    have := Code.evaln_mono (le_max_left s s') hy
    show (Code.evaln (max s s') c (Encodable.encode (l, k, N k))).isSome = true
    rw [Option.mem_def.1 this]; rfl
  · show 2 ^ k + 1 ≤ (seenList k (max s s')).length + N k
    rw [seenList_card]
    have h5 := count k
    have hsub : ((Finset.range (2 ^ k + 1)).filter fun x => Simple k x) ⊆
        (Finset.range (2 ^ k + 1)).filter fun x => Seen (2 ^ k) (max s s', x) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, seen_mono (le_max_right _ _) (hs' y hy.1 hy.2)⟩
    have h6 := Finset.card_le_card hsub
    omega
  · show x < 2 ^ k + 1
    omega
  · intro h3
    exact hx2 (simple_iff.2 ⟨_, h3⟩)

lemma core (T : ℕ → Set (ℕ × ℕ)) (hT : REPred (fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2) ∈ T p.1)) :
    ∃ k₀, ∀ k ≥ k₀, (∃ l, (k, N k) ∈ T l) → ∃ l, ¬ Sound (T l) := by
  obtain ⟨c, hc⟩ := stage hT
  obtain ⟨e, he⟩ := exists_search c
  refine ⟨Nat.size e, fun k hk ⟨l, hl⟩ => ?_⟩
  obtain ⟨w, hw⟩ := exists_chk (l := l) (Nat.size_le.1 hk) ((hc (l, k, N k)).1 hl)
  have hdom : (Nat.rfindOpt (attempt c e)).Dom := by
    rw [Nat.rfindOpt_dom]
    refine ⟨Encodable.encode w, w.2.2, ?_⟩
    unfold attempt
    rw [Encodable.encodek, Option.bind_some, if_pos hw]
    rfl
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hx
  obtain ⟨v, hv, rfl⟩ := attempt_spec hn
  refine ⟨v.1.1, fun hs => ?_⟩
  have hmem : (v.1.2.1, v.1.2.2) ∈ T v.1.1 := (hc v.1).2 ⟨_, hv.1.2⟩
  refine chk_hard hv (hs _ _ hmem) ⟨e, Nat.size_le.2 hv.1.1, ?_⟩
  rw [he]; exact hx

end OMA.P373954

open OMA.P373954

theorem OMA.solution : type_of% @OMA.S_mo_373954.main := by
  refine ⟨one_le, fun T hT => ?_, fun k => ?_⟩
  · obtain ⟨k₀, h⟩ := core T hT
    refine ⟨k₀, fun k hk => ⟨h k hk, ?_, ?_⟩⟩
    · intro hs l hl
      obtain ⟨l', hl'⟩ := h k hk ⟨l, hl⟩
      exact hl' (hs l')
    · intro h0 hstep
      apply h k hk
      have key : ∀ l, l + 1 ≤ N k → (k, l + 1) ∈ T l := by
        intro l
        induction l with
        | zero => exact fun _ => h0
        | succ l ih => exact fun hl => hstep l (ih (by omega)) (by omega)
      have h1 := one_le k
      refine ⟨N k - 1, ?_⟩
      have := key (N k - 1) (by omega)
      rwa [Nat.sub_add_cancel h1] at this
  · refine ⟨{(k, N k)}, ?_, ?_, rfl⟩
    · have h : PrimrecPred fun p : ℕ × ℕ => p = (k, N k) :=
        Primrec.eq.comp Primrec.id (Primrec.const _)
      exact h.computablePred.to_re
    · intro k' j h
      have h1 : (k', j) = (k, N k) := h
      rw [Prod.mk.injEq] at h1
      rw [h1.1, h1.2]
