import OMAStatements.S_select_8th_of_16

open OMA.S_select_8th_of_16

namespace Sel816

abbrev Inj (v : ℕ → ℕ) : Prop := ∀ i j, v i = v j → i = j

/-! ### Paths of a comparison tree -/

def path (v : ℕ → ℕ) : DT ℕ → List Bool
  | .leaf _ => []
  | .cmp i j a b => if v i < v j then true :: path v a else false :: path v b

def paths : DT ℕ → Finset (List Bool)
  | .leaf _ => {[]}
  | .cmp _ _ a b => (paths a).image (List.cons true) ∪ (paths b).image (List.cons false)

theorem path_mem (v : ℕ → ℕ) (t : DT ℕ) : path v t ∈ paths t := by
  induction t with
  | leaf x => simp [path, paths]
  | cmp i j a b iha ihb =>
    simp only [path, paths]
    split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ iha)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ihb)

theorem paths_card (t : DT ℕ) : (paths t).card ≤ 2 ^ t.depth := by
  induction t with
  | leaf x => simp [paths, DT.depth]
  | cmp i j a b iha ihb =>
    simp only [paths, DT.depth, pow_succ]
    have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have h3 := Finset.card_union_le ((paths a).image (List.cons true)) ((paths b).image (List.cons false))
    have h4 : ((paths a).image (List.cons true)).card ≤ (paths a).card := Finset.card_image_le
    have h5 : ((paths b).image (List.cons false)).card ≤ (paths b).card := Finset.card_image_le
    omega

/-- a key that agrees with v and v' wherever these two agree follows their common path -/
theorem follow (v v' w : ℕ → ℕ) (h1 : ∀ a b, v a < v b → v' a < v' b → w a < w b)
    (h2 : ∀ a b, ¬ v a < v b → ¬ v' a < v' b → ¬ w a < w b) (t : DT ℕ) (h : path v t = path v' t) :
    t.run v = t.run v' ∧ t.run w = t.run v := by
  induction t with
  | leaf x => exact ⟨rfl, rfl⟩
  | cmp i j a b iha ihb =>
    simp only [path, DT.run] at h ⊢
    by_cases c : v i < v j <;> by_cases c' : v' i < v' j
    · rw [if_pos c, if_pos c'] at h
      rw [if_pos c, if_pos c', if_pos (h1 _ _ c c')]
      exact iha (List.cons.inj h).2
    · rw [if_pos c, if_neg c'] at h
      simp at h
    · rw [if_neg c, if_pos c'] at h
      simp at h
    · rw [if_neg c, if_neg c'] at h
      rw [if_neg c, if_neg c', if_neg (h2 _ _ c c')]
      exact ihb (List.cons.inj h).2

/-- positions with a key below the key of x -/
def low (n : ℕ) (v : ℕ → ℕ) (x : ℕ) : Finset ℕ := (Finset.range n).filter fun j => v j < v x

theorem sel_low {k n : ℕ} {t : DT ℕ} (ht : Selects k n t) (v : ℕ → ℕ) (hv : Inj v) :
    t.run v < n ∧ (low n v (t.run v)).card + 1 = k := by
  obtain ⟨h1, h2⟩ := ht v hv
  refine ⟨h1, ?_⟩
  rw [← h2]
  congr 1
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j
  simp [low]

/-- a path determines the set of positions below the selected one -/
theorem low_eq {k n : ℕ} {t : DT ℕ} (ht : Selects k n t) (v v' : ℕ → ℕ) (hv : Inj v) (hv' : Inj v')
    (h : path v t = path v' t) : low n v (t.run v) = low n v' (t.run v') := by
  have hr := (follow v v' v (fun _ _ a _ => a) (fun _ _ a _ => a) t h).1
  obtain ⟨-, c1⟩ := sel_low ht v hv
  obtain ⟨-, c2⟩ := sel_low ht v' hv'
  rw [← hr] at c2 ⊢
  set x := t.run v with hx
  let w : ℕ → ℕ := fun e => if v e < v x ∧ v' e < v' x then v e else if e = x then v x else v x + 1 + v e
  have wx : w x = v x := by simp [w]
  have wlow : ∀ e, w e < w x ↔ v e < v x ∧ v' e < v' x := by
    intro e
    rw [wx]
    simp only [w]
    split_ifs with a b
    · exact ⟨fun _ => a, fun _ => a.1⟩
    · exact ⟨fun q => absurd q (lt_irrefl _), fun q => absurd q a⟩
    · exact ⟨fun q => by omega, fun q => absurd q a⟩
  have hw : Inj w := by
    intro a b hab
    simp only [w] at hab
    split_ifs at hab with p q r s u z
    all_goals first
      | exact hv _ _ hab
      | exact hv _ _ (by omega)
      | (subst_vars; rfl)
  have h1 : ∀ a b, v a < v b → v' a < v' b → w a < w b := by
    intro a b p q
    by_cases hb : v b < v x ∧ v' b < v' x
    · have ha : v a < v x ∧ v' a < v' x := ⟨p.trans hb.1, q.trans hb.2⟩
      simp only [w, if_pos ha, if_pos hb]; exact p
    · by_cases hbx : b = x
      · subst hbx; exact (wlow a).2 ⟨p, q⟩
      · simp only [w, if_neg hb, if_neg hbx]
        split_ifs <;> omega
  have h2 : ∀ a b, ¬ v a < v b → ¬ v' a < v' b → ¬ w a < w b := by
    intro a b p q
    by_cases hab : a = b
    · subst hab; exact lt_irrefl _
    · have p' : v b < v a := lt_of_le_of_ne (not_lt.1 p) (fun e => hab (hv _ _ e.symm))
      have q' : v' b < v' a := lt_of_le_of_ne (not_lt.1 q) (fun e => hab (hv' _ _ e.symm))
      exact not_lt.2 (h1 b a p' q').le
  have hrw := (follow v v' w h1 h2 t h).2
  obtain ⟨-, c3⟩ := sel_low ht w hw
  rw [hrw, ← hx] at c3
  have s1 : low n w x ⊆ low n v x := by
    intro e he
    simp only [low, Finset.mem_filter] at he ⊢
    exact ⟨he.1, ((wlow e).1 he.2).1⟩
  have s2 : low n w x ⊆ low n v' x := by
    intro e he
    simp only [low, Finset.mem_filter] at he ⊢
    exact ⟨he.1, ((wlow e).1 he.2).2⟩
  rw [← Finset.eq_of_subset_of_card_le s1 (by omega), ← Finset.eq_of_subset_of_card_le s2 (by omega)]

/-! ### The adversary: many paths for one set of small positions -/

/-- keys that order all pairs as v0 does, except pairs inside C -/
def Q (v0 : ℕ → ℕ) (C : Finset ℕ) (v : ℕ → ℕ) : Prop :=
  Inj v ∧ ∀ i j, ¬ (i ∈ C ∧ j ∈ C) → (v i < v j ↔ v0 i < v0 j)

/-- C is an interval in the order of v0 -/
def Conv (v0 : ℕ → ℕ) (C : Finset ℕ) : Prop :=
  ∀ d, d ∉ C → (∀ c ∈ C, v0 d < v0 c) ∨ (∀ c ∈ C, v0 c < v0 d)

/-- any member of C can be made its largest one -/
theorem raise (v0 : ℕ → ℕ) (C : Finset ℕ) (h0 : Inj v0) (hc : Conv v0 C) (j : ℕ) (hj : j ∈ C) :
    ∃ v1, Q v0 C v1 ∧ Conv v1 C ∧ ∀ c ∈ C, c ≠ j → v1 c < v1 j := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image C v0 ⟨j, hj⟩
  have inC : ∀ c ∈ C, Equiv.swap j m c ∈ C := by
    intro c hcC
    by_cases h1 : c = j
    · subst h1; rwa [Equiv.swap_apply_left]
    · by_cases h2 : c = m
      · subst h2; rwa [Equiv.swap_apply_right]
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have outC : ∀ d, d ∉ C → Equiv.swap j m d = d := by
    intro d hd
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hd (e ▸ hj)) (fun e => hd (e ▸ hm))
  refine ⟨fun e => v0 (Equiv.swap j m e), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    exact (Equiv.swap j m).injective (h0 _ _ hab)
  · intro a b hab
    simp only
    by_cases ha : a ∈ C
    · have hb : b ∉ C := fun hb => hab ⟨ha, hb⟩
      rw [outC b hb]
      rcases hc b hb with h | h
      · have := h a ha; have := h _ (inC a ha); constructor <;> intro <;> omega
      · have := h a ha; have := h _ (inC a ha); constructor <;> intro <;> omega
    · rw [outC a ha]
      by_cases hb : b ∈ C
      · rcases hc a ha with h | h
        · have := h b hb; have := h _ (inC b hb); constructor <;> intro <;> omega
        · have := h b hb; have := h _ (inC b hb); constructor <;> intro <;> omega
      · rw [outC b hb]
  · intro d hd
    simp only [outC d hd]
    rcases hc d hd with h | h
    · exact Or.inl fun c hcC => h _ (inC c hcC)
    · exact Or.inr fun c hcC => h _ (inC c hcC)
  · intro c hcC hne
    simp only [Equiv.swap_apply_left]
    refine lt_of_le_of_ne (hmax _ (inC c hcC)) fun e => hne ?_
    exact (Equiv.swap j m).injective ((h0 _ _ e).trans (Equiv.swap_apply_left j m).symm)

/-- the state after the answer that j is larger than another member of C -/
theorem shrink (v0 : ℕ → ℕ) (C : Finset ℕ) (h0 : Inj v0) (hc : Conv v0 C) (i j : ℕ) (hi : i ∈ C) (hj : j ∈ C)
    (hij : i ≠ j) : ∃ v1, Inj v1 ∧ Conv v1 (C.erase j) ∧ ∀ v, Q v1 (C.erase j) v → Q v0 C v ∧ v i < v j := by
  obtain ⟨v1, ⟨q1, q2⟩, c1, hmax⟩ := raise v0 C h0 hc j hj
  refine ⟨v1, q1, ?_, ?_⟩
  · intro d hd
    by_cases hdj : d = j
    · subst hdj
      exact Or.inr fun c hcC => hmax c (Finset.mem_of_mem_erase hcC) (Finset.ne_of_mem_erase hcC)
    · have hd' : d ∉ C := fun h => hd (Finset.mem_erase.2 ⟨hdj, h⟩)
      rcases c1 d hd' with h | h
      · exact Or.inl fun c hcC => h c (Finset.mem_of_mem_erase hcC)
      · exact Or.inr fun c hcC => h c (Finset.mem_of_mem_erase hcC)
  · rintro v ⟨r1, r2⟩
    refine ⟨⟨r1, fun a b hab => ?_⟩, ?_⟩
    · rw [r2 a b fun h => hab ⟨Finset.mem_of_mem_erase h.1, Finset.mem_of_mem_erase h.2⟩]
      exact q2 a b hab
    · exact (r2 i j fun h => absurd rfl (Finset.ne_of_mem_erase h.2)).2 (hmax i hi hij)

theorem many (t : DT ℕ) : ∀ (v0 : ℕ → ℕ) (C : Finset ℕ), Inj v0 → Conv v0 C → C.Nonempty →
    (∀ v, Q v0 C v → t.run v ∈ C ∧ ∀ c ∈ C, v (t.run v) ≤ v c) →
    ∃ S : Finset (List Bool), 2 ^ (C.card - 1) ≤ S.card ∧ ∀ p ∈ S, ∃ v, Q v0 C v ∧ path v t = p := by
  induction t with
  | leaf x =>
    intro v0 C h0 hc hne hrun
    have hself : Q v0 C v0 := ⟨h0, fun _ _ _ => Iff.rfl⟩
    have hx : x ∈ C := (hrun v0 hself).1
    have h1 : C.card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun c hcC => ?_⟩⟩
      by_contra hcx
      obtain ⟨v1, q, -, hmax⟩ := raise v0 C h0 hc x hx
      have a := (hrun v1 q).2 c hcC
      have b := hmax c hcC hcx
      simp only [DT.run] at a
      omega
    refine ⟨{[]}, by simp [h1], fun p hp => ⟨v0, hself, ?_⟩⟩
    rw [Finset.mem_singleton.1 hp]; rfl
  | cmp i j a b iha ihb =>
    intro v0 C h0 hc hne hrun
    by_cases hij : i ∈ C ∧ j ∈ C ∧ i ≠ j
    · obtain ⟨hi, hj, hne'⟩ := hij
      obtain ⟨v1, i1, c1, s1⟩ := shrink v0 C h0 hc i j hi hj hne'
      obtain ⟨v2, i2, c2, s2⟩ := shrink v0 C h0 hc j i hj hi hne'.symm
      obtain ⟨S1, n1, p1⟩ := iha v1 (C.erase j) i1 c1 ⟨i, Finset.mem_erase.2 ⟨hne', hi⟩⟩ (by
        intro v hv
        obtain ⟨q, lt⟩ := s1 v hv
        have h := hrun v q
        simp only [DT.run, if_pos lt] at h
        refine ⟨Finset.mem_erase.2 ⟨fun e => ?_, h.1⟩, fun c hcC => h.2 c (Finset.mem_of_mem_erase hcC)⟩
        have := h.2 i hi
        rw [e] at this
        omega)
      obtain ⟨S2, n2, p2⟩ := ihb v2 (C.erase i) i2 c2 ⟨j, Finset.mem_erase.2 ⟨hne'.symm, hj⟩⟩ (by
        intro v hv
        obtain ⟨q, lt⟩ := s2 v hv
        have h := hrun v q
        simp only [DT.run, if_neg (not_lt.2 lt.le)] at h
        refine ⟨Finset.mem_erase.2 ⟨fun e => ?_, h.1⟩, fun c hcC => h.2 c (Finset.mem_of_mem_erase hcC)⟩
        have := h.2 j hj
        rw [e] at this
        omega)
      rw [Finset.card_erase_of_mem hj] at n1
      rw [Finset.card_erase_of_mem hi] at n2
      have h2 : 2 ≤ C.card := Finset.one_lt_card.2 ⟨i, hi, j, hj, hne'⟩
      refine ⟨S1.image (List.cons true) ∪ S2.image (List.cons false), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective,
          Finset.card_image_of_injective _ List.cons_injective]
        · have e : C.card - 1 = (C.card - 1 - 1) + 1 := by omega
          rw [e, pow_succ]; omega
        · rw [Finset.disjoint_left]
          intro p hp hp'
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨_, _, h⟩ := Finset.mem_image.1 hp'
          simp at h
      · intro p hp
        rcases Finset.mem_union.1 hp with hp | hp
        · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨v, hv, e⟩ := p1 p' hp'
          exact ⟨v, (s1 v hv).1, by simp only [path, if_pos (s1 v hv).2, e]⟩
        · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨v, hv, e⟩ := p2 p' hp'
          exact ⟨v, (s2 v hv).1, by simp only [path, if_neg (not_lt.2 (s2 v hv).2.le), e]⟩
    · -- the answer is the same for all keys of the state
      have same : ∀ v, Q v0 C v → (v i < v j ↔ v0 i < v0 j) := by
        intro v hv
        by_cases e : i = j
        · subst e; simp
        · exact hv.2 i j fun h => hij ⟨h.1, h.2, e⟩
      by_cases c : v0 i < v0 j
      · obtain ⟨S, n1, p1⟩ := iha v0 C h0 hc hne (fun v hv => by
          have h := hrun v hv
          simpa only [DT.run, if_pos ((same v hv).2 c)] using h)
        refine ⟨S.image (List.cons true), ?_, ?_⟩
        · rwa [Finset.card_image_of_injective _ List.cons_injective]
        · intro p hp
          obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨v, hv, e⟩ := p1 p' hp'
          exact ⟨v, hv, by simp only [path, if_pos ((same v hv).2 c), e]⟩
      · obtain ⟨S, n1, p1⟩ := ihb v0 C h0 hc hne (fun v hv => by
          have h := hrun v hv
          simpa only [DT.run, if_neg (fun q => c ((same v hv).1 q))] using h)
        refine ⟨S.image (List.cons false), ?_, ?_⟩
        · rwa [Finset.card_image_of_injective _ List.cons_injective]
        · intro p hp
          obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨v, hv, e⟩ := p1 p' hp'
          exact ⟨v, hv, by simp only [path, if_neg (fun q => c ((same v hv).1 q)), e]⟩

/-! ### Counting -/

/-- key with the positions of A first, then the other positions below n, then the rest -/
def start (n : ℕ) (A : Finset ℕ) (e : ℕ) : ℕ := if e ∈ A then e else n + e

theorem one_set {k n : ℕ} {t : DT ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ht : Selects k n t) (A : Finset ℕ)
    (hA : A ⊆ Finset.range n) (hAc : A.card = k - 1) :
    ∃ S : Finset (List Bool), 2 ^ (n - k) ≤ S.card ∧
      ∀ p ∈ S, ∃ v, Inj v ∧ low n v (t.run v) = A ∧ path v t = p := by
  have hAn : ∀ a ∈ A, a < n := fun a ha => Finset.mem_range.1 (hA ha)
  set C := Finset.range n \ A with hC
  have hCc : C.card = n - (k - 1) := by rw [hC, Finset.card_sdiff_of_subset hA, Finset.card_range, hAc]
  have memC : ∀ c, c ∈ C ↔ c < n ∧ c ∉ A := fun c => by simp [hC]
  have h0 : Inj (start n A) := by
    intro a b hab
    simp only [start] at hab
    split_ifs at hab with p q q
    · exact hab
    · have := hAn a p; omega
    · have := hAn b q; omega
    · omega
  have hc : Conv (start n A) C := by
    intro d hd
    by_cases hdA : d ∈ A
    · refine Or.inl fun c hcC => ?_
      have := hAn d hdA
      simp only [start, if_pos hdA, if_neg ((memC c).1 hcC).2]; omega
    · refine Or.inr fun c hcC => ?_
      have h1 : ¬ d < n := fun h => hd ((memC d).2 ⟨h, hdA⟩)
      have := ((memC c).1 hcC).1
      simp only [start, if_neg hdA, if_neg ((memC c).1 hcC).2]; omega
  have key : ∀ v, Q (start n A) C v → low n v (t.run v) = A ∧ t.run v ∈ C := by
    rintro v ⟨q1, q2⟩
    obtain ⟨r1, r2⟩ := sel_low ht v q1
    have below : ∀ a ∈ A, ∀ c ∈ C, v a < v c := by
      intro a ha c hcC
      refine (q2 a c fun h => ((memC a).1 h.1).2 ha).2 ?_
      have := hAn a ha
      simp only [start, if_pos ha, if_neg ((memC c).1 hcC).2]; omega
    have hx : t.run v ∉ A := by
      intro hx
      have hs : low n v (t.run v) ⊆ A.erase (t.run v) := by
        intro e he
        simp only [low, Finset.mem_filter, Finset.mem_range] at he
        refine Finset.mem_erase.2 ⟨fun h => ?_, ?_⟩
        · rw [h] at he; exact lt_irrefl _ he.2
        · by_contra heA
          have := below _ hx e ((memC e).2 ⟨he.1, heA⟩)
          omega
      have h1 := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem hx] at h1
      have h2 : 0 < A.card := Finset.card_pos.2 ⟨_, hx⟩
      omega
    have hxC : t.run v ∈ C := (memC _).2 ⟨r1, hx⟩
    refine ⟨(Finset.eq_of_subset_of_card_le ?_ (by omega)).symm, hxC⟩
    intro a ha
    exact Finset.mem_filter.2 ⟨hA ha, below a ha _ hxC⟩
  obtain ⟨S, n1, p1⟩ := many t (start n A) C h0 hc (Finset.card_pos.1 (by omega)) (by
    intro v hv
    obtain ⟨k1, k2⟩ := key v hv
    refine ⟨k2, fun c hcC => ?_⟩
    by_contra hlt
    have : c ∈ low n v (t.run v) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 ((memC c).1 hcC).1, not_le.1 hlt⟩
    rw [k1] at this
    exact ((memC c).1 hcC).2 this)
  refine ⟨S, ?_, fun p hp => ?_⟩
  · have e : C.card - 1 = n - k := by omega
    rwa [e] at n1
  · obtain ⟨v, hv, e⟩ := p1 p hp
    exact ⟨v, hv.1, (key v hv).1, e⟩

theorem bound (k n : ℕ) (t : DT ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (ht : Selects k n t) :
    n.choose (k - 1) * 2 ^ (n - k) ≤ 2 ^ t.depth := by
  classical
  let F : Finset ℕ → Finset (List Bool) := fun A =>
    (paths t).filter fun p => ∃ v, Inj v ∧ low n v (t.run v) = A ∧ path v t = p
  have hF : ∀ A ∈ (Finset.range n).powersetCard (k-1), 2 ^ (n - k) ≤ (F A).card := by
    intro A hA
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hA
    obtain ⟨S, n1, p1⟩ := one_set hk hkn ht A h1 h2
    refine n1.trans (Finset.card_le_card fun p hp => ?_)
    obtain ⟨v, a, b, c⟩ := p1 p hp
    exact Finset.mem_filter.2 ⟨c ▸ path_mem v t, v, a, b, c⟩
  have hd : (((Finset.range n).powersetCard (k-1) : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint F := by
    intro A _ B _ hAB
    refine Finset.disjoint_left.2 fun p hp hp' => hAB ?_
    obtain ⟨-, v, a, b, c⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, v', a', b', c'⟩ := Finset.mem_filter.1 hp'
    rw [← b, ← b']
    exact low_eq ht v v' a a' (c.trans c'.symm)
  calc n.choose (k-1) * 2 ^ (n-k)
      = ∑ _A ∈ (Finset.range n).powersetCard (k-1), 2 ^ (n-k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ A ∈ (Finset.range n).powersetCard (k-1), (F A).card := Finset.sum_le_sum hF
    _ = (((Finset.range n).powersetCard (k-1)).biUnion F).card := (Finset.card_biUnion hd).symm
    _ ≤ (paths t).card := Finset.card_le_card (Finset.biUnion_subset.2 fun A _ => Finset.filter_subset _ _)
    _ ≤ 2 ^ t.depth := paths_card t

end Sel816

theorem OMA.solution : type_of% @OMA.S_select_8th_of_16.main := by
  refine ⟨fun k n t h1 h2 ht => Sel816.bound k n t h1 h2 ht, fun t ht => ?_⟩
  have h := Sel816.bound 8 16 t (by norm_num) (by norm_num) ht
  have e : (16 : ℕ).choose (8 - 1) = 11440 := by decide +kernel
  rw [e] at h
  by_contra hlt
  have h2 : 2 ^ t.depth ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h h2
  omega
