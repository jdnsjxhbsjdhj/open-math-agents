import OMAStatements.S_sort_25_elements

open OMA.S_sort_25_elements

namespace Sort25

/-! ### Lower bound: counting leaves -/

def leaves {α : Type} : DT α → List α
  | .leaf x => [x]
  | .cmp _ _ a b => leaves a ++ leaves b

theorem run_mem {α : Type} (v : ℕ → ℕ) (t : DT α) : t.run v ∈ leaves t := by
  induction t with
  | leaf x => simp [DT.run, leaves]
  | cmp i j a b iha ihb =>
    simp only [DT.run, leaves, List.mem_append]
    split_ifs
    · exact Or.inl iha
    · exact Or.inr ihb

theorem leaves_length {α : Type} (t : DT α) : (leaves t).length ≤ 2 ^ t.depth := by
  induction t with
  | leaf x => simp [leaves, DT.depth]
  | cmp i j a b iha ihb =>
    simp only [leaves, List.length_append, DT.depth, pow_succ]
    have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- a permutation of the first n positions as a key assignment -/
def key {n : ℕ} (s : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then (s ⟨i, h⟩).1 else i

theorem key_inj {n : ℕ} (s : Equiv.Perm (Fin n)) (i j : ℕ) (h : key s i = key s j) : i = j := by
  unfold key at h
  split_ifs at h with h1 h2 h2
  · have := s.injective (Fin.ext h)
    simpa using this
  · have := (s ⟨i, h1⟩).2; omega
  · have := (s ⟨j, h2⟩).2; omega
  · exact h

theorem lower (n : ℕ) (t : DT (List ℕ)) (ht : Sorts n t) : n.factorial ≤ 2 ^ t.depth := by
  have hinj : Function.Injective (fun s : Equiv.Perm (Fin n) => t.run (key s)) := by
    intro s s' h
    obtain ⟨p1, q1⟩ := ht (key s) (key_inj s)
    obtain ⟨p2, q2⟩ := ht (key s') (key_inj s')
    simp only at h
    rw [← h] at q2
    set l := t.run (key s) with hl
    -- both keys send the k-th entry of l to k
    have pos : ∀ r : Equiv.Perm (Fin n), l.Pairwise (fun i j => key r i < key r j) →
        l.map (key r) = List.range n := by
      intro r hr
      have h1 : (l.map (key r)).Pairwise (· < ·) := List.pairwise_map.2 hr
      have h2 : (l.map (key r)).Perm (List.range n) := by
        refine (p1.map (key r)).trans ?_
        refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 ?_
        · exact List.nodup_range.map (fun a b hab => key_inj r a b hab)
        · intro y
          simp only [List.mem_map, List.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩
            simp only [key, hi, dite_true]; exact (r ⟨i, hi⟩).2
          · intro hy
            refine ⟨(r.symm ⟨y, hy⟩).1, (r.symm ⟨y, hy⟩).2, ?_⟩
            simp [key]
      exact h2.eq_of_pairwise (fun a b _ _ h3 h4 => by omega) h1 List.pairwise_lt_range
    have e := (pos s q1).trans (pos s' q2).symm
    have e' := List.map_inj_left.1 e
    ext i
    have := e' i.1 (p1.mem_iff.2 (List.mem_range.2 i.2))
    simpa [key] using this
  have h1 : Fintype.card (Equiv.Perm (Fin n)) ≤ (leaves t).toFinset.card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn _ (fun s _ => by simpa using run_mem (key s) t) hinj.injOn
  rw [Fintype.card_perm, Fintype.card_fin] at h1
  exact h1.trans ((List.toFinset_card_le _).trans (leaves_length t))

/-! ### Upper bound: merge insertion -/

def bind {α β : Type} : DT α → (α → DT β) → DT β
  | .leaf x, f => f x
  | .cmp i j a b, f => .cmp i j (bind a f) (bind b f)

theorem run_bind {α β : Type} (v : ℕ → ℕ) (t : DT α) (f : α → DT β) :
    (bind t f).run v = (f (t.run v)).run v := by
  induction t with
  | leaf x => rfl
  | cmp i j a b iha ihb =>
    simp only [bind, DT.run]
    split_ifs
    · exact iha
    · exact ihb

theorem depth_bind {α β : Type} (t : DT α) (f : α → DT β) (B : ℕ) (h : ∀ x ∈ leaves t, (f x).depth ≤ B) :
    (bind t f).depth ≤ t.depth + B := by
  induction t with
  | leaf x => simpa [bind, DT.depth] using h x (by simp [leaves])
  | cmp i j a b iha ihb =>
    have h1 := iha (fun x hx => h x (by simp [leaves, hx]))
    have h2 := ihb (fun x hx => h x (by simp [leaves, hx]))
    simp only [bind, DT.depth]
    omega

theorem leaves_bind {α β : Type} (t : DT α) (f : α → DT β) (y : β) (h : y ∈ leaves (bind t f)) :
    ∃ x ∈ leaves t, y ∈ leaves (f x) := by
  induction t with
  | leaf x => exact ⟨x, by simp [leaves], h⟩
  | cmp i j a b iha ihb =>
    simp only [bind, leaves, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, h1, h2⟩ := iha h; exact ⟨x, by simp [leaves, h1], h2⟩
    · obtain ⟨x, h1, h2⟩ := ihb h; exact ⟨x, by simp [leaves, h1], h2⟩

/-- binary insertion of x into a sorted list, with at most k comparisons -/
def ins (x : ℕ) : ℕ → List ℕ → DT (List ℕ)
  | 0, l => .leaf (x :: l)
  | k+1, l => match l.drop (l.length / 2) with
    | [] => .leaf (x :: l)
    | y :: B => .cmp x y (bind (ins x k (l.take (l.length / 2))) fun A' => .leaf (A' ++ y :: B))
        (bind (ins x k B) fun B' => .leaf (l.take (l.length / 2) ++ y :: B'))

theorem ins_depth (x k : ℕ) : ∀ l, (ins x k l).depth ≤ k := by
  induction k with
  | zero => intro l; simp [ins, DT.depth]
  | succ k ih =>
    intro l
    rw [ins]
    split
    · simp [DT.depth]
    · next y B h =>
      simp only [DT.depth]
      have h1 := depth_bind (ins x k (l.take (l.length / 2))) (fun A' => DT.leaf (A' ++ y :: B)) 0
        (fun _ _ => by simp [DT.depth])
      have h2 := depth_bind (ins x k B) (fun B' => DT.leaf (l.take (l.length / 2) ++ y :: B')) 0
        (fun _ _ => by simp [DT.depth])
      have h3 := ih (l.take (l.length / 2))
      have h4 := ih B
      omega

abbrev Sd (v : ℕ → ℕ) (l : List ℕ) : Prop := l.Pairwise (fun i j => v i < v j)

theorem ins_spec (v : ℕ → ℕ) (x k : ℕ) : ∀ l, Sd v l → (∀ y ∈ l, v y ≠ v x) → l.length < 2 ^ k →
    ((ins x k l).run v).Perm (x :: l) ∧ Sd v ((ins x k l).run v) := by
  induction k with
  | zero =>
    intro l _ _ h
    have : l = [] := List.length_eq_zero_iff.1 (by simpa using h)
    subst this; simp [ins, DT.run]
  | succ k ih =>
    intro l hs hx hl
    rw [ins]
    have hd := List.take_append_drop (l.length / 2) l
    have hlen : (l.take (l.length / 2)).length = l.length / 2 := by rw [List.length_take]; omega
    split
    · next h =>
      have h0 := congrArg List.length h
      rw [List.length_drop] at h0
      simp only [List.length_nil] at h0
      have : l = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simp [DT.run]
    · next y B h =>
      have hB := congrArg List.length h
      rw [List.length_drop, List.length_cons] at hB
      rw [h] at hd
      generalize l.take (l.length / 2) = A at hd hlen ⊢
      have hs' := hs
      rw [← hd] at hs'
      obtain ⟨sA, sB, sAB⟩ := List.pairwise_append.1 hs'
      obtain ⟨sy, sB⟩ := List.pairwise_cons.1 sB
      rw [pow_succ] at hl
      have mA : ∀ z ∈ A, z ∈ l := fun z hz => by rw [← hd]; simp [hz]
      have mB : ∀ z ∈ B, z ∈ l := fun z hz => by rw [← hd]; simp [hz]
      have my : y ∈ l := by rw [← hd]; simp
      simp only [DT.run]
      split_ifs with hc
      · obtain ⟨p1, p2⟩ := ih A sA (fun z hz => hx z (mA z hz)) (by omega)
        rw [run_bind]
        simp only [DT.run]
        constructor
        · rw [← hd]; exact p1.append_right _
        · refine List.pairwise_append.2 ⟨p2, List.pairwise_cons.2 ⟨sy, sB⟩, fun a ha b hb => ?_⟩
          rcases List.mem_cons.1 (p1.mem_iff.1 ha) with rfl | ha
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact hc
            · exact hc.trans (sy b hb)
          · exact sAB a ha b hb
      · obtain ⟨p1, p2⟩ := ih B sB (fun z hz => hx z (mB z hz)) (by omega)
        have hc' : v y < v x := lt_of_le_of_ne (not_lt.1 hc) (hx y my)
        rw [run_bind]
        simp only [DT.run]
        constructor
        · rw [← hd]
          refine ((p1.cons y).append_left A).trans ?_
          refine ((List.Perm.swap x y B).append_left A).trans ?_
          exact List.perm_middle
        · refine List.pairwise_append.2 ⟨sA, List.pairwise_cons.2 ⟨fun b hb => ?_, p2⟩, fun a ha b hb => ?_⟩
          · rcases List.mem_cons.1 (p1.mem_iff.1 hb) with rfl | hb
            · exact hc'
            · exact sy b hb
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact sAB a ha _ (by simp)
            · rcases List.mem_cons.1 (p1.mem_iff.1 hb) with rfl | hb
              · exact (sAB a ha y (by simp)).trans hc'
              · exact sAB a ha b (by simp [hb])

/-- insert b i below a i, for the listed pairs (i, allowed number of comparisons) -/
def loop (as bs : List ℕ) : List (ℕ × ℕ) → List ℕ → DT (List ℕ)
  | [], S => .leaf S
  | (i, k) :: r, S =>
      bind (ins (bs.getD i 0) k (S.takeWhile fun y => decide (as[i]? ≠ some y))) fun P =>
        loop as bs r (P ++ S.dropWhile fun y => decide (as[i]? ≠ some y))

theorem loop_depth (as bs : List ℕ) (r : List (ℕ × ℕ)) : ∀ S, (loop as bs r S).depth ≤ (r.map Prod.snd).sum := by
  induction r with
  | nil => intro S; simp [loop, DT.depth]
  | cons p r ih =>
    intro S
    obtain ⟨i, k⟩ := p
    rw [loop, List.map_cons, List.sum_cons]
    refine (depth_bind _ _ _ (fun x _ => ih _)).trans ?_
    exact Nat.add_le_add_right (ins_depth _ _ _) _

def okTasks : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (i, k) :: r, c => i + c < 2 ^ k ∧ okTasks r (c+1)

theorem step_spec (v : ℕ → ℕ) (hv : ∀ i j, v i = v j → i = j) (as D S : List ℕ) (i k x : ℕ)
    (has : Sd v as) (hS : Sd v S) (hp : S.Perm (as ++ D)) (hx : x ∉ S) (hi : i ≤ as.length)
    (hxa : ∀ a, as[i]? = some a → v x < v a) (hk : i + D.length < 2 ^ k) :
    let R := (ins x k (S.takeWhile fun y => decide (as[i]? ≠ some y))).run v ++
      S.dropWhile fun y => decide (as[i]? ≠ some y)
    R.Perm (as ++ (D ++ [x])) ∧ Sd v R := by
  intro R
  have hd : (S.takeWhile fun y => decide (as[i]? ≠ some y)) ++
      (S.dropWhile fun y => decide (as[i]? ≠ some y)) = S := List.takeWhile_append_dropWhile
  have hq : ∀ y Q', (S.dropWhile fun y => decide (as[i]? ≠ some y)) = y :: Q' → as[i]? = some y := by
    intro y Q' h
    have := List.head?_dropWhile_not (fun y => decide (as[i]? ≠ some y)) S
    rw [h] at this
    simpa using this
  have hall : ∀ y ∈ S.takeWhile (fun y => decide (as[i]? ≠ some y)), as[i]? ≠ some y := by
    intro y hy
    simpa using List.mem_takeWhile_imp hy
  set P := S.takeWhile fun y => decide (as[i]? ≠ some y) with hP
  set Q := S.dropWhile fun y => decide (as[i]? ≠ some y) with hQ
  have hS' := hS
  rw [← hd] at hS'
  obtain ⟨sP, sQ, sPQ⟩ := List.pairwise_append.1 hS'
  have mP : ∀ y ∈ P, y ∈ S := fun y hy => by rw [← hd]; simp [hy]
  have mQ : ∀ y ∈ Q, y ∈ S := fun y hy => by rw [← hd]; simp [hy]
  have xQ : ∀ y ∈ Q, v x < v y := by
    intro y hy
    cases hQ' : Q with
    | nil => rw [hQ'] at hy; simp at hy
    | cons z Q' =>
      have h1 := hxa z (hq z Q' hQ')
      rw [hQ'] at hy sQ
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h1.trans ((List.pairwise_cons.1 sQ).1 y hy)
  have hlen : P.length < 2 ^ k := by
    refine lt_of_le_of_lt ?_ hk
    have hsub : P ⊆ as.take i ++ D := by
      intro y hy
      rcases List.mem_append.1 (hp.mem_iff.1 (mP y hy)) with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
        refine List.mem_append_left _ ?_
        rcases Nat.lt_or_ge j i with hji | hji
        · exact List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
        · exfalso
          have hil : i < as.length := by omega
          have hai : as[i]? = some as[i] := List.getElem?_eq_getElem hil
          have hne : i ≠ j := by
            rintro rfl
            exact hall _ hy hai
          have h1 : v as[i] < v as[j] := List.pairwise_iff_getElem.1 has i j hil hj (by omega)
          have h2 : as[i] ∈ S := hp.mem_iff.2 (List.mem_append_left _ (List.getElem_mem hil))
          rw [← hd] at h2
          rcases List.mem_append.1 h2 with h2 | h2
          · exact hall _ h2 hai
          · have := sPQ _ hy _ h2; omega
      · exact List.mem_append_right _ h
    have hnd : P.Nodup := sP.imp (fun h => by rintro rfl; exact lt_irrefl _ h)
    have := (List.subperm_of_subset hnd hsub).length_le
    rw [List.length_append, List.length_take] at this
    omega
  obtain ⟨p1, p2⟩ := ins_spec v x k P sP (fun y hy h => hx (hv _ _ h ▸ mP y hy)) hlen
  constructor
  · have h1 : R.Perm (x :: S) := by
      have := p1.append_right Q
      rwa [List.cons_append, hd] at this
    refine h1.trans ((hp.cons x).trans ?_)
    rw [← List.append_assoc]
    exact (List.perm_append_singleton x (as ++ D)).symm
  · refine List.pairwise_append.2 ⟨p2, sQ, fun a ha b hb => ?_⟩
    rcases List.mem_cons.1 (p1.mem_iff.1 ha) with rfl | ha
    · exact xQ b hb
    · exact sPQ a ha b hb

theorem loop_spec (v : ℕ → ℕ) (hv : ∀ i j, v i = v j → i = j) (as bs : List ℕ) (has : Sd v as)
    (hb : ∀ i a, as[i]? = some a → v (bs.getD i 0) < v a) (r : List (ℕ × ℕ)) :
    ∀ D S, Sd v S → S.Perm (as ++ D) → (as ++ (D ++ r.map fun p => bs.getD p.1 0)).Nodup →
      (∀ p ∈ r, p.1 ≤ as.length) → okTasks r D.length →
      ((loop as bs r S).run v).Perm (as ++ (D ++ r.map fun p => bs.getD p.1 0)) ∧ Sd v ((loop as bs r S).run v) := by
  induction r with
  | nil => intro D S hS hp _ _ _; simpa [loop, DT.run] using ⟨hp, hS⟩
  | cons p r ih =>
    intro D S hS hp hnd hi hk
    obtain ⟨i, k⟩ := p
    have hx : bs.getD i 0 ∉ S := by
      intro h
      have h1 := hp.mem_iff.1 h
      rw [← List.append_assoc] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ h1 _ (by simp) rfl
    obtain ⟨q1, q2⟩ := step_spec v hv as D S i k (bs.getD i 0) has hS hp hx (hi (i, k) (by simp))
      (hb i) hk.1
    rw [loop, run_bind]
    have := ih (D ++ [bs.getD i 0]) _ q2 q1 (by simpa using hnd) (fun p hp => hi p (by simp [hp]))
      (by simpa using hk.2)
    simpa using this

/-- compare neighbours; result: pairs (larger, smaller) and the unpaired rest -/
def pairUp : List ℕ → DT (List (ℕ × ℕ) × List ℕ)
  | [] => .leaf ([], [])
  | [x] => .leaf ([], [x])
  | x :: y :: r => bind (.cmp x y (.leaf (y, x)) (.leaf (x, y))) fun p =>
      bind (pairUp r) fun q => .leaf (p :: q.1, q.2)

theorem pairUp_leaves : ∀ l, (pairUp l).depth ≤ l.length / 2 ∧
    ∀ q ∈ leaves (pairUp l), q.1.length = l.length / 2
  | [] => by simp [pairUp, DT.depth, leaves]
  | [x] => by simp [pairUp, DT.depth, leaves]
  | x :: y :: r => by
    obtain ⟨h1, h2⟩ := pairUp_leaves r
    have e : (x :: y :: r).length / 2 = r.length / 2 + 1 := by simp only [List.length_cons]; omega
    rw [e]
    constructor
    · rw [pairUp]
      have := depth_bind (DT.cmp x y (DT.leaf (y, x)) (DT.leaf (x, y)))
        (fun p => bind (pairUp r) fun q => DT.leaf (p :: q.1, q.2)) (r.length / 2) (fun p _ =>
          (depth_bind (pairUp r) (fun q => DT.leaf (p :: q.1, q.2)) 0 (fun _ _ => by simp [DT.depth])).trans
            (by simpa using h1))
      simp only [DT.depth] at this ⊢
      omega
    · intro q hq
      rw [pairUp] at hq
      obtain ⟨p, _, hq⟩ := leaves_bind _ _ _ hq
      obtain ⟨q', hq', hq⟩ := leaves_bind _ _ _ hq
      simp only [leaves, List.mem_singleton] at hq
      rw [hq, List.length_cons, h2 q' hq']

theorem pairUp_spec (v : ℕ → ℕ) (hv : ∀ i j, v i = v j → i = j) : ∀ l, l.Nodup →
    let q := (pairUp l).run v
    (q.1.map Prod.fst ++ (q.1.map Prod.snd ++ q.2)).Perm l ∧ (∀ p ∈ q.1, v p.2 < v p.1) ∧
      q.1.length = l.length / 2 ∧ q.2.length = l.length % 2
  | [], _ => by simp [pairUp, DT.run]
  | [x], _ => by simp [pairUp, DT.run]
  | x :: y :: r, h => by
    have h' : r.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 h).2).2
    have hxy : x ≠ y := fun e => (List.nodup_cons.1 h).1 (by simp [e])
    obtain ⟨h1, h2, h3, h4⟩ := pairUp_spec v hv r h'
    have key : ∀ a b : ℕ, v b < v a → [a, b].Perm [x, y] →
        let q := (((a, b) :: ((pairUp r).run v).1, ((pairUp r).run v).2) : List (ℕ × ℕ) × List ℕ)
        (q.1.map Prod.fst ++ (q.1.map Prod.snd ++ q.2)).Perm (x :: y :: r) ∧ (∀ p ∈ q.1, v p.2 < v p.1) ∧
          q.1.length = (x :: y :: r).length / 2 ∧ q.2.length = (x :: y :: r).length % 2 := by
      intro a b hab hp q
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [q, List.map_cons, List.cons_append]
        have e1 := List.perm_middle (a := b) (l₁ := ((pairUp r).run v).1.map Prod.fst)
          (l₂ := ((pairUp r).run v).1.map Prod.snd ++ ((pairUp r).run v).2)
        refine (e1.cons a).trans (((h1.cons b).cons a).trans ?_)
        exact hp.append_right r
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hab
        · exact h2 p hp
      · simp only [q, List.length_cons, h3]; omega
      · simp only [q, List.length_cons, h4]; omega
    intro q
    have hq : q = (if v x < v y then ((y, x) :: ((pairUp r).run v).1, ((pairUp r).run v).2)
        else ((x, y) :: ((pairUp r).run v).1, ((pairUp r).run v).2)) := by
      simp only [q, pairUp, run_bind, DT.run]
      split_ifs <;> rfl
    rw [hq]
    split_ifs with hc
    · exact key y x hc (List.Perm.swap x y [])
    · exact key x y (lt_of_le_of_ne (not_lt.1 hc) (fun e => hxy (hv _ _ e.symm))) (List.Perm.refl _)

/-- the smaller partner -/
def partner (ps : List (ℕ × ℕ)) (a : ℕ) : ℕ := ((ps.find? fun p => p.1 == a).map Prod.snd).getD 0

theorem partner_eq (ps : List (ℕ × ℕ)) (h : (ps.map Prod.fst).Nodup) (p : ℕ × ℕ) (hp : p ∈ ps) :
    partner ps p.1 = p.2 := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hq : q.1 = p.1
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp [partner]
      · exact (h.1 (hq ▸ List.mem_map_of_mem hp)).elim
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact (hq rfl).elim
      · have := ih h.2 hp
        simpa [partner, List.find?_cons, hq] using this

/-- merge insertion with a prescribed insertion schedule for each level -/
def mi : List (List (ℕ × ℕ)) → List ℕ → DT (List ℕ)
  | [], l => .leaf l
  | s :: ss, l => bind (pairUp l) fun q => bind (mi ss (q.1.map Prod.fst)) fun as =>
      loop as (as.map (partner q.1) ++ q.2) s ((as.map (partner q.1) ++ q.2).getD 0 0 :: as)

def cost : List (List (ℕ × ℕ)) → ℕ → ℕ
  | [], _ => 0
  | s :: ss, n => n / 2 + (cost ss (n / 2) + (s.map Prod.snd).sum)

theorem mi_depth (ss : List (List (ℕ × ℕ))) : ∀ l, (mi ss l).depth ≤ cost ss l.length := by
  induction ss with
  | nil => intro l; simp [mi, DT.depth]
  | cons s ss ih =>
    intro l
    obtain ⟨h1, h2⟩ := pairUp_leaves l
    rw [mi, cost]
    refine (depth_bind _ _ (cost ss (l.length / 2) + (s.map Prod.snd).sum) fun q hq => ?_).trans
      (Nat.add_le_add_right h1 _)
    refine (depth_bind _ _ (s.map Prod.snd).sum fun as _ => loop_depth _ _ _ _).trans ?_
    refine Nat.add_le_add_right ((ih _).trans ?_) _
    rw [List.length_map, h2 q hq]

def Valid : List (List (ℕ × ℕ)) → ℕ → Prop
  | [], n => n ≤ 1
  | s :: ss, n => 2 ≤ n ∧ Valid ss (n / 2) ∧ (s.map Prod.fst).Perm (List.range' 1 (n - n / 2 - 1)) ∧ okTasks s 1

theorem mi_spec (v : ℕ → ℕ) (hv : ∀ i j, v i = v j → i = j) (ss : List (List (ℕ × ℕ))) :
    ∀ l, l.Nodup → Valid ss l.length → ((mi ss l).run v).Perm l ∧ Sd v ((mi ss l).run v) := by
  induction ss with
  | nil =>
    intro l _ h
    refine ⟨List.Perm.refl _, ?_⟩
    simp only [Valid] at h
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp [mi, DT.run]
    · simp [mi, DT.run]
    · simp at h
  | cons s ss ih =>
    intro l hl ⟨hn, hV, hs, hok⟩
    obtain ⟨p1, p2, p3, p4⟩ := pairUp_spec v hv l hl
    rw [mi, run_bind, run_bind]
    set q := (pairUp l).run v with hq
    have hnd := p1.nodup_iff.2 hl
    have hnd1 : (q.1.map Prod.fst).Nodup := (List.nodup_append.1 hnd).1
    obtain ⟨r1, r2⟩ := ih (q.1.map Prod.fst) hnd1 (by rwa [List.length_map, p3])
    set as := (mi ss (q.1.map Prod.fst)).run v with has
    set bs := as.map (partner q.1) ++ q.2 with hbs
    have lenas : as.length = l.length / 2 := by rw [r1.length_eq, List.length_map, p3]
    have lenbs : bs.length = l.length - l.length / 2 := by
      rw [hbs, List.length_append, List.length_map, lenas, p4]; omega
    have permb : (as.map (partner q.1)).Perm (q.1.map Prod.snd) := by
      refine (r1.map _).trans ?_
      rw [List.map_map]
      refine List.Perm.of_eq (List.map_congr_left fun p hp => ?_)
      exact partner_eq _ hnd1 p hp
    have permall : (as ++ bs).Perm l := (r1.append (permb.append_right q.2)).trans p1
    have hless : ∀ i a, as[i]? = some a → v (bs.getD i 0) < v a := by
      intro i a h
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
      have e : bs.getD i 0 = partner q.1 as[i] := by
        rw [hbs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
        simp [hi]
      obtain ⟨p, hp, hp'⟩ := List.mem_map.1 (r1.mem_iff.1 (List.getElem_mem hi))
      rw [e, ← hp', partner_eq _ hnd1 p hp]
      exact p2 p hp
    -- all b entries in schedule order
    have lb : 0 < bs.length := by omega
    have permbs : ([bs.getD 0 0] ++ s.map fun p => bs.getD p.1 0).Perm bs := by
      have h1 : (s.map fun p => bs.getD p.1 0).Perm
          ((List.range' 1 (l.length - l.length / 2 - 1)).map fun i => bs.getD i 0) := by
        have := hs.map fun i => bs.getD i 0
        rwa [List.map_map] at this
      refine (h1.append_left _).trans (List.Perm.of_eq ?_)
      have h2 : [bs.getD 0 0] ++ (List.range' 1 (l.length - l.length / 2 - 1)).map (fun i => bs.getD i 0) =
          (List.range bs.length).map fun i => bs.getD i 0 := by
        rw [lenbs, List.range_eq_range', show l.length - l.length / 2 = (l.length - l.length / 2 - 1) + 1 by omega,
          List.range'_succ]
        simp
      rw [h2]
      refine List.ext_getElem (by simp) fun i h3 h4 => ?_
      simp [h4]
    have hnd2 : (as ++ ([bs.getD 0 0] ++ s.map fun p => bs.getD p.1 0)).Nodup :=
      ((permbs.append_left as).trans permall).nodup_iff.2 hl
    have sS : Sd v (bs.getD 0 0 :: as) := by
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, r2⟩
      have h0 : 0 < as.length := by omega
      have h1 := hless 0 as[0] (List.getElem?_eq_getElem h0)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact h1
      · exact h1.trans (List.pairwise_iff_getElem.1 r2 0 j h0 hj hj0)
    obtain ⟨t1, t2⟩ := loop_spec v hv as bs r2 hless s [bs.getD 0 0] _ sS
      (List.perm_append_singleton _ _).symm hnd2 (fun p hp => by
        have := hs.mem_iff.1 (List.mem_map_of_mem hp)
        rw [List.mem_range'_1] at this
        omega) hok
    exact ⟨t1.trans ((permbs.append_left as).trans permall), t2⟩

/-- the Ford-Johnson schedule for 25, 12, 6 and 3 elements -/
def sched : List (List (ℕ × ℕ)) :=
  [[(2,2),(1,2),(4,3),(3,3),(10,4),(9,4),(8,4),(7,4),(6,4),(5,4),(12,5),(11,5)],
   [(2,2),(1,2),(4,3),(3,3),(5,4)],
   [(2,2),(1,2)],
   [(1,2)]]

theorem sched_valid : Valid sched 25 := by
  simp only [sched, Valid, okTasks]
  refine ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, by norm_num, by decide, by norm_num⟩,
    by decide, by norm_num⟩, by decide, by norm_num⟩, by decide, by norm_num⟩

end Sort25

theorem OMA.solution : type_of% @OMA.S_sort_25_elements.main := by
  constructor
  · intro t ht
    by_contra h
    have h1 := Sort25.lower 25 t ht
    have h2 : 2 ^ t.depth ≤ 2 ^ 83 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ 83 < Nat.factorial 25 := by norm_num [Nat.factorial]
    omega
  · refine ⟨Sort25.mi Sort25.sched (List.range 25), fun v hv => ?_, ?_⟩
    · exact Sort25.mi_spec v hv _ _ List.nodup_range (by simpa using Sort25.sched_valid)
    · refine (Sort25.mi_depth _ _).trans ?_
      rw [List.length_range]
      decide
