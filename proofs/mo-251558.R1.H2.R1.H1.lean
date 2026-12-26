import OMAReductions.R_mo_251558_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_251558_R1_H2_R1_H1

section ListHelpers

variable {V : Type} [DecidableEq V]

def rotAux (x : V) : List V → List V → List V
  | acc, [] => acc
  | acc, y :: ys => if y = x then acc ++ y :: ys else rotAux x (y :: acc) ys

lemma rotAux_eq (x : V) (pre A : List V) (h : x ∉ pre) (acc : List V) :
    rotAux x acc (pre ++ x :: A) = pre.reverse ++ acc ++ x :: A := by
  induction pre generalizing acc with
  | nil => simp [rotAux]
  | cons y ys ih =>
    have hy : y ≠ x := fun e => h (by simp [e])
    have hx : x ∉ ys := fun e => h (by simp [e])
    simp [rotAux, hy, ih hx]

def rot (x : V) (l : List V) : List V := rotAux x [] l

lemma rot_eq (x : V) (pre A : List V) (h : x ∉ pre) :
    rot x (pre ++ x :: A) = pre.reverse ++ x :: A := by
  simp [rot, rotAux_eq x pre A h]

omit [DecidableEq V] in
lemma last_app (pre : List V) (x : V) (A : List V) :
    (pre ++ x :: A).getLast? = (x :: A).getLast? := by
  rw [List.getLast?_append]
  cases h : (x :: A).getLast? with
  | none => simp at h
  | some a => rfl

omit [DecidableEq V] in
def edgesOf : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: r => s(a, b) :: edgesOf (b :: r)

omit [DecidableEq V] in
lemma mem_of_mem_edgesOf {l : List V} {a b : V} (h : s(a, b) ∈ edgesOf l) :
    a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [edgesOf] at h
  | cons x r ih =>
    cases r with
    | nil => simp [edgesOf] at h
    | cons y r' =>
      simp only [edgesOf, List.mem_cons] at h
      rcases h with h1 | h1
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · obtain ⟨ha, hb⟩ := ih h1
        exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb⟩

omit [DecidableEq V] in
lemma isChain_of_edgesOf {R : V → V → Prop} (hsymm : ∀ a b, R a b → R b a) :
    ∀ {l : List V}, l.IsChain R → ∀ a b, s(a, b) ∈ edgesOf l → R a b
  | [], _, _, _, h => by simp [edgesOf] at h
  | [_], _, _, _, h => by simp [edgesOf] at h
  | x :: y :: r, hc, a, b, h => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    simp only [edgesOf, List.mem_cons] at h
    rcases h with h1 | h1
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hsymm _ _ hxy
    · exact isChain_of_edgesOf hsymm hc' a b h1

omit [DecidableEq V] in
lemma edgesOf_isChain : ∀ {l : List V}, l.IsChain (fun a b => s(a, b) ∈ edgesOf l)
  | [] => List.IsChain.nil
  | [x] => List.IsChain.singleton x
  | x :: y :: r => by
    refine List.isChain_cons_cons.mpr ⟨by simp [edgesOf], ?_⟩
    exact (edgesOf_isChain (l := y :: r)).imp (fun a b h => List.mem_cons_of_mem _ h)

omit [DecidableEq V] in
lemma edgesOf_append_cons : ∀ (pre : List V) (x y : V) (suf : List V),
    edgesOf (pre ++ [x] ++ y :: suf) = edgesOf (pre ++ [x]) ++ s(x, y) :: edgesOf (y :: suf)
  | [], x, y, suf => by simp [edgesOf]
  | [a], x, y, suf => by simp [edgesOf]
  | a :: b :: r, x, y, suf => by
    change edgesOf (a :: b :: (r ++ [x] ++ y :: suf)) =
      edgesOf (a :: b :: (r ++ [x])) ++ s(x, y) :: edgesOf (y :: suf)
    simp only [edgesOf, List.cons_append]
    congr 1
    exact edgesOf_append_cons (b :: r) x y suf

omit [DecidableEq V] in
lemma mem_edgesOf_reverse : ∀ (l : List V) (e : Sym2 V),
    e ∈ edgesOf l.reverse ↔ e ∈ edgesOf l := by
  intro l
  induction l with
  | nil => intro e; simp [edgesOf]
  | cons x r ih =>
    intro e
    cases r with
    | nil => simp [edgesOf]
    | cons y r' =>
      have h1 : (x :: y :: r').reverse = r'.reverse ++ [y] ++ x :: [] := by simp
      have h2 : (y :: r').reverse = r'.reverse ++ [y] := by simp
      rw [h1, edgesOf_append_cons, ← h2]
      simp only [edgesOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [ih e, Sym2.eq_swap]
      tauto

omit [DecidableEq V] in
lemma edge_of_head {e p : V} {rest : List V} (hnd : (e :: p :: rest).Nodup)
    {x : V} (he : s(e, x) ∈ edgesOf (e :: p :: rest)) : x = p := by
  simp only [edgesOf, List.mem_cons] at he
  rcases he with h1 | h1
  · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h2, _⟩
    · rfl
    · exfalso
      exact (List.nodup_cons.mp hnd).1 (by simp [h2])
  · exfalso
    exact (List.nodup_cons.mp hnd).1 (mem_of_mem_edgesOf h1).1

omit [DecidableEq V] in
lemma exists_two_edges_of_mem_nodup {l : List V} {v : V}
    (hnd : l.Nodup) (hv : v ∈ l)
    (hhead : l.head? ≠ some v) (hlast : l.getLast? ≠ some v) :
    ∃ a b, a ≠ b ∧ s(v, a) ∈ edgesOf l ∧ s(v, b) ∈ edgesOf l := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hv
  have hpre : pre ≠ [] := by
    rintro rfl
    simp at hhead
  have hsuf : suf ≠ [] := by
    rintro rfl
    simp [List.getLast?_append] at hlast
  obtain ⟨a, preRev, hpreRev⟩ := List.exists_cons_of_ne_nil (by simpa using hpre : pre.reverse ≠ [])
  have hpreEq : pre = preRev.reverse ++ [a] := by
    simpa using congrArg List.reverse hpreRev
  obtain ⟨b, suf', rfl⟩ := List.exists_cons_of_ne_nil hsuf
  rw [hpreEq] at hnd ⊢
  have hab : a ≠ b := by
    have hnd2 : (a :: v :: b :: suf').Nodup := by
      have hsub : preRev.reverse ++ a :: v :: b :: suf' = (preRev.reverse ++ [a]) ++ v :: b :: suf' := by
        simp
      rw [← hsub] at hnd
      exact (List.nodup_append.mp hnd).2.1
    intro h
    exact (List.nodup_cons.mp hnd2).1 (by simp [h])
  have he1 : s(v, a) ∈ edgesOf ((preRev.reverse ++ [a]) ++ v :: b :: suf') := by
    rw [edgesOf_append_cons]
    simp [Sym2.eq_swap]
  have he2 : s(v, b) ∈ edgesOf ((preRev.reverse ++ [a]) ++ v :: b :: suf') := by
    rw [edgesOf_append_cons]
    simp [edgesOf]
  exact ⟨a, b, hab, he1, he2⟩

omit [DecidableEq V] in
lemma exists_walk (G : SimpleGraph V) : ∀ (l : List V) (a b : V), l.IsChain G.Adj →
    l.head? = some a → l.getLast? = some b → ∃ q : G.Walk a b, q.support = l
  | [], _, _, _, h, _ => by simp at h
  | [x], a, b, _, h1, h2 => by
    simp at h1 h2
    subst h1; subst h2
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: r, a, b, hc, h1, h2 => by
    simp at h1
    subst h1
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨q, hq⟩ := exists_walk G (y :: r) y b hc' rfl (by simpa using h2)
    exact ⟨SimpleGraph.Walk.cons hxy q, by simp [hq]⟩

omit [DecidableEq V] in
lemma chain_imp_mem {R T : V → V → Prop} : ∀ (l : List V), l.IsChain R →
    (∀ a ∈ l, ∀ b ∈ l, R a b → T a b) → l.IsChain T
  | [], _, _ => List.IsChain.nil
  | [x], _, _ => List.IsChain.singleton x
  | x :: y :: r, hc, h => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    refine List.isChain_cons_cons.mpr ⟨h x (by simp) y (by simp) hxy, ?_⟩
    exact chain_imp_mem (y :: r) hc'
      (fun a ha b hb => h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

omit [DecidableEq V] in
lemma list_path_unique : ∀ (p m : List V), p.Nodup → m.Nodup →
    m.IsChain (fun a b => s(a, b) ∈ edgesOf p) → m.head? = p.head? → m.Perm p → m = p
  | [], m, _, _, _, _, hperm => (hperm.symm.nil_eq).symm
  | [x], m, _, _, _, _, hperm => (hperm.symm.singleton_eq).symm
  | x :: u :: r, m, hp, hm, hch, hhead, hperm => by
    cases m with
    | nil => simp at hhead
    | cons a m' =>
      simp at hhead
      subst hhead
      have hperm' : m'.Perm (u :: r) := List.Perm.cons_inv hperm
      have hxm' : a ∉ m' := (List.nodup_cons.mp hm).1
      have hnd' : m'.Nodup := (List.nodup_cons.mp hm).2
      have hxp : a ∉ u :: r := (List.nodup_cons.mp hp).1
      have hp' : (u :: r).Nodup := (List.nodup_cons.mp hp).2
      cases m' with
      | nil =>
        exfalso
        have := hperm'.length_eq
        simp at this
      | cons w m'' =>
        obtain ⟨haw, hch'⟩ := List.isChain_cons_cons.mp hch
        simp only [edgesOf, List.mem_cons] at haw
        have hwu : w = u := by
          rcases haw with h1 | h1
          · rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact h2
            · exfalso; exact hxp (by simp [h2])
          · exfalso; exact hxp (mem_of_mem_edgesOf h1).1
        subst hwu
        have hch'' : (w :: m'').IsChain (fun c d => s(c, d) ∈ edgesOf (w :: r)) := by
          refine chain_imp_mem (w :: m'') hch' (fun c hc d hd hcd => ?_)
          simp only [edgesOf, List.mem_cons] at hcd
          rcases hcd with h1 | h1
          · exfalso
            rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h2⟩
            · exact hxm' (h2 ▸ hc)
            · exact hxm' (h2 ▸ hd)
          · exact h1
        have := list_path_unique (w :: r) (w :: m'') hp' hnd' hch'' rfl hperm'
        rw [this]

omit [DecidableEq V] in
lemma isChain_append_of_adj {R : V → V → Prop} :
    ∀ (l1 l2 : List V), l1.IsChain R → l2.IsChain R →
    (∀ a b, l1.getLast? = some a → l2.head? = some b → R a b) →
    (l1 ++ l2).IsChain R
  | [], l2, _, h2, _ => by simp [h2]
  | [x], [], h1, _, _ => by simp [h1]
  | [x], y :: r, _, h2, hadj => by
    simp only [List.singleton_append]
    exact List.isChain_cons_cons.mpr ⟨hadj x y rfl rfl, h2⟩
  | x :: y :: r, l2, h1, h2, hadj => by
    obtain ⟨hxy, h1'⟩ := List.isChain_cons_cons.mp h1
    simp only [List.cons_append]
    refine List.isChain_cons_cons.mpr ⟨hxy, isChain_append_of_adj (y :: r) l2 h1' h2 ?_⟩
    intro a b ha hb
    exact hadj a b (by simpa using ha) hb

omit [DecidableEq V] in
lemma getLast?_cons_ne {a : V} {l : List V} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

lemma range'_add_one (a n : ℕ) : List.range' (a + 1) n = (List.range' a n).map (· + 1) := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp [List.range'_succ, ih]

omit [DecidableEq V] in
lemma walk_support_eq_range' {G : SimpleGraph V} :
    ∀ {s t : V} (P : G.Walk s t),
      P.support = (List.range' 0 (P.length + 1)).map P.getVert
  | _, _, SimpleGraph.Walk.nil => by simp [List.range']
  | s, t, SimpleGraph.Walk.cons h p => by
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons, List.range'_succ,
      List.map_cons, SimpleGraph.Walk.getVert_zero, walk_support_eq_range' p]
    congr 1
    rw [range'_add_one 0 (p.length + 1), List.map_map]
    refine List.map_congr_left (fun i _ => ?_)
    simp [SimpleGraph.Walk.getVert_cons_succ]

omit [DecidableEq V] in
lemma mem_edges_iff_getVert {G : SimpleGraph V} :
    ∀ {s t : V} (P : G.Walk s t) (e : Sym2 V),
      e ∈ P.edges ↔ ∃ m < P.length, e = s(P.getVert m, P.getVert (m + 1))
  | _, _, SimpleGraph.Walk.nil, e => by simp
  | s, t, SimpleGraph.Walk.cons h p, e => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, mem_edges_iff_getVert p e]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨m + 1, by simp [hm], by simp⟩
    · rintro ⟨m, hm, rfl⟩
      cases m with
      | zero => left; simp
      | succ m' =>
        right
        exact ⟨m', by simp at hm; omega, by simp⟩

omit [DecidableEq V] in
lemma mem_edgesOf_range'_map {f : ℕ → V} :
    ∀ (k a : ℕ) (e : Sym2 V),
      e ∈ edgesOf ((List.range' a (k + 1)).map f) ↔
      ∃ m, a ≤ m ∧ m < a + k ∧ e = s(f m, f (m + 1))
  | 0, a, e => by simp [List.range', edgesOf]; omega
  | k + 1, a, e => by
    have h1 : (List.range' a (k + 2)).map f =
        f a :: f (a + 1) :: (List.range' (a + 2) k).map f := by
      rw [List.range'_succ, List.range'_succ]
      simp
    have h2 : (List.range' (a + 1) (k + 1)).map f =
        f (a + 1) :: (List.range' (a + 2) k).map f := by
      rw [List.range'_succ]
      simp
    rw [h1, edgesOf, ← h2, List.mem_cons, mem_edgesOf_range'_map k (a + 1) e]
    constructor
    · rintro (rfl | ⟨m, hma, hmk, rfl⟩)
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · exact ⟨m, by omega, by omega, rfl⟩
    · rintro ⟨m, hma, hmk, rfl⟩
      by_cases h : m = a
      · subst h; left; rfl
      · right; exact ⟨m, by omega, by omega, rfl⟩

omit [DecidableEq V] in
lemma isChain_range'_map {R : V → V → Prop} {f : ℕ → V} :
    ∀ (n a : ℕ), (∀ m, a ≤ m → m + 1 < a + n → R (f m) (f (m + 1))) →
      ((List.range' a n).map f).IsChain R
  | 0, _, _ => List.IsChain.nil
  | 1, a, _ => by simp [List.range']
  | n + 2, a, h => by
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons]
    refine List.isChain_cons_cons.mpr ⟨h a le_rfl (by omega), ?_⟩
    rw [← List.map_cons, ← List.range'_succ]
    exact isChain_range'_map (n + 1) (a + 1) (fun m hm1 hm2 => h m (by omega) (by omega))

omit [DecidableEq V] in
lemma nodup_range'_map {f : ℕ → V} {a n : ℕ}
    (hinj : ∀ i j, a ≤ i → i < a + n → a ≤ j → j < a + n → f i = f j → i = j) :
    ((List.range' a n).map f).Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_range' (s := a) (n := n))]
  intro i hi j hj h
  rw [List.mem_range'_1] at hi hj
  exact hinj i j hi.1 (by omega) hj.1 (by omega) h

omit [DecidableEq V] in
lemma head?_range'_map {f : ℕ → V} {a n : ℕ} (hn : 0 < n) :
    ((List.range' a n).map f).head? = some (f a) := by
  cases n with
  | zero => omega
  | succ k => simp [List.range'_succ]

omit [DecidableEq V] in
lemma getLast?_range'_map {f : ℕ → V} {a n : ℕ} (hn : 0 < n) :
    ((List.range' a n).map f).getLast? = some (f (a + n - 1)) := by
  induction n generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [List.range']
    | succ k' =>
      rw [List.range'_succ, List.map_cons]
      have hne : ((List.range' (a + 1) (k' + 1)).map f) ≠ [] := by simp [List.range'_succ]
      rw [getLast?_cons_ne hne, ih (by omega)]
      congr 2
      omega

open Classical in
noncomputable def liftList (S : Finset V) (IsChord : V → V → Prop)
    (chordO : V → V → V) : List V → List V
  | [] => []
  | [x] => [x]
  | [x, y] => if IsChord x y then [x, chordO x y, y] else [x, y]
  | x :: u :: y :: r =>
    if IsChord x u ∧ IsChord u y ∧ u ∈ S ∧ chordO x u = chordO u y then
      x :: chordO x u :: liftList S IsChord chordO (y :: r)
    else if IsChord x u then
      x :: chordO x u :: liftList S IsChord chordO (u :: y :: r)
    else
      x :: liftList S IsChord chordO (u :: y :: r)
termination_by l => l.length

lemma liftList_head (S : Finset V) (IsChord : V → V → Prop) (chordO : V → V → V) (l : List V) :
    (liftList S IsChord chordO l).head? = l.head? := by
  cases l with
  | nil => simp [liftList]
  | cons x r =>
    cases r with
    | nil => simp [liftList]
    | cons u r' =>
      cases r' with
      | nil =>
        simp only [liftList]
        split_ifs <;> rfl
      | cons y r'' =>
        simp only [liftList]
        split_ifs <;> rfl

lemma liftList_last (S : Finset V) (IsChord : V → V → Prop) (chordO : V → V → V) (l : List V) :
    (liftList S IsChord chordO l).getLast? = l.getLast? := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [liftList]
    | cons x r =>
      cases r with
      | nil => simp [liftList]
      | cons u r' =>
        cases r' with
        | nil =>
          simp only [liftList]
          split_ifs <;> rfl
        | cons y r'' =>
          simp only [liftList]
          have hne1 : liftList S IsChord chordO (y :: r'') ≠ [] := by
            intro h; have := liftList_head S IsChord chordO (y :: r''); rw [h] at this; simp at this
          have hne2 : liftList S IsChord chordO (u :: y :: r'') ≠ [] := by
            intro h; have := liftList_head S IsChord chordO (u :: y :: r''); rw [h] at this; simp at this
          split_ifs
          · rw [getLast?_cons_ne (by simp), getLast?_cons_ne hne1]
            rw [ih _ (by simp at hn ⊢; omega) (y :: r'') rfl]
            rw [getLast?_cons_ne (a := x) (by simp), getLast?_cons_ne (a := u) (by simp)]
          · rw [getLast?_cons_ne (by simp), getLast?_cons_ne hne2]
            rw [ih _ (by simp at hn ⊢; omega) (u :: y :: r'') rfl]
            rw [getLast?_cons_ne (a := x) (by simp)]
          · rw [getLast?_cons_ne hne2]
            rw [ih _ (by simp at hn ⊢; omega) (u :: y :: r'') rfl]
            rw [getLast?_cons_ne (a := x) (by simp)]

lemma liftList_len (S : Finset V) (IsChord : V → V → Prop) (chordO : V → V → V) (l : List V) :
    l.length ≤ (liftList S IsChord chordO l).length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [liftList] at hn ⊢; omega
    | cons x r =>
      cases r with
      | nil => simp [liftList] at hn ⊢; omega
      | cons u r' =>
        cases r' with
        | nil =>
          simp only [liftList]
          split_ifs <;> (simp at hn ⊢; omega)
        | cons y r'' =>
          simp only [liftList]
          split_ifs
          · have := ih _ (by simp at hn ⊢; omega) (y :: r'') rfl
            simp at hn this ⊢; omega
          · have := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') rfl
            simp at hn this ⊢; omega
          · have := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') rfl
            simp at hn this ⊢; omega

lemma liftList_mem (G H : SimpleGraph V) (S : Finset V) (P_supp : List V)
    (IsChord : V → V → Prop) (chordO : V → V → V) (u_of : V → V)
    (hH_no_SS : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y)
    (hchordO_spec : ∀ x y, IsChord x y →
      chordO x y ∉ P_supp ∧ G.Adj x (chordO x y) ∧ G.Adj (chordO x y) y ∧
      u_of (chordO x y) = (if x ∈ S then x else y))
    (l : List V) (hch : l.IsChain H.Adj) :
    ∀ w ∈ liftList S IsChord chordO l, w ∈ l ∨ (w ∉ P_supp ∧ u_of w ∈ l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro w hw
    cases l with
    | nil => simp [liftList] at hw
    | cons x r =>
      cases r with
      | nil => simp [liftList] at hw; exact Or.inl (by simp [hw])
      | cons u r' =>
        cases r' with
        | nil =>
          simp only [liftList] at hw
          split_ifs at hw with hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact Or.inl (by simp)
            · right
              have hs := hchordO_spec x u hc
              refine ⟨hs.1, ?_⟩
              rw [hs.2.2.2]; split_ifs <;> simp
            · exact Or.inl (by simp)
          · exact Or.inl hw
        | cons y r'' =>
          obtain ⟨hxu, hch1⟩ := List.isChain_cons_cons.mp hch
          obtain ⟨huy, hch2⟩ := List.isChain_cons_cons.mp hch1
          simp only [liftList] at hw
          split_ifs at hw with h1 h2
          · rcases List.mem_cons.mp hw with rfl | hw1
            · exact Or.inl (by simp)
            · rcases List.mem_cons.mp hw1 with rfl | hw2
              · right
                have hs := hchordO_spec x u h1.1
                refine ⟨hs.1, ?_⟩
                rw [hs.2.2.2, if_neg (fun hxS => hH_no_SS x hxS u h1.2.2.1 hxu)]
                simp
              · rcases ih _ (by simp at hn ⊢; omega) (y :: r'') hch2 rfl w hw2 with h | ⟨hnP, hu⟩
                · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                · exact Or.inr ⟨hnP, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)⟩
          · rcases List.mem_cons.mp hw with rfl | hw1
            · exact Or.inl (by simp)
            · rcases List.mem_cons.mp hw1 with rfl | hw2
              · right
                have hs := hchordO_spec x u h2
                refine ⟨hs.1, ?_⟩
                rw [hs.2.2.2]; split_ifs <;> simp
              · rcases ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hch1 rfl w hw2 with h | ⟨hnP, hu⟩
                · exact Or.inl (List.mem_cons_of_mem _ h)
                · exact Or.inr ⟨hnP, List.mem_cons_of_mem _ hu⟩
          · rcases List.mem_cons.mp hw with rfl | hw1
            · exact Or.inl (by simp)
            · rcases ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hch1 rfl w hw1 with h | ⟨hnP, hu⟩
              · exact Or.inl (List.mem_cons_of_mem _ h)
              · exact Or.inr ⟨hnP, List.mem_cons_of_mem _ hu⟩

lemma liftList_chain (G H : SimpleGraph V) (S : Finset V) (P_supp : List V)
    (IsChord : V → V → Prop) (chordO : V → V → V) (u_of : V → V)
    (hchordO_spec : ∀ x y, IsChord x y →
      chordO x y ∉ P_supp ∧ G.Adj x (chordO x y) ∧ G.Adj (chordO x y) y ∧
      u_of (chordO x y) = (if x ∈ S then x else y))
    (hP'adj : ∀ a b, H.Adj a b → ¬ IsChord a b → G.Adj a b)
    (l : List V) (hch : l.IsChain H.Adj) :
    (liftList S IsChord chordO l).IsChain G.Adj := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [liftList]
    | cons x r =>
      cases r with
      | nil => simp [liftList]
      | cons u r' =>
        cases r' with
        | nil =>
          obtain ⟨hxu, _⟩ := List.isChain_cons_cons.mp hch
          simp only [liftList]
          split_ifs with hc
          · have hs := hchordO_spec x u hc
            exact List.isChain_cons_cons.mpr ⟨hs.2.1, List.isChain_cons_cons.mpr ⟨hs.2.2.1, List.IsChain.singleton u⟩⟩
          · exact List.isChain_cons_cons.mpr ⟨hP'adj x u hxu hc, List.IsChain.singleton u⟩
        | cons y r'' =>
          obtain ⟨hxu, hch1⟩ := List.isChain_cons_cons.mp hch
          obtain ⟨huy, hch2⟩ := List.isChain_cons_cons.mp hch1
          simp only [liftList]
          split_ifs with h1 h2
          · have hs1 := hchordO_spec x u h1.1
            have hs2 := hchordO_spec u y h1.2.1
            have hrest := ih _ (by simp at hn ⊢; omega) (y :: r'') hch2 rfl
            have hhd : (liftList S IsChord chordO (y :: r'')).head? = some y := liftList_head S IsChord chordO (y :: r'')
            cases hL : liftList S IsChord chordO (y :: r'') with
            | nil => rw [hL] at hhd; simp at hhd
            | cons z rz =>
              rw [hL] at hhd hrest; simp at hhd; subst hhd
              refine List.isChain_cons_cons.mpr ⟨hs1.2.1, List.isChain_cons_cons.mpr ⟨?_, hrest⟩⟩
              rw [h1.2.2.2]; exact hs2.2.2.1
          · have hs := hchordO_spec x u h2
            have hrest := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hch1 rfl
            have hhd : (liftList S IsChord chordO (u :: y :: r'')).head? = some u := liftList_head S IsChord chordO (u :: y :: r'')
            cases hL : liftList S IsChord chordO (u :: y :: r'') with
            | nil => rw [hL] at hhd; simp at hhd
            | cons z rz =>
              rw [hL] at hhd hrest; simp at hhd; subst hhd
              exact List.isChain_cons_cons.mpr ⟨hs.2.1, List.isChain_cons_cons.mpr ⟨hs.2.2.1, hrest⟩⟩
          · have hrest := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hch1 rfl
            have hhd : (liftList S IsChord chordO (u :: y :: r'')).head? = some u := liftList_head S IsChord chordO (u :: y :: r'')
            cases hL : liftList S IsChord chordO (u :: y :: r'') with
            | nil => rw [hL] at hhd; simp at hhd
            | cons z rz =>
              rw [hL] at hhd hrest; simp at hhd; subst hhd
              exact List.isChain_cons_cons.mpr ⟨hP'adj x z hxu h2, hrest⟩

lemma liftList_nodup (G H : SimpleGraph V) (S : Finset V) (P_supp : List V)
    (IsChord : V → V → Prop) (chordO : V → V → V) (u_of : V → V)
    (hH_no_SS : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y)
    (hIsChord_S : ∀ x y, IsChord x y → x ∉ S → y ∈ S)
    (hchordO_spec : ∀ x y, IsChord x y →
      chordO x y ∉ P_supp ∧ G.Adj x (chordO x y) ∧ G.Adj (chordO x y) y ∧
      u_of (chordO x y) = (if x ∈ S then x else y))
    (l : List V) (hnd : l.Nodup) (hch : l.IsChain H.Adj) (hsub : ∀ v ∈ l, v ∈ P_supp) :
    (liftList S IsChord chordO l).Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [liftList]
    | cons x r =>
      cases r with
      | nil => simp [liftList]
      | cons u r' =>
        cases r' with
        | nil =>
          have hxu_ne : x ≠ u := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
          simp only [liftList]
          split_ifs with hc
          · have hs := hchordO_spec x u hc
            have hxP : x ∈ P_supp := hsub x (by simp)
            have huP : u ∈ P_supp := hsub u (by simp)
            simp [List.nodup_cons, hxu_ne, show x ≠ chordO x u from fun e => hs.1 (e ▸ hxP),
              show chordO x u ≠ u from fun e => hs.1 (e.symm ▸ huP)]
          · exact hnd
        | cons y r'' =>
          obtain ⟨hxu, hch1⟩ := List.isChain_cons_cons.mp hch
          obtain ⟨huy, hch2⟩ := List.isChain_cons_cons.mp hch1
          have hnd1 : (u :: y :: r'').Nodup := (List.nodup_cons.mp hnd).2
          have hnd2 : (y :: r'').Nodup := (List.nodup_cons.mp hnd1).2
          have hsub1 : ∀ v ∈ u :: y :: r'', v ∈ P_supp := fun v hv => hsub v (List.mem_cons_of_mem _ hv)
          have hsub2 : ∀ v ∈ y :: r'', v ∈ P_supp := fun v hv => hsub1 v (List.mem_cons_of_mem _ hv)
          have hx_notin : x ∉ u :: y :: r'' := (List.nodup_cons.mp hnd).1
          have hu_notin : u ∉ y :: r'' := (List.nodup_cons.mp hnd1).1
          have hxP : x ∈ P_supp := hsub x (by simp)
          simp only [liftList]
          split_ifs with h1 h2
          · have hs := hchordO_spec x u h1.1
            have hrest_nd := ih _ (by simp at hn ⊢; omega) (y :: r'') hnd2 hch2 hsub2 rfl
            have ho_notin : chordO x u ∉ liftList S IsChord chordO (y :: r'') := by
              intro hmem
              rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (y :: r'') hch2 _ hmem with h | ⟨_, hu_in⟩
              · exact hs.1 (hsub2 _ h)
              · rw [hs.2.2.2, if_neg (fun hxS => hH_no_SS x hxS u h1.2.2.1 hxu)] at hu_in
                exact hu_notin hu_in
            have hx_notin_L : x ∉ liftList S IsChord chordO (y :: r'') := by
              intro hmem
              rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (y :: r'') hch2 _ hmem with h | ⟨hnP, _⟩
              · exact hx_notin (List.mem_cons_of_mem _ h)
              · exact hnP hxP
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ho_notin, hrest_nd⟩⟩
            intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · exact hs.1 (h ▸ hxP)
            · exact hx_notin_L h
          · have hs := hchordO_spec x u h2
            have hrest_nd := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hnd1 hch1 hsub1 rfl
            have hx_notin_L : x ∉ liftList S IsChord chordO (u :: y :: r'') := by
              intro hmem
              rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (u :: y :: r'') hch1 _ hmem with h | ⟨hnP, _⟩
              · exact hx_notin h
              · exact hnP hxP
            have ho_notin : chordO x u ∉ liftList S IsChord chordO (u :: y :: r'') := by
              intro hmem
              by_cases hxS : x ∈ S
              · rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (u :: y :: r'') hch1 _ hmem with h | ⟨_, hu_in⟩
                · exact hs.1 (hsub1 _ h)
                · rw [hs.2.2.2, if_pos hxS] at hu_in
                  exact hx_notin hu_in
              · have huS : u ∈ S := hIsChord_S x u h2 hxS
                have hynS : y ∉ S := fun hyS => hH_no_SS u huS y hyS huy
                cases hr'' : r'' with
                | nil =>
                  rw [hr''] at hmem
                  simp only [liftList] at hmem
                  split_ifs at hmem with huy_c
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h | h | h
                    · exact hs.1 (h.symm ▸ hsub1 u (by simp))
                    · exact h1 ⟨h2, huy_c, huS, h⟩
                    · exact hs.1 (h.symm ▸ hsub1 y (by simp))
                  · exact hs.1 (hsub1 _ (by rw [hr'']; exact hmem))
                | cons z rz =>
                  rw [hr''] at hmem hch2 hsub2 hu_notin
                  simp only [liftList] at hmem
                  have hbr1_false : ¬ (IsChord u y ∧ IsChord y z ∧ y ∈ S ∧ chordO u y = chordO y z) :=
                    fun h => hynS h.2.2.1
                  rw [if_neg hbr1_false] at hmem
                  split_ifs at hmem with huy_c
                  · rcases List.mem_cons.mp hmem with h | hmem1
                    · exact hs.1 (h.symm ▸ hsub1 u (by simp))
                    · rcases List.mem_cons.mp hmem1 with h | hmem2
                      · exact h1 ⟨h2, huy_c, huS, h⟩
                      · rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (y :: z :: rz) hch2 _ hmem2 with h | ⟨_, hu_in⟩
                        · exact hs.1 (hsub2 _ h)
                        · rw [hs.2.2.2, if_neg hxS] at hu_in
                          exact hu_notin hu_in
                  · rcases List.mem_cons.mp hmem with h | hmem1
                    · exact hs.1 (h.symm ▸ hsub1 u (by simp))
                    · rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (y :: z :: rz) hch2 _ hmem1 with h | ⟨_, hu_in⟩
                      · exact hs.1 (hsub2 _ h)
                      · rw [hs.2.2.2, if_neg hxS] at hu_in
                        exact hu_notin hu_in
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ho_notin, hrest_nd⟩⟩
            intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · exact hs.1 (h ▸ hxP)
            · exact hx_notin_L h
          · have hrest_nd := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hnd1 hch1 hsub1 rfl
            have hx_notin_L : x ∉ liftList S IsChord chordO (u :: y :: r'') := by
              intro hmem
              rcases liftList_mem G H S P_supp IsChord chordO u_of hH_no_SS hchordO_spec (u :: y :: r'') hch1 _ hmem with h | ⟨hnP, _⟩
              · exact hx_notin h
              · exact hnP hxP
            exact List.nodup_cons.mpr ⟨hx_notin_L, hrest_nd⟩

lemma liftList_eq_props (H : SimpleGraph V) (S : Finset V)
    (IsChord : V → V → Prop) (chordO : V → V → V)
    (hH_no_SS : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y)
    (hIsChord_symm : ∀ x y, IsChord x y → IsChord y x)
    (l : List V) (hnd : l.Nodup) (hch : l.IsChain H.Adj)
    (hlen : (liftList S IsChord chordO l).length = l.length) :
    (∀ x y, l.head? = some x → x ∈ S → s(x, y) ∈ edgesOf l → ¬ IsChord x y) ∧
    (∀ x y, l.getLast? = some y → y ∈ S → s(x, y) ∈ edgesOf l → ¬ IsChord x y) ∧
    (∀ u ∈ S, (∃ e, s(u, e) ∈ edgesOf l ∧ IsChord u e) →
      ∀ v, s(u, v) ∈ edgesOf l → IsChord u v) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [edgesOf]
    | cons x r =>
      cases r with
      | nil => simp [edgesOf]
      | cons u r' =>
        cases r' with
        | nil =>
          simp only [liftList] at hlen
          have hnc : ¬ IsChord x u := by
            intro hc; rw [if_pos hc] at hlen; simp at hlen
          refine ⟨?_, ?_, ?_⟩
          · intro a b _ _ he
            simp only [edgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnc
            · exact fun h => hnc (hIsChord_symm _ _ h)
          · intro a b _ _ he
            simp only [edgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnc
            · exact fun h => hnc (hIsChord_symm _ _ h)
          · intro w _ ⟨e, he, hc⟩
            simp only [edgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd hc hnc
            · exact absurd (hIsChord_symm _ _ hc) hnc
        | cons y r'' =>
          obtain ⟨hxu, hch1⟩ := List.isChain_cons_cons.mp hch
          obtain ⟨huy, hch2⟩ := List.isChain_cons_cons.mp hch1
          have hnd1 : (u :: y :: r'').Nodup := (List.nodup_cons.mp hnd).2
          have hnd2 : (y :: r'').Nodup := (List.nodup_cons.mp hnd1).2
          have hx_notin : x ∉ u :: y :: r'' := (List.nodup_cons.mp hnd).1
          have hu_notin : u ∉ y :: r'' := (List.nodup_cons.mp hnd1).1
          simp only [liftList] at hlen
          split_ifs at hlen with h1 h2
          · have hlen2 : (liftList S IsChord chordO (y :: r'')).length = (y :: r'').length := by
              have := liftList_len S IsChord chordO (y :: r'')
              simp at hlen this ⊢; omega
            obtain ⟨ihA, ihB, ihC⟩ := ih _ (by simp at hn ⊢; omega) (y :: r'') hnd2 hch2 hlen2 rfl
            have hxnS : x ∉ S := fun h => hH_no_SS x h u h1.2.2.1 hxu
            have hynS : y ∉ S := fun h => hH_no_SS u h1.2.2.1 y h huy
            refine ⟨?_, ?_, ?_⟩
            · intro a b ha haS _
              simp at ha; subst ha; exact absurd haS hxnS
            · intro a b hb hbS he
              have hb2 : (y :: r'').getLast? = some b := by
                rw [getLast?_cons_ne (by simp), getLast?_cons_ne (by simp)] at hb; exact hb
              have hb_mem : b ∈ y :: r'' := List.mem_of_getLast? hb2
              have hbx : b ≠ x := fun e => hx_notin (List.mem_cons_of_mem _ (e ▸ hb_mem))
              have hbu : b ≠ u := fun e => hu_notin (e ▸ hb_mem)
              simp only [edgesOf, List.mem_cons] at he
              rcases he with he1 | he2 | he3
              · exfalso
                rcases Sym2.eq_iff.mp he1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact hbu rfl
                · exact hbx rfl
              · exfalso
                rcases Sym2.eq_iff.mp he2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact hynS hbS
                · exact hbu rfl
              · exact ihB a b hb2 hbS he3
            · intro w hwS ⟨e, he, hce⟩ v hv
              by_cases hwu : w = u
              · subst hwu
                simp only [edgesOf, List.mem_cons] at hv
                rcases hv with hv1 | hv2 | hv3
                · rcases Sym2.eq_iff.mp hv1 with ⟨h3, rfl⟩ | ⟨_, rfl⟩
                  · exfalso; exact hx_notin (by simp [h3])
                  · exact hIsChord_symm _ _ h1.1
                · rcases Sym2.eq_iff.mp hv2 with ⟨_, rfl⟩ | ⟨h3, _⟩
                  · exact h1.2.1
                  · exfalso; exact hu_notin (by simp [h3])
                · exfalso; exact hu_notin (mem_of_mem_edgesOf hv3).1
              · have hwx : w ≠ x := fun h => hxnS (h ▸ hwS)
                have hwy : w ≠ y := fun h => hynS (h ▸ hwS)
                have hfilt_edge : ∀ z, s(w, z) ∈ edgesOf (x :: u :: y :: r'') →
                    s(w, z) ∈ edgesOf (y :: r'') := by
                  intro z hz
                  simp only [edgesOf, List.mem_cons] at hz
                  rcases hz with hz1 | hz2 | hz3
                  · exfalso
                    rcases Sym2.eq_iff.mp hz1 with ⟨h3, _⟩ | ⟨h3, _⟩
                    · exact hwx h3
                    · exact hwu h3
                  · exfalso
                    rcases Sym2.eq_iff.mp hz2 with ⟨h3, _⟩ | ⟨h3, _⟩
                    · exact hwu h3
                    · exact hwy h3
                  · exact hz3
                exact ihC w hwS ⟨e, hfilt_edge e he, hce⟩ v (hfilt_edge v hv)
          · exfalso
            have := liftList_len S IsChord chordO (u :: y :: r'')
            simp at hlen this ⊢; omega
          · have hlen1 : (liftList S IsChord chordO (u :: y :: r'')).length = (u :: y :: r'').length := by
              have := liftList_len S IsChord chordO (u :: y :: r'')
              simp at hlen this ⊢; omega
            obtain ⟨ihA, ihB, ihC⟩ := ih _ (by simp at hn ⊢; omega) (u :: y :: r'') hnd1 hch1 hlen1 rfl
            refine ⟨?_, ?_, ?_⟩
            · intro a b ha _ he
              simp at ha; subst ha
              have hbu : b = u := edge_of_head hnd he
              subst hbu; exact h2
            · intro a b hb hbS he
              have hb1 : (u :: y :: r'').getLast? = some b := by
                rw [getLast?_cons_ne (by simp)] at hb; exact hb
              have hb_mem2 : b ∈ y :: r'' := by
                rw [getLast?_cons_ne (by simp)] at hb1; exact List.mem_of_getLast? hb1
              have hbx : b ≠ x := fun e => hx_notin (List.mem_cons_of_mem _ (e ▸ hb_mem2))
              rw [edgesOf, List.mem_cons] at he
              rcases he with he1 | he2
              · exfalso
                rcases Sym2.eq_iff.mp he1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact hu_notin hb_mem2
                · exact hbx rfl
              · exact ihB a b hb1 hbS he2
            · intro w hwS ⟨e, he, hce⟩ v hv
              have hwx : w ≠ x := by
                intro h; subst h
                have heu : e = u := edge_of_head hnd he
                subst heu; exact h2 hce
              have hwu : w ≠ u := by
                intro h; subst h
                rw [edgesOf, List.mem_cons] at he
                rcases he with he1 | he2
                · rcases Sym2.eq_iff.mp he1 with ⟨h3, _⟩ | ⟨_, rfl⟩
                  · exact hwx h3
                  · exact h2 (hIsChord_symm _ _ hce)
                · exact ihA w e rfl hwS he2 hce
              have hfilt_edge : ∀ z, s(w, z) ∈ edgesOf (x :: u :: y :: r'') →
                  s(w, z) ∈ edgesOf (u :: y :: r'') := by
                intro z hz
                rw [edgesOf, List.mem_cons] at hz
                rcases hz with hz1 | hz2
                · exfalso
                  rcases Sym2.eq_iff.mp hz1 with ⟨h3, _⟩ | ⟨h3, _⟩
                  · exact hwx h3
                  · exact hwu h3
                · exact hz2
              exact ihC w hwS ⟨e, hfilt_edge e he, hce⟩ v (hfilt_edge v hv)

end ListHelpers

section MainProof

variable {V : Type} [Fintype V] [DecidableEq V]

def IsClosed (G : SimpleGraph V) {s t : V} (P : G.Walk s t) (S : Finset V) : Prop :=
  (∀ u ∈ S, u ∈ P.support) ∧
  (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
  (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
    P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
  (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
    P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
    ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)

omit [Fintype V] [DecidableEq V] in
lemma getVert_inj {G : SimpleGraph V} {s t : V} {P : G.Walk s t} (hP : P.IsPath)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length) (h : P.getVert i = P.getVert j) :
    i = j := by
  have h1 : P.support[i]'(by rw [P.length_support]; omega) = P.getVert i :=
    (P.getVert_eq_support_getElem hi).symm
  have h2 : P.support[j]'(by rw [P.length_support]; omega) = P.getVert j :=
    (P.getVert_eq_support_getElem hj).symm
  rw [← h1, ← h2] at h
  exact (List.Nodup.getElem_inj_iff hP.support_nodup).mp h

omit [Fintype V] [DecidableEq V] in
lemma case_consecutive {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (o : V) (ho : o ∉ P.support) (i : ℕ) (hi : i < P.length)
    (h1 : G.Adj (P.getVert i) o) (h2 : G.Adj o (P.getVert (i + 1))) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  let L1 := (List.range' 0 (i + 1)).map P.getVert
  let L2 := (List.range' (i + 1) (P.length - i)).map P.getVert
  let L := L1 ++ o :: L2
  have hL1_nd : L1.Nodup := nodup_range'_map (fun a b _ ha _ hb h =>
    getVert_inj hP (by omega) (by omega) h)
  have hL2_nd : L2.Nodup := nodup_range'_map (fun a b ha1 ha2 hb1 hb2 h =>
    getVert_inj hP (by omega) (by omega) h)
  have hdisj12 : ∀ x ∈ L1, x ∉ L2 := by
    intro x hx1 hx2
    simp only [L1, L2, List.mem_map, List.mem_range'_1] at hx1 hx2
    obtain ⟨a, ha, rfl⟩ := hx1
    obtain ⟨b, hb, hab⟩ := hx2
    have := getVert_inj hP (by omega) (by omega) hab.symm
    omega
  have ho1 : o ∉ L1 := by
    intro h
    simp only [L1, List.mem_map, List.mem_range'_1] at h
    obtain ⟨a, _, rfl⟩ := h
    exact ho (P.getVert_mem_support a)
  have ho2 : o ∉ L2 := by
    intro h
    simp only [L2, List.mem_map, List.mem_range'_1] at h
    obtain ⟨a, _, rfl⟩ := h
    exact ho (P.getVert_mem_support a)
  have hL_nd : L.Nodup := by
    refine List.nodup_append.mpr ⟨hL1_nd, List.nodup_cons.mpr ⟨ho2, hL2_nd⟩, ?_⟩
    intro x hx1 y hy hxy
    subst hxy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ho1 hx1
    · exact hdisj12 x hx1 hy'
  have hL1_ch : L1.IsChain G.Adj := isChain_range'_map (i + 1) 0 (fun m _ hm =>
    P.adj_getVert_succ (by omega))
  have hL2_ch : L2.IsChain G.Adj := isChain_range'_map (P.length - i) (i + 1) (fun m _ hm =>
    P.adj_getVert_succ (by omega))
  have hoL2_ch : (o :: L2).IsChain G.Adj := by
    have hL2_head : L2.head? = some (P.getVert (i + 1)) := head?_range'_map (by omega)
    cases hL2eq : L2 with
    | nil => simp [hL2eq] at hL2_head
    | cons y r =>
      rw [hL2eq] at hL2_head hL2_ch
      simp at hL2_head
      subst hL2_head
      exact List.isChain_cons_cons.mpr ⟨h2, hL2_ch⟩
  have hL_ch : L.IsChain G.Adj := by
    refine isChain_append_of_adj L1 (o :: L2) hL1_ch hoL2_ch (fun a b ha hb => ?_)
    have ha' : L1.getLast? = some (P.getVert i) := by
      have := getLast?_range'_map (f := P.getVert) (a := 0) (n := i + 1) (by omega)
      simpa only [Nat.zero_add, Nat.add_sub_cancel] using this
    rw [ha'] at ha
    simp at ha hb
    subst ha; subst hb
    exact h1
  have hhead : L.head? = some s := by
    have hne : L1 ≠ [] := by simp [L1, List.range'_succ]
    rw [List.head?_append_of_ne_nil _ hne, head?_range'_map (by omega), P.getVert_zero]
  have hlast : L.getLast? = some t := by
    rw [last_app]
    have hne : L2 ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [L2] at this
      omega
    rw [getLast?_cons_ne hne, getLast?_range'_map (by omega)]
    have : i + 1 + (P.length - i) - 1 = P.length := by omega
    rw [this, P.getVert_length]
  obtain ⟨Q, hQ⟩ := exists_walk G L s t hL_ch hhead hlast
  refine ⟨Q, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hQ]; exact hL_nd
  · have hQlen : Q.length + 1 = L.length := by rw [← hQ, SimpleGraph.Walk.length_support]
    have hLlen : L.length = P.length + 2 := by
      simp only [L, L1, L2, List.length_append, List.length_cons, List.length_map, List.length_range']
      omega
    omega

omit [Fintype V] [DecidableEq V] in
lemma splice_longer_subpath {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.length)
    (LQ : List V) (hLQ_nd : LQ.Nodup) (hLQ_ch : LQ.IsChain G.Adj)
    (hLQ_head : LQ.head? = some (P.getVert a))
    (hLQ_last : LQ.getLast? = some (P.getVert b))
    (hLQ_mem : ∀ v ∈ LQ, (∃ m, a ≤ m ∧ m ≤ b ∧ P.getVert m = v) ∨ v ∉ P.support)
    (hLQ_len : b - a + 1 < LQ.length) :
    ∃ W : G.Walk s t, W.IsPath ∧ P.length < W.length := by
  let Pref := (List.range' 0 a).map P.getVert
  let Suff := (List.range' (b + 1) (P.length - b)).map P.getVert
  let Full := Pref ++ LQ ++ Suff
  have hPref_nd : Pref.Nodup := nodup_range'_map (fun i j _ hi _ hj h =>
    getVert_inj hP (by omega) (by omega) h)
  have hSuff_nd : Suff.Nodup := nodup_range'_map (fun i j _ hi _ hj h =>
    getVert_inj hP (by omega) (by omega) h)
  have hdisj_PLQ : ∀ v ∈ Pref, v ∉ LQ := by
    intro v hvP hvL
    simp only [Pref, List.mem_map, List.mem_range'_1] at hvP
    obtain ⟨m, hm, rfl⟩ := hvP
    rcases hLQ_mem _ hvL with ⟨k, hka, hkb, hk⟩ | hnP
    · have := getVert_inj hP (by omega) (by omega) hk
      omega
    · exact hnP (P.getVert_mem_support m)
  have hdisj_LQS : ∀ v ∈ LQ, v ∉ Suff := by
    intro v hvL hvS
    simp only [Suff, List.mem_map, List.mem_range'_1] at hvS
    obtain ⟨m, hm, rfl⟩ := hvS
    rcases hLQ_mem _ hvL with ⟨k, hka, hkb, hk⟩ | hnP
    · have := getVert_inj hP (by omega) (by omega) hk
      omega
    · exact hnP (P.getVert_mem_support m)
  have hdisj_PS : ∀ v ∈ Pref, v ∉ Suff := by
    intro v hvP hvS
    simp only [Pref, Suff, List.mem_map, List.mem_range'_1] at hvP hvS
    obtain ⟨m1, hm1, rfl⟩ := hvP
    obtain ⟨m2, hm2, hm12⟩ := hvS
    have := getVert_inj hP (by omega) (by omega) hm12.symm
    omega
  have hFull_nd : Full.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hPref_nd, hLQ_nd, fun v hv1 w hv2 h => hdisj_PLQ v hv1 (h ▸ hv2)⟩, hSuff_nd, ?_⟩
    intro v hv1 w hv2 h
    subst h
    rcases List.mem_append.mp hv1 with h | h
    · exact hdisj_PS v h hv2
    · exact hdisj_LQS v h hv2
  have hPref_ch : Pref.IsChain G.Adj := isChain_range'_map a 0 (fun m _ hm =>
    P.adj_getVert_succ (by omega))
  have hSuff_ch : Suff.IsChain G.Adj := isChain_range'_map (P.length - b) (b + 1) (fun m _ hm =>
    P.adj_getVert_succ (by omega))
  have hLQ_ne : LQ ≠ [] := by
    intro h; rw [h] at hLQ_head; simp at hLQ_head
  have hPLQ_ch : (Pref ++ LQ).IsChain G.Adj := by
    refine isChain_append_of_adj Pref LQ hPref_ch hLQ_ch (fun u v hu hv => ?_)
    have ha_pos : 0 < a := by
      by_contra h
      have ha0 : a = 0 := by omega
      simp [Pref, ha0] at hu
    rw [getLast?_range'_map ha_pos] at hu
    rw [hLQ_head] at hv
    simp at hu hv; subst hu; subst hv
    have := P.adj_getVert_succ (by omega : a - 1 < P.length)
    have ha1 : a - 1 + 1 = a := by omega
    rwa [ha1] at this
  have hFull_ch : Full.IsChain G.Adj := by
    refine isChain_append_of_adj (Pref ++ LQ) Suff hPLQ_ch hSuff_ch (fun u v hu hv => ?_)
    rw [List.getLast?_append_of_ne_nil _ hLQ_ne, hLQ_last] at hu
    have hb_lt : 0 < P.length - b := by
      by_contra h
      have hb0 : P.length - b = 0 := by omega
      simp [Suff, hb0] at hv
    rw [head?_range'_map hb_lt] at hv
    simp at hu hv; subst hu; subst hv
    exact P.adj_getVert_succ (by omega)
  have hFull_head : Full.head? = some s := by
    dsimp only [Full]
    rw [List.append_assoc]
    by_cases ha0 : a = 0
    · simp only [Pref, ha0, List.range'_zero, List.map_nil, List.nil_append]
      rw [List.head?_append_of_ne_nil _ hLQ_ne, hLQ_head, ha0, P.getVert_zero]
    · have hne : Pref ≠ [] := by
        intro h; have := congrArg List.length h; simp [Pref] at this; omega
      rw [List.head?_append_of_ne_nil _ hne, head?_range'_map (by omega), P.getVert_zero]
  have hFull_last : Full.getLast? = some t := by
    dsimp only [Full]
    by_cases hb0 : P.length - b = 0
    · simp only [Suff, hb0, List.range'_zero, List.map_nil, List.append_nil]
      rw [List.getLast?_append_of_ne_nil _ hLQ_ne, hLQ_last]
      have hbeq : b = P.length := by omega
      rw [hbeq, P.getVert_length]
    · have hne : Suff ≠ [] := by
        intro h; have := congrArg List.length h; simp [Suff] at this; omega
      rw [List.getLast?_append_of_ne_nil _ hne, getLast?_range'_map (by omega)]
      have : b + 1 + (P.length - b) - 1 = P.length := by omega
      rw [this, P.getVert_length]
  obtain ⟨W, hW⟩ := exists_walk G Full s t hFull_ch hFull_head hFull_last
  refine ⟨W, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hW]; exact hFull_nd
  · have hWlen : W.length + 1 = Full.length := by rw [← hW, SimpleGraph.Walk.length_support]
    have hFlen : Full.length = a + LQ.length + (P.length - b) := by
      simp only [Full, Pref, Suff, List.length_append, List.length_map, List.length_range']
    omega

-- Core proof assuming no consecutive outside neighbor and a minimal closed set S
theorem solve_of_minimal_closed {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (hno_adj : ∀ o, o ∉ P.support → ∀ i < P.length,
      ¬ (G.Adj (P.getVert i) o ∧ G.Adj o (P.getVert (i + 1))))
    (S : Finset V) (hS : IsClosed G P S)
    (hmin : ∀ S' : Finset V, IsClosed G P S' → S.card ≤ S'.card) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  obtain ⟨hS_sub, hS_indep, ⟨i0, j0, k0, hi0j, hj0k, hk0, hi0S, hk0S, hj0nS, hj0nbr⟩, hS_closed⟩ := hS
  -- Step 1: bounds a, b of indices of S on P
  let I_S : Finset ℕ := (Finset.range (P.length + 1)).filter (fun m => P.getVert m ∈ S)
  have hI_S_ne : I_S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi0S⟩⟩
  let a : ℕ := I_S.min' hI_S_ne
  let b : ℕ := I_S.max' hI_S_ne
  have ha_mem : a ∈ I_S := Finset.min'_mem I_S hI_S_ne
  have hb_mem : b ∈ I_S := Finset.max'_mem I_S hI_S_ne
  have ha_le_len : a ≤ P.length := by
    have := (Finset.mem_filter.mp ha_mem).1; rw [Finset.mem_range] at this; omega
  have hb_le_len : b ≤ P.length := by
    have := (Finset.mem_filter.mp hb_mem).1; rw [Finset.mem_range] at this; omega
  have haS : P.getVert a ∈ S := (Finset.mem_filter.mp ha_mem).2
  have hbS : P.getVert b ∈ S := (Finset.mem_filter.mp hb_mem).2
  have ha_le_i0 : a ≤ i0 := Finset.min'_le I_S i0
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi0S⟩)
  have hk0_le_b : k0 ≤ b := Finset.le_max' I_S k0
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk0S⟩)
  have hab2 : a + 2 ≤ b := by omega
  have hS_idx : ∀ u ∈ S, ∃ m, a ≤ m ∧ m ≤ b ∧ P.getVert m = u := by
    intro u hu
    have hmem : u ∈ P.support := hS_sub u hu
    rw [walk_support_eq_range' P, List.mem_map] at hmem
    obtain ⟨m, hm, hmu⟩ := hmem
    rw [List.mem_range'_1] at hm
    have hmI : m ∈ I_S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmu.symm ▸ hu⟩
    exact ⟨m, Finset.min'_le I_S m hmI, Finset.le_max' I_S m hmI, hmu⟩
  have hS_no_consec : ∀ m < P.length, P.getVert m ∈ S → P.getVert (m + 1) ∉ S := by
    intro m hm hmS
    exact hS_indep (P.getVert m) hmS (P.getVert (m + 1))
      ((mem_edges_iff_getVert P _).mpr ⟨m, hm, rfl⟩)
  let s' : V := P.getVert a
  let t' : V := P.getVert b
  have hs't' : s' ≠ t' := fun h => by
    have := getVert_inj hP ha_le_len hb_le_len h
    omega
  -- Subpath lists P'List and P'Drop
  let P'List : List V := (List.range' a (b - a + 1)).map P.getVert
  let P'Drop : List V := (List.range' a (b - a)).map P.getVert
  have hP'List_eq : P'List = P'Drop ++ [t'] := by
    have h1 : List.range' a (b - a + 1) = List.range' a (b - a) ++ [b] := by
      have := (@List.range'_append a (b - a) 1 1).symm
      have h2 : a + 1 * (b - a) = b := by omega
      rw [h2] at this
      simpa [List.range'] using this
    simp [P'List, P'Drop, h1, t']
  have hP'List_nd : P'List.Nodup := nodup_range'_map (fun i j _ hi _ hj h =>
    getVert_inj hP (by omega) (by omega) h)
  have hP'Drop_nd : P'Drop.Nodup := nodup_range'_map (fun i j _ hi _ hj h =>
    getVert_inj hP (by omega) (by omega) h)
  have hmem_P'List : ∀ v, v ∈ P'List ↔ ∃ m, a ≤ m ∧ m ≤ b ∧ P.getVert m = v := by
    intro v
    simp only [P'List, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm.1, by omega, rfl⟩
    · rintro ⟨m, hm1, hm2, rfl⟩; exact ⟨m, ⟨hm1, by omega⟩, rfl⟩
  have hmem_P'Drop : ∀ v, v ∈ P'Drop ↔ ∃ m, a ≤ m ∧ m < b ∧ P.getVert m = v := by
    intro v
    simp only [P'Drop, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm.1, by omega, rfl⟩
    · rintro ⟨m, hm1, hm2, rfl⟩; exact ⟨m, ⟨hm1, by omega⟩, rfl⟩
  have hP'List_edges : ∀ e, e ∈ edgesOf P'List ↔
      ∃ m, a ≤ m ∧ m < b ∧ e = s(P.getVert m, P.getVert (m + 1)) := by
    intro e
    have := mem_edgesOf_range'_map (f := P.getVert) (b - a) a e
    have hba : a + (b - a) = b := by omega
    rwa [hba] at this
  have hP'List_edges_in_P : ∀ e, e ∈ edgesOf P'List → e ∈ P.edges := by
    intro e he
    obtain ⟨m, _, hmb, rfl⟩ := (hP'List_edges e).mp he
    exact (mem_edges_iff_getVert P _).mpr ⟨m, by omega, rfl⟩
  -- Inner ends E_in
  let E_in : Finset V :=
    ((Finset.Ioo a b).filter (fun m => P.getVert m ∉ S ∧
      (P.getVert (m - 1) ∈ S ∨ P.getVert (m + 1) ∈ S))).image P.getVert
  have hmem_E_in : ∀ e, e ∈ E_in ↔
      ∃ j, a < j ∧ j < b ∧ P.getVert j = e ∧ P.getVert j ∉ S ∧
        (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) := by
    intro e
    simp only [E_in, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨j, ⟨⟨hj1, hj2⟩, hjnS, hjnbr⟩, rfl⟩
      exact ⟨j, hj1, hj2, rfl, hjnS, hjnbr⟩
    · rintro ⟨j, hj1, hj2, rfl, hjnS, hjnbr⟩
      exact ⟨j, ⟨⟨hj1, hj2⟩, hjnS, hjnbr⟩, rfl⟩
  have hE_in_disj_S : ∀ e ∈ E_in, e ∉ S := by
    intro e he
    obtain ⟨j, _, _, rfl, hjnS, _⟩ := (hmem_E_in e).mp he
    exact hjnS
  have hE_in_sub_P'Drop : ∀ e ∈ E_in, e ∈ P'Drop := by
    intro e he
    obtain ⟨j, hj1, hj2, rfl, _, _⟩ := (hmem_E_in e).mp he
    exact (hmem_P'Drop _).mpr ⟨j, by omega, hj2, rfl⟩
  -- Canonical u_of (for outside vertices with a neighbor in S) and o_of (for inner ends)
  let u_of : V → V := fun o =>
    if h : ∃ u ∈ S, G.Adj o u then Classical.choose h else s'
  have hu_of_spec : ∀ o, (∃ u ∈ S, G.Adj o u) → u_of o ∈ S ∧ G.Adj o (u_of o) := by
    intro o h
    simp only [u_of, dif_pos h]
    exact Classical.choose_spec h
  have hE_in_has_o : ∀ e ∈ E_in, ∃ o, o ∉ P.support ∧ G.Adj e o ∧ ∃ u ∈ S, G.Adj o u := by
    intro e he
    obtain ⟨j, hj1, hj2, rfl, hjnS, hjnbr⟩ := (hmem_E_in e).mp he
    exact hS_closed a j b hj1 hj2 hb_le_len haS hbS hjnS hjnbr
  let o_of : V → V := fun e =>
    if h : e ∈ E_in then Classical.choose (hE_in_has_o e h) else s'
  have ho_of_spec : ∀ e ∈ E_in, o_of e ∉ P.support ∧ G.Adj e (o_of e) ∧
      ∃ u ∈ S, G.Adj (o_of e) u := by
    intro e he
    simp only [o_of, dif_pos he]
    exact Classical.choose_spec (hE_in_has_o e he)
  let u_ch : V → V := fun e => u_of (o_of e)
  have hu_ch_mem_S : ∀ e ∈ E_in, u_ch e ∈ S := fun e he =>
    (hu_of_spec (o_of e) (ho_of_spec e he).2.2).1
  have hu_ch_adj : ∀ e ∈ E_in, G.Adj (o_of e) (u_ch e) := fun e he =>
    (hu_of_spec (o_of e) (ho_of_spec e he).2.2).2
  have hu_ch_not_Pedge : ∀ e ∈ E_in, s(e, u_ch e) ∉ P.edges := by
    intro e he hmem
    obtain ⟨m, hm, heq⟩ := (mem_edges_iff_getVert P _).mp hmem
    have ho_nP := (ho_of_spec e he).1
    have h1 := (ho_of_spec e he).2.1
    have h2 := hu_ch_adj e he
    set o := o_of e
    rcases Sym2.eq_iff.mp heq with ⟨he1, hu1⟩ | ⟨he1, hu1⟩
    · rw [he1] at h1; rw [hu1] at h2
      exact hno_adj o ho_nP m hm ⟨h1, h2⟩
    · rw [he1] at h1; rw [hu1] at h2
      exact hno_adj o ho_nP m hm ⟨h2.symm, h1.symm⟩
  have hu_ch_not_P'edge : ∀ e ∈ E_in, s(e, u_ch e) ∉ edgesOf P'List :=
    fun e he hmem => hu_ch_not_Pedge e he (hP'List_edges_in_P _ hmem)
  -- Chord graph H
  let H : SimpleGraph V := {
    Adj := fun x y =>
      s(x, y) ∈ edgesOf P'List ∨ (x ∈ E_in ∧ y = u_ch x) ∨ (y ∈ E_in ∧ x = u_ch y)
    symm := ⟨fun x y h => by
      rcases h with h1 | h1 | h1
      · left; rwa [Sym2.eq_swap]
      · right; right; exact h1
      · right; left; exact h1⟩
    loopless := ⟨fun x h => by
      rcases h with h1 | ⟨hx, hEq⟩ | ⟨hx, hEq⟩
      · obtain ⟨m, _, hmb, heq⟩ := (hP'List_edges _).mp h1
        rcases Sym2.eq_iff.mp heq with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        · have := getVert_inj hP (by omega) (by omega) (h2.symm.trans h3)
          omega
      · exact hE_in_disj_S x hx (hEq ▸ hu_ch_mem_S x hx)
      · exact hE_in_disj_S x hx (hEq.symm ▸ hu_ch_mem_S x hx)⟩
  }
  have hH_no_SS : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y := by
    intro x hx y hy hxy
    rcases hxy with h1 | ⟨hxE, _⟩ | ⟨hyE, _⟩
    · exact hS_indep x hx y (hP'List_edges_in_P _ h1) hy
    · exact hE_in_disj_S x hxE hx
    · exact hE_in_disj_S y hyE hy
  have hH_nbr_of_S : ∀ y ∈ S, ∀ x, H.Adj y x → x ∈ E_in := by
    intro y hy x hyx
    rcases hyx with h1 | ⟨hyE, _⟩ | ⟨hxE, _⟩
    · obtain ⟨m, hma, hmb, heq⟩ := (hP'List_edges _).mp h1
      rcases Sym2.eq_iff.mp heq with ⟨hym, hxm⟩ | ⟨hym, hxm⟩
      · -- y = P.getVert m, x = P.getVert (m + 1)
        have hxm_nS : P.getVert (m + 1) ∉ S := hS_no_consec m (by omega) (hym ▸ hy)
        have hmb1 : m + 1 < b := by
          by_contra h
          have : m + 1 = b := by omega
          exact hxm_nS (this ▸ hbS)
        exact (hmem_E_in x).mpr ⟨m + 1, by omega, hmb1, hxm.symm, hxm_nS, Or.inl (by simpa using hym ▸ hy)⟩
      · -- y = P.getVert (m + 1), x = P.getVert m
        have hxm_nS : P.getVert m ∉ S := fun hmS => hS_no_consec m (by omega) hmS (hym ▸ hy)
        have hma1 : a < m := by
          by_contra h
          have : m = a := by omega
          exact hxm_nS (this ▸ haS)
        exact (hmem_E_in x).mpr ⟨m, hma1, hmb, hxm.symm, hxm_nS, Or.inr (hym ▸ hy)⟩
    · exact absurd hy (hE_in_disj_S y hyE)
    · exact hxE
  -- Lollipop setup on V' \ {t'}
  let IsX : List V → Prop := fun l =>
    l.Nodup ∧ l.IsChain H.Adj ∧ l.getLast? = some s' ∧ l.Perm P'Drop ∧
    (∀ m, a ≤ m → m < b → P.getVert m ∉ S → P.getVert (m + 1) ∉ S →
      s(P.getVert m, P.getVert (m + 1)) ∈ edgesOf l) ∧
    (∃ e ∈ E_in, l.head? = some e)
  let IsDart : List V → V → Prop := fun l y =>
    ∃ e p rest, l = e :: p :: rest ∧ y ∈ S ∧ H.Adj e y ∧ y ≠ p
  -- Every l in X has exactly 2 darts!
  have hdart_card : ∀ l, IsX l → (Finset.univ.filter (fun y => IsDart l y)).card = 2 := by
    intro l ⟨hnd, hch, _, hperm, hforced, ⟨e, heE, hhead⟩⟩
    have hlen : l.length = b - a := by
      rw [hperm.length_eq]
      simp [P'Drop]
    cases l with
    | nil => simp at hlen; omega
    | cons e' r =>
      simp at hhead
      subst hhead
      cases r with
      | nil => simp at hlen; omega
      | cons p rest =>
        obtain ⟨j, hj1, hj2, rfl, hjnS, hjnbr⟩ := (hmem_E_in e').mp heE
        -- Characterize neighbors of P.getVert j in H that lie in S
        have hH_S_nbrs : ∀ y, y ∈ S ∧ H.Adj (P.getVert j) y ↔
            y ∈ S ∧ (y = P.getVert (j - 1) ∨ y = P.getVert (j + 1) ∨ y = u_ch (P.getVert j)) := by
          intro y
          constructor
          · rintro ⟨hyS, hadj⟩
            refine ⟨hyS, ?_⟩
            rcases hadj with h1 | ⟨_, rfl⟩ | ⟨hyE, _⟩
            · obtain ⟨m, hma, hmb, heq⟩ := (hP'List_edges _).mp h1
              rcases Sym2.eq_iff.mp heq with ⟨hjm, hym⟩ | ⟨hjm, hym⟩
              · have hm : m = j := getVert_inj hP (by omega) (by omega) hjm.symm
                subst hm; right; left; exact hym
              · have hm : m + 1 = j := getVert_inj hP (by omega) (by omega) hjm.symm
                have : m = j - 1 := by omega
                subst this; left; exact hym
            · right; right; rfl
            · exact absurd hyS (hE_in_disj_S y hyE)
          · rintro ⟨hyS, rfl | rfl | rfl⟩
            · refine ⟨hyS, Or.inl ((hP'List_edges _).mpr ⟨j - 1, by omega, by omega, ?_⟩)⟩
              have : j - 1 + 1 = j := by omega
              rw [this, Sym2.eq_swap]
            · exact ⟨hyS, Or.inl ((hP'List_edges _).mpr ⟨j, by omega, hj2, rfl⟩)⟩
            · exact ⟨hyS, Or.inr (Or.inl ⟨heE, rfl⟩)⟩
        have hdart_iff : ∀ y, IsDart (P.getVert j :: p :: rest) y ↔
            y ∈ S ∧ H.Adj (P.getVert j) y ∧ y ≠ p := by
          intro y
          constructor
          · rintro ⟨e1, p1, r1, heq, hyS, hadj, hne⟩
            obtain ⟨rfl, h2⟩ := List.cons.inj heq
            obtain ⟨rfl, rfl⟩ := List.cons.inj h2
            exact ⟨hyS, hadj, hne⟩
          · rintro ⟨hyS, hadj, hne⟩
            exact ⟨P.getVert j, p, rest, rfl, hyS, hadj, hne⟩
        have hjp_adj : H.Adj (P.getVert j) p := (List.isChain_cons_cons.mp hch).1
        have hne_prev_next : P.getVert (j - 1) ≠ P.getVert (j + 1) := fun h => by
          have := getVert_inj hP (by omega) (by omega) h
          omega
        have hne_prev_u : P.getVert (j - 1) ≠ u_ch (P.getVert j) := fun h => by
          apply hu_ch_not_P'edge _ heE
          rw [← h]
          exact (hP'List_edges _).mpr ⟨j - 1, by omega, by omega, by
            have : j - 1 + 1 = j := (by omega); rw [this, Sym2.eq_swap]⟩
        have hne_next_u : P.getVert (j + 1) ≠ u_ch (P.getVert j) := fun h => by
          apply hu_ch_not_P'edge _ heE
          rw [← h]
          exact (hP'List_edges _).mpr ⟨j, by omega, hj2, rfl⟩
        have huS : u_ch (P.getVert j) ∈ S := hu_ch_mem_S _ heE
        by_cases hprevS : P.getVert (j - 1) ∈ S
        · by_cases hnextS : P.getVert (j + 1) ∈ S
          · -- Both j-1 and j+1 are in S: 3 distinct S-neighbors, p is one of them
            have hp_in : p ∈ ({P.getVert (j - 1), P.getVert (j + 1), u_ch (P.getVert j)} : Finset V) := by
              rcases hjp_adj with h1 | ⟨_, rfl⟩ | ⟨hpE, hEq⟩
              · obtain ⟨m, hma, hmb, heq⟩ := (hP'List_edges _).mp h1
                rcases Sym2.eq_iff.mp heq with ⟨hjm, hpm⟩ | ⟨hjm, hpm⟩
                · have hm : m = j := getVert_inj hP (by omega) (by omega) hjm.symm
                  subst hm; simp [hpm]
                · have hm : m + 1 = j := getVert_inj hP (by omega) (by omega) hjm.symm
                  have : m = j - 1 := by omega
                  subst this; simp [hpm]
              · simp
              · exfalso
                exact absurd (hEq ▸ hu_ch_mem_S p hpE) hjnS
            have hfilt : Finset.univ.filter (fun y => IsDart (P.getVert j :: p :: rest) y) =
                ({P.getVert (j - 1), P.getVert (j + 1), u_ch (P.getVert j)} : Finset V).erase p := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdart_iff,
                Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hyS, hadj, hne⟩
                exact ⟨hne, ((hH_S_nbrs y).mp ⟨hyS, hadj⟩).2⟩
              · rintro ⟨hne, rfl | rfl | rfl⟩
                · exact ⟨hprevS, ((hH_S_nbrs _).mpr ⟨hprevS, Or.inl rfl⟩).2, hne⟩
                · exact ⟨hnextS, ((hH_S_nbrs _).mpr ⟨hnextS, Or.inr (Or.inl rfl)⟩).2, hne⟩
                · exact ⟨huS, ((hH_S_nbrs _).mpr ⟨huS, Or.inr (Or.inr rfl)⟩).2, hne⟩
            rw [hfilt, Finset.card_erase_of_mem hp_in]
            have hcard3 : ({P.getVert (j - 1), P.getVert (j + 1), u_ch (P.getVert j)} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_prev_next, hne_prev_u]),
                Finset.card_insert_of_notMem (by simp [hne_next_u]), Finset.card_singleton]
            omega
          · -- j-1 in S, j+1 not in S: forced edge gives p = P.getVert (j+1)
            have hfe : s(P.getVert j, P.getVert (j + 1)) ∈ edgesOf (P.getVert j :: p :: rest) :=
              hforced j (by omega) hj2 hjnS hnextS
            have hp_eq : P.getVert (j + 1) = p := edge_of_head hnd hfe
            have hfilt : Finset.univ.filter (fun y => IsDart (P.getVert j :: p :: rest) y) =
                ({P.getVert (j - 1), u_ch (P.getVert j)} : Finset V) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdart_iff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hyS, hadj, _⟩
                rcases ((hH_S_nbrs y).mp ⟨hyS, hadj⟩).2 with rfl | rfl | rfl
                · left; rfl
                · exact absurd hyS hnextS
                · right; rfl
              · rintro (rfl | rfl)
                · exact ⟨hprevS, ((hH_S_nbrs _).mpr ⟨hprevS, Or.inl rfl⟩).2, by
                    rw [← hp_eq]; exact hne_prev_next⟩
                · exact ⟨huS, ((hH_S_nbrs _).mpr ⟨huS, Or.inr (Or.inr rfl)⟩).2, by
                    rw [← hp_eq]; exact hne_next_u.symm⟩
            rw [hfilt, Finset.card_insert_of_notMem (by simp [hne_prev_u]), Finset.card_singleton]
        · -- j-1 not in S, so j+1 must be in S
          have hnextS : P.getVert (j + 1) ∈ S := hjnbr.resolve_left hprevS
          have hfe : s(P.getVert j, P.getVert (j - 1)) ∈ edgesOf (P.getVert j :: p :: rest) := by
            have := hforced (j - 1) (by omega) (by omega) hprevS
              (by have : j - 1 + 1 = j := (by omega); rwa [this])
            have hjj : j - 1 + 1 = j := by omega
            rw [hjj, Sym2.eq_swap] at this
            exact this
          have hp_eq : P.getVert (j - 1) = p := edge_of_head hnd hfe
          have hfilt : Finset.univ.filter (fun y => IsDart (P.getVert j :: p :: rest) y) =
              ({P.getVert (j + 1), u_ch (P.getVert j)} : Finset V) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdart_iff,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hyS, hadj, _⟩
              rcases ((hH_S_nbrs y).mp ⟨hyS, hadj⟩).2 with rfl | rfl | rfl
              · exact absurd hyS hprevS
              · left; rfl
              · right; rfl
            · rintro (rfl | rfl)
              · exact ⟨hnextS, ((hH_S_nbrs _).mpr ⟨hnextS, Or.inr (Or.inl rfl)⟩).2, by
                  rw [← hp_eq]; exact hne_prev_next.symm⟩
              · exact ⟨huS, ((hH_S_nbrs _).mpr ⟨huS, Or.inr (Or.inr rfl)⟩).2, by
                  rw [← hp_eq]; exact hne_prev_u.symm⟩
          rw [hfilt, Finset.card_insert_of_notMem (by simp [hne_next_u]), Finset.card_singleton]
  -- Involution on darts (l, y) with y ≠ t'
  have hrot_spec : ∀ l y, IsX l → IsDart l y → y ≠ t' →
      IsX (rot y l) ∧ IsDart (rot y l) y ∧ rot y (rot y l) = l ∧ rot y l ≠ l := by
    intro l y hX hD hyt'
    obtain ⟨e1, p, rest, hl_eq, hyS, hadj, hyp⟩ := hD
    subst hl_eq
    obtain ⟨hnd, hch, hlast, hperm, hforced, _⟩ := hX
    have hy_in_drop : y ∈ P'Drop := by
      obtain ⟨m, hma, hmb, rfl⟩ := hS_idx y hyS
      have hmb' : m < b := by
        by_contra h
        have : m = b := by omega
        exact hyt' (this ▸ rfl)
      exact (hmem_P'Drop _).mpr ⟨m, hma, hmb', rfl⟩
    have hy_in_l : y ∈ e1 :: p :: rest := hperm.mem_iff.mpr hy_in_drop
    have hye1 : y ≠ e1 := (H.ne_of_adj hadj).symm
    have hy_in_rest : y ∈ rest := by
      rcases List.mem_cons.mp hy_in_l with rfl | h1
      · exact absurd rfl hye1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact absurd rfl hyp
        · exact h2
    obtain ⟨B0, A, rfl⟩ := List.append_of_mem hy_in_rest
    -- Write p :: B0 = B.reverse ++ [e']
    have hne_pB0 : (p :: B0).reverse ≠ [] := by simp
    obtain ⟨e', B, hrev⟩ := List.exists_cons_of_ne_nil hne_pB0
    have hpB0 : p :: B0 = B.reverse ++ [e'] := by
      simpa using congrArg List.reverse hrev
    have hl : e1 :: p :: (B0 ++ y :: A) = (e1 :: (B.reverse ++ [e'])) ++ y :: A := by
      calc e1 :: p :: (B0 ++ y :: A)
          = e1 :: ((p :: B0) ++ y :: A) := rfl
        _ = e1 :: ((B.reverse ++ [e']) ++ y :: A) := by rw [hpB0]
        _ = (e1 :: (B.reverse ++ [e'])) ++ y :: A := by simp
    have hypre : y ∉ e1 :: (B.reverse ++ [e']) := by
      rw [hl] at hnd
      have := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
      intro h; exact this (List.mem_append_left _ h)
    have hrot : rot y (e1 :: p :: (B0 ++ y :: A)) =
        (e1 :: (B.reverse ++ [e'])).reverse ++ y :: A := by
      rw [hl]; exact rot_eq y _ A hypre
    have hform : (e1 :: (B.reverse ++ [e'])).reverse ++ y :: A =
        e' :: (B ++ e1 :: y :: A) := by simp
    have hperm_rot : ((e1 :: (B.reverse ++ [e'])).reverse ++ y :: A).Perm
        ((e1 :: (B.reverse ++ [e'])) ++ y :: A) :=
      (List.reverse_perm _).append_right _
    have hch2 := hch
    rw [hl, List.isChain_split] at hch2
    have he'y : H.Adj e' y := by
      have h3 : (e1 :: (B.reverse ++ [e']) ++ [y]) = (e1 :: B.reverse) ++ e' :: y :: [] := by simp
      have h4 := hch2.1
      rw [h3, List.isChain_append_cons_cons] at h4
      exact h4.2.1
    have he'E : e' ∈ E_in := hH_nbr_of_S y hyS e' he'y.symm
    have he1_ne_e' : e' ≠ e1 := by
      intro h
      rw [hl] at hnd
      exact (List.nodup_cons.mp hnd).1 (by simp [h])
    rw [hrot]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hl] at hnd; exact hperm_rot.nodup_iff.mpr hnd
    · rw [List.isChain_split]
      refine ⟨?_, hch2.2⟩
      have h5 : (e1 :: (B.reverse ++ [e'])).reverse ++ [y] =
          (y :: e1 :: (B.reverse ++ [e'])).reverse := by simp
      rw [h5, List.isChain_reverse, List.isChain_cons_cons]
      exact ⟨hadj, (hch2.1.left_of_append).imp (fun u v h => h.symm)⟩
    · rw [last_app]; rw [hl, last_app] at hlast; exact hlast
    · rw [hl] at hperm; exact hperm_rot.trans hperm
    · -- Forced edges preserved: only deleted edge is s(e', y), and y in S!
      intro m hma hmb hmnS hm1nS
      have hfe := hforced m hma hmb hmnS hm1nS
      rw [hl] at hfe
      have hpre_split : (e1 :: (B.reverse ++ [e'])) ++ y :: A =
          (e1 :: B.reverse) ++ [e'] ++ y :: A := by simp
      rw [hpre_split, edgesOf_append_cons] at hfe
      have hrot_split : (e1 :: (B.reverse ++ [e'])).reverse ++ y :: A =
          (e' :: B) ++ [e1] ++ y :: A := by simp
      rw [hrot_split, edgesOf_append_cons]
      simp only [List.mem_append, List.mem_cons] at hfe ⊢
      rcases hfe with h1 | h1 | h1
      · left
        have hrev_eq : ((e' :: B) ++ [e1]) = ((e1 :: B.reverse) ++ [e']).reverse := by simp
        rw [hrev_eq, mem_edgesOf_reverse]
        exact h1
      · exfalso
        rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact hm1nS (h2 ▸ hyS)
        · exact hmnS (h2 ▸ hyS)
      · right; right; exact h1
    · exact ⟨e', he'E, by rw [hform]; rfl⟩
    · -- IsDart (rot y l) y
      rw [hform]
      cases hB : B with
      | nil =>
        refine ⟨e', e1, y :: A, rfl, hyS, he'y, hye1⟩
      | cons b0 B' =>
        have hyb0 : y ≠ b0 := fun h => hypre (by simp [hB, h])
        refine ⟨e', b0, B' ++ e1 :: y :: A, by simp, hyS, he'y, hyb0⟩
    · -- Involutive: rot y (rot y l) = l
      have hy2 : y ∉ (e1 :: (B.reverse ++ [e'])).reverse := by
        rw [List.mem_reverse]; exact hypre
      rw [rot_eq y _ A hy2, List.reverse_reverse, ← hl]
    · -- Non-fixed
      rw [hform]
      intro h
      exact he1_ne_e' (List.cons.inj h).1
  -- Finite set Xset of all l satisfying IsX
  let NL : Finset (List V) :=
    (Finset.univ : Finset {l : List V // l.Nodup}).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_NL : ∀ l : List V, l ∈ NL ↔ l.Nodup := by intro l; simp [NL]
  let Xset : Finset (List V) := NL.filter IsX
  have hmem_Xset : ∀ l : List V, l ∈ Xset ↔ IsX l := by
    intro l
    simp only [Xset, Finset.mem_filter, hmem_NL]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have htwo_zero : ∀ c : ZMod 2, c + c = 0 := by decide
  -- Total sum of darts over Xset x univ is 0 in ZMod 2
  have hsum_all : ∑ l ∈ Xset, ∑ y : V, (if IsDart l y then (1 : ZMod 2) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have hcard2 := hdart_card l ((hmem_Xset l).mp hl)
    have h1 : ∑ y : V, (if IsDart l y then (1 : ZMod 2) else 0) =
        ((Finset.univ.filter (fun y => IsDart l y)).card : ZMod 2) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [h1, hcard2]
    decide
  -- Sum of darts over Xset x (univ.erase t') is 0 in ZMod 2 by involution
  have hsum_non_t : ∑ p ∈ Xset ×ˢ (Finset.univ.erase t'),
      (if IsDart p.1 p.2 then (1 : ZMod 2) else 0) = 0 := by
    let iota : List V × V → List V × V := fun p =>
      if IsDart p.1 p.2 then (rot p.2 p.1, p.2) else p
    refine Finset.sum_involution (fun p _ => iota p) ?_ ?_ ?_ ?_
    · intro p hp
      have hX : IsX p.1 := (hmem_Xset p.1).mp (Finset.mem_product.mp hp).1
      have hyt' : p.2 ≠ t' := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      by_cases hD : IsDart p.1 p.2
      · have h := hrot_spec p.1 p.2 hX hD hyt'
        simp only [iota, if_pos hD, if_pos h.2.1]
        exact htwo_zero 1
      · simp [iota, hD]
    · intro p hp hne
      have hX : IsX p.1 := (hmem_Xset p.1).mp (Finset.mem_product.mp hp).1
      have hyt' : p.2 ≠ t' := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      by_cases hD : IsDart p.1 p.2
      · have h := hrot_spec p.1 p.2 hX hD hyt'
        simp only [iota, if_pos hD]
        intro heq
        exact h.2.2.2 (congrArg Prod.fst heq)
      · simp [hD] at hne
    · intro p hp
      have hX : IsX p.1 := (hmem_Xset p.1).mp (Finset.mem_product.mp hp).1
      have hyt' : p.2 ≠ t' := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      by_cases hD : IsDart p.1 p.2
      · have h := hrot_spec p.1 p.2 hX hD hyt'
        simp only [iota, if_pos hD]
        exact Finset.mem_product.mpr ⟨(hmem_Xset _).mpr h.1, (Finset.mem_product.mp hp).2⟩
      · simp only [iota, if_neg hD]; exact hp
    · intro p hp
      have hX : IsX p.1 := (hmem_Xset p.1).mp (Finset.mem_product.mp hp).1
      have hyt' : p.2 ≠ t' := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      by_cases hD : IsDart p.1 p.2
      · have h := hrot_spec p.1 p.2 hX hD hyt'
        simp only [iota, if_pos hD, if_pos h.2.1]
        exact Prod.ext h.2.2.1 rfl
      · simp only [iota, if_neg hD]
  -- Therefore the number of l in Xset with IsDart l t' is even!
  have heven_t : Even (Xset.filter (fun l => IsDart l t')).card := by
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter]
    push_cast
    have hsplit : ∑ l ∈ Xset, (if IsDart l t' then (1 : ZMod 2) else 0) +
        ∑ p ∈ Xset ×ˢ (Finset.univ.erase t'), (if IsDart p.1 p.2 then (1 : ZMod 2) else 0) =
        ∑ l ∈ Xset, ∑ y : V, (if IsDart l y then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_product, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      exact Finset.add_sum_erase Finset.univ (fun y => if IsDart l y then (1 : ZMod 2) else 0)
        (Finset.mem_univ t')
    rw [hsum_non_t, add_zero] at hsplit
    exact hsplit.trans hsum_all
  -- Show l0 := P'Drop.reverse is in Xset.filter (IsDart · t')
  let l0 : List V := P'Drop.reverse
  have hl0_in : l0 ∈ Xset.filter (fun l => IsDart l t') := by
    rw [Finset.mem_filter, hmem_Xset]
    have hbm1_nS : P.getVert (b - 1) ∉ S := fun h =>
      hS_no_consec (b - 1) (by omega) h (by have : b - 1 + 1 = b := (by omega); rwa [this])
    have hbm1_E : P.getVert (b - 1) ∈ E_in :=
      (hmem_E_in _).mpr ⟨b - 1, by omega, by omega, rfl, hbm1_nS,
        Or.inr (by have : b - 1 + 1 = b := (by omega); rw [this]; exact hbS)⟩
    have hP'Drop_ch : P'Drop.IsChain H.Adj :=
      isChain_range'_map (b - a) a (fun m hma hm =>
        Or.inl ((hP'List_edges _).mpr ⟨m, hma, by omega, rfl⟩))
    have hP'Drop_split : P'Drop = (List.range' a (b - a - 2)).map P.getVert ++
        [P.getVert (b - 2), P.getVert (b - 1)] := by
      have h1 : List.range' a (b - a) = List.range' a (b - a - 2) ++ [b - 2, b - 1] := by
        have := (@List.range'_append a (b - a - 2) 2 1).symm
        have h2 : a + 1 * (b - a - 2) = b - 2 := by omega
        have h3 : b - a - 2 + 2 = b - a := by omega
        have h4 : b - 2 + 1 = b - 1 := by omega
        rw [h2, h3] at this
        simpa [List.range', h4] using this
      simp [P'Drop, h1]
    have hl0_form : l0 = P.getVert (b - 1) :: P.getVert (b - 2) ::
        ((List.range' a (b - a - 2)).map P.getVert).reverse := by
      simp [l0, hP'Drop_split]
    refine ⟨⟨List.nodup_reverse.mpr hP'Drop_nd, ?_, ?_, List.reverse_perm _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]; exact hP'Drop_ch.imp (fun x y h => h.symm)
    · rw [List.getLast?_reverse, head?_range'_map (by omega)]
    · intro m hma hmb hmnS hm1nS
      rw [mem_edgesOf_reverse]
      have hmb' : m < b - 1 := by
        by_contra h
        have : m + 1 = b := by omega
        exact hm1nS (this ▸ hbS)
      have h1 : b - a = (b - a - 1) + 1 := by omega
      have h2 := (mem_edgesOf_range'_map (f := P.getVert) (b - a - 1) a
        s(P.getVert m, P.getVert (m + 1))).mpr ⟨m, hma, by omega, rfl⟩
      rw [← h1] at h2
      exact h2
    · exact ⟨P.getVert (b - 1), hbm1_E, by rw [hl0_form]; rfl⟩
    · refine ⟨P.getVert (b - 1), P.getVert (b - 2), _, hl0_form, hbS, ?_, ?_⟩
      · exact Or.inl ((hP'List_edges _).mpr ⟨b - 1, by omega, by omega, by
          have : b - 1 + 1 = b := (by omega); rw [this]⟩)
      · intro h
        have := getVert_inj hP hb_le_len (by omega) h
        omega
  have hcard_gt1 : 1 < (Xset.filter (fun l => IsDart l t')).card := by
    have hpos := Finset.card_pos.mpr ⟨l0, hl0_in⟩
    rcases heven_t with ⟨c, hc⟩
    omega
  obtain ⟨l1, hl1_in, hl1_ne⟩ := Finset.exists_mem_ne hcard_gt1 l0
  rw [Finset.mem_filter, hmem_Xset] at hl1_in
  obtain ⟨⟨hl1_nd, hl1_ch, hl1_last, hl1_perm, hl1_forced, _⟩, ⟨e1, p1, r1, hl1_eq, _, he1t', _⟩⟩ := hl1_in
  -- Build Q := (t' :: l1).reverse
  let Q : List V := (t' :: l1).reverse
  have ht'_notin_l1 : t' ∉ l1 := by
    intro h
    have h1 := hl1_perm.mem_iff.mp h
    obtain ⟨m, _, hmb, hm⟩ := (hmem_P'Drop t').mp h1
    have := getVert_inj hP (by omega) hb_le_len hm
    omega
  have hQ_nd : Q.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨ht'_notin_l1, hl1_nd⟩)
  have hQ_ch : Q.IsChain H.Adj := by
    rw [List.isChain_reverse]
    have : (t' :: l1).IsChain H.Adj := by
      rw [hl1_eq] at hl1_ch ⊢
      exact List.isChain_cons_cons.mpr ⟨he1t'.symm, hl1_ch⟩
    exact this.imp (fun x y h => h.symm)
  have hQ_head : Q.head? = some s' := by
    have hne : l1 ≠ [] := by rw [hl1_eq]; simp
    rw [List.head?_reverse, getLast?_cons_ne hne, hl1_last]
  have hQ_last : Q.getLast? = some t' := by
    rw [List.getLast?_reverse]; rfl
  have hQ_perm : Q.Perm P'List := by
    rw [hP'List_eq]
    have h1 : (t' :: l1).Perm (P'Drop ++ [t']) :=
      (hl1_perm.cons t').trans (List.perm_append_singleton t' P'Drop).symm
    exact (List.reverse_perm _).trans h1
  have hQ_ne : Q ≠ P'List := by
    intro h
    apply hl1_ne
    have h1 : t' :: l1 = P'List.reverse := by
      simpa [Q] using congrArg List.reverse h
    rw [hP'List_eq, List.reverse_append] at h1
    simp only [List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
    exact h1.2
  -- Lifting Q to G!
  let IsChord : V → V → Prop := fun x y => H.Adj x y ∧ s(x, y) ∉ edgesOf P'List
  have hIsChord_symm : ∀ x y, IsChord x y → IsChord y x := by
    intro x y h
    exact ⟨SimpleGraph.Adj.symm h.1, fun h' => h.2 (by rwa [Sym2.eq_swap])⟩
  have hIsChord_char : ∀ x y, IsChord x y →
      (x ∈ E_in ∧ y = u_ch x) ∨ (y ∈ E_in ∧ x = u_ch y) := by
    intro x y h
    rcases h.1 with h3 | h3 | h3
    · exact absurd h3 h.2
    · exact Or.inl h3
    · exact Or.inr h3
  let chordO : V → V → V := fun x y => if x ∈ E_in then o_of x else o_of y
  have hchordO_spec : ∀ x y, IsChord x y →
      chordO x y ∉ P.support ∧ G.Adj x (chordO x y) ∧ G.Adj (chordO x y) y ∧
      u_of (chordO x y) = (if x ∈ S then x else y) := by
    intro x y hc
    rcases hIsChord_char x y hc with ⟨hxE, rfl⟩ | ⟨hyE, rfl⟩
    · have hxnS : x ∉ S := hE_in_disj_S x hxE
      simp only [chordO, if_pos hxE, if_neg hxnS]
      exact ⟨(ho_of_spec x hxE).1, (ho_of_spec x hxE).2.1, hu_ch_adj x hxE, rfl⟩
    · have hynS : y ∉ S := hE_in_disj_S y hyE
      have huS : u_ch y ∈ S := hu_ch_mem_S y hyE
      have hunE : u_ch y ∉ E_in := fun h => hE_in_disj_S _ h huS
      simp only [chordO, if_neg hunE, if_pos huS]
      exact ⟨(ho_of_spec y hyE).1, (hu_ch_adj y hyE).symm, (ho_of_spec y hyE).2.1.symm, rfl⟩
  have hIsChord_S : ∀ x y, IsChord x y → x ∉ S → y ∈ S := by
    intro x y hc hxnS
    rcases hIsChord_char x y hc with ⟨hxE, rfl⟩ | ⟨hyE, hEq⟩
    · exact hu_ch_mem_S x hxE
    · exact absurd (hEq ▸ hu_ch_mem_S y hyE) hxnS
  have hP'adj : ∀ x y, H.Adj x y → ¬ IsChord x y → G.Adj x y := by
    intro x y hxy hnc
    have he : s(x, y) ∈ edgesOf P'List := by by_contra h; exact hnc ⟨hxy, h⟩
    obtain ⟨m, _, hmb, heq⟩ := (hP'List_edges _).mp he
    have hadj := P.adj_getVert_succ (by omega : m < P.length)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hQ_sub_P : ∀ v ∈ Q, v ∈ P.support := by
    intro v hv
    obtain ⟨m, _, _, rfl⟩ := (hmem_P'List v).mp (hQ_perm.mem_iff.mp hv)
    exact P.getVert_mem_support m
  by_cases hlonger : Q.length < (liftList S IsChord chordO Q).length
  · have hQlen : Q.length = b - a + 1 := by
      rw [hQ_perm.length_eq]; simp [P'List]
    refine splice_longer_subpath P hP a b (by omega) hb_le_len
      (liftList S IsChord chordO Q)
      (liftList_nodup G H S P.support IsChord chordO u_of hH_no_SS hIsChord_S hchordO_spec Q hQ_nd hQ_ch hQ_sub_P)
      (liftList_chain G H S P.support IsChord chordO u_of hchordO_spec hP'adj Q hQ_ch)
      ((liftList_head S IsChord chordO Q).trans hQ_head)
      ((liftList_last S IsChord chordO Q).trans hQ_last)
      (fun v hv => by
        rcases liftList_mem G H S P.support IsChord chordO u_of hH_no_SS hchordO_spec Q hQ_ch v hv with h | ⟨hnP, _⟩
        · exact Or.inl ((hmem_P'List v).mp (hQ_perm.mem_iff.mp h))
        · exact Or.inr hnP)
      (by omega)
  · exfalso
    have hlen_eq : (liftList S IsChord chordO Q).length = Q.length :=
      le_antisymm (by omega) (liftList_len S IsChord chordO Q)
    obtain ⟨hA, hB, hC⟩ := liftList_eq_props H S IsChord chordO hH_no_SS hIsChord_symm Q hQ_nd hQ_ch hlen_eq
    let S' : Finset V := S.filter (fun u => ∃ e, s(u, e) ∈ edgesOf Q ∧ IsChord u e)
    have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
    have hs'_notin : s' ∉ S' := by
      intro h
      obtain ⟨_, e, he, hce⟩ := Finset.mem_filter.mp h
      exact hA s' e hQ_head haS he hce
    have ht'_notin : t' ∉ S' := by
      intro h
      obtain ⟨_, e, he, hce⟩ := Finset.mem_filter.mp h
      exact hB e t' hQ_last hbS (by rwa [Sym2.eq_swap]) (hIsChord_symm _ _ hce)
    have hS'_card_lt : S'.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun h => hs'_notin (h ▸ haS)⟩)
    -- Helper: any internal vertex v = P.getVert j (a < j < b) adjacent on P' to u in S' must have a chord in Q to S'
    have hinner_has_chord : ∀ j, a < j → j < b →
        (P.getVert (j - 1) ∈ S' ∨ P.getVert (j + 1) ∈ S') →
        ∃ w ∈ S', s(P.getVert j, w) ∈ edgesOf Q ∧ IsChord (P.getVert j) w := by
      intro j hj1 hj2 hnbr
      have hv_mem : P.getVert j ∈ Q := hQ_perm.mem_iff.mpr ((hmem_P'List _).mpr ⟨j, by omega, by omega, rfl⟩)
      have hv_ne_s' : Q.head? ≠ some (P.getVert j) := by
        rw [hQ_head]; intro h; simp at h
        have := getVert_inj hP ha_le_len (by omega) h; omega
      have hv_ne_t' : Q.getLast? ≠ some (P.getVert j) := by
        rw [hQ_last]; intro h; simp at h
        have := getVert_inj hP hb_le_len (by omega) h; omega
      obtain ⟨x1, x2, hx12, he1, he2⟩ := exists_two_edges_of_mem_nodup hQ_nd hv_mem hv_ne_s' hv_ne_t'
      -- One of the two P'-neighbors of P.getVert j is in S', so that P'-edge is NOT in Q!
      have hv_nS : P.getVert j ∉ S := by
        rcases hnbr with h | h
        · exact hS_no_consec (j - 1) (by omega) (hS'_sub h) |> fun h2 => by
            have : j - 1 + 1 = j := (by omega); rwa [this] at h2
        · intro hjS
          exact hS_no_consec j (by omega) hjS (hS'_sub h)
      have hnot_both_P' : ¬ (s(P.getVert j, x1) ∈ edgesOf P'List ∧ s(P.getVert j, x2) ∈ edgesOf P'List) := by
        rintro ⟨hp1, hp2⟩
        have hP'_nbr : ∀ x, s(P.getVert j, x) ∈ edgesOf P'List →
            x = P.getVert (j - 1) ∨ x = P.getVert (j + 1) := by
          intro x hx
          obtain ⟨m, _, hmb, heq⟩ := (hP'List_edges _).mp hx
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm : m = j := getVert_inj hP (by omega) (by omega) h1.symm
            subst hm; right; exact h2
          · have hm : m + 1 = j := getVert_inj hP (by omega) (by omega) h1.symm
            have : m = j - 1 := by omega
            subst this; left; exact h2
        rcases hnbr with hu | hu
        · obtain ⟨huS, e, heC, hceC⟩ := Finset.mem_filter.mp hu
          have hne_prev : s(P.getVert j, P.getVert (j - 1)) ∉ edgesOf Q := by
            intro heQ
            have hc := hC _ huS ⟨e, heC, hceC⟩ (P.getVert j) (by rwa [Sym2.eq_swap])
            exact hc.2 ((hP'List_edges _).mpr ⟨j - 1, by omega, by omega, by
              have : j - 1 + 1 = j := (by omega); rw [this]⟩)
          rcases hP'_nbr x1 hp1 with rfl | rfl
          · exact hne_prev he1
          · rcases hP'_nbr x2 hp2 with rfl | rfl
            · exact hne_prev he2
            · exact hx12 rfl
        · obtain ⟨huS, e, heC, hceC⟩ := Finset.mem_filter.mp hu
          have hne_next : s(P.getVert j, P.getVert (j + 1)) ∉ edgesOf Q := by
            intro heQ
            have hc := hC _ huS ⟨e, heC, hceC⟩ (P.getVert j) (by rwa [Sym2.eq_swap])
            exact hc.2 ((hP'List_edges _).mpr ⟨j, by omega, hj2, by rw [Sym2.eq_swap]⟩)
          rcases hP'_nbr x1 hp1 with rfl | rfl
          · rcases hP'_nbr x2 hp2 with rfl | rfl
            · exact hx12 rfl
            · exact hne_next he2
          · exact hne_next he1
      -- So at least one of x1, x2 gives a chord in Q!
      have hhas_w : ∃ w, s(P.getVert j, w) ∈ edgesOf Q ∧ IsChord (P.getVert j) w := by
        by_cases hp1 : s(P.getVert j, x1) ∈ edgesOf P'List
        · have hp2 : s(P.getVert j, x2) ∉ edgesOf P'List := fun h => hnot_both_P' ⟨hp1, h⟩
          exact ⟨x2, he2, isChain_of_edgesOf (fun _ _ h => h.symm) hQ_ch _ _ he2, hp2⟩
        · exact ⟨x1, he1, isChain_of_edgesOf (fun _ _ h => h.symm) hQ_ch _ _ he1, hp1⟩
      obtain ⟨w, hew, hcw⟩ := hhas_w
      have hwS : w ∈ S := by
        rcases hIsChord_char _ _ hcw with ⟨hE, rfl⟩ | ⟨hwE, hEq⟩
        · exact hu_ch_mem_S _ hE
        · exact absurd (hEq ▸ hu_ch_mem_S w hwE) hv_nS
      have hwS' : w ∈ S' := Finset.mem_filter.mpr ⟨hwS, P.getVert j, by rwa [Sym2.eq_swap], hIsChord_symm _ _ hcw⟩
      exact ⟨w, hwS', hew, hcw⟩
    -- Prove S' is nonempty (otherwise Q has no chords, so Q = P'List)
    have hS'_ne : S'.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hQ_P' : Q.IsChain (fun x y => s(x, y) ∈ edgesOf P'List) := by
        refine chain_imp_mem Q (edgesOf_isChain (l := Q)) (fun x _ y _ hxy => ?_)
        by_contra hnot
        have hadj : H.Adj x y := isChain_of_edgesOf (fun _ _ h => h.symm) hQ_ch x y hxy
        have hc : IsChord x y := ⟨hadj, hnot⟩
        rcases hIsChord_char x y hc with ⟨hxE, rfl⟩ | ⟨hyE, rfl⟩
        · have : u_ch x ∈ S' := Finset.mem_filter.mpr
            ⟨hu_ch_mem_S x hxE, x, by rwa [Sym2.eq_swap], hIsChord_symm _ _ hc⟩
          simp [hne] at this
        · have : u_ch y ∈ S' := Finset.mem_filter.mpr
            ⟨hu_ch_mem_S y hyE, y, hxy, hc⟩
          simp [hne] at this
      have hP'head : P'List.head? = some s' := head?_range'_map (by omega)
      exact hQ_ne (list_path_unique P'List Q hP'List_nd hQ_nd hQ_P' (hQ_head.trans hP'head.symm) hQ_perm)
    -- Prove S' has at least 2 elements (hence an inner end!)
    obtain ⟨u0, hu0S'⟩ := hS'_ne
    obtain ⟨r0, har0, hr0b, hr0eq⟩ := hS_idx u0 (hS'_sub hu0S')
    have har0_lt : a < r0 := by
      by_contra h; have ha_eq : r0 = a := by omega
      apply hs'_notin; dsimp only [s']; rw [← ha_eq, hr0eq]; exact hu0S'
    have hr0_lt_b : r0 < b := by
      by_contra h; have hb_eq : r0 = b := by omega
      apply ht'_notin; dsimp only [t']; rw [← hb_eq, hr0eq]; exact hu0S'
    have har0_2 : a + 2 ≤ r0 := by
      by_contra h
      have hr0a1 : r0 = a + 1 := by omega
      exact hS_no_consec a (by omega) haS (hr0a1 ▸ hr0eq.symm ▸ hS'_sub hu0S')
    obtain ⟨w0, hw0S', _, hcw0⟩ := hinner_has_chord (r0 - 1) (by omega) (by omega)
      (Or.inr (by have : r0 - 1 + 1 = r0 := (by omega); rw [this, hr0eq]; exact hu0S'))
    have hw0_ne_u0 : w0 ≠ u0 := by
      intro h; subst h
      apply hcw0.2
      exact (hP'List_edges _).mpr ⟨r0 - 1, by omega, by omega, by
        have : r0 - 1 + 1 = r0 := (by omega); rw [this, hr0eq]⟩
    -- Prove IsClosed G P S'
    have hS'_closed : IsClosed G P S' := by
      refine ⟨fun u hu => hS_sub u (hS'_sub hu), fun u hu v hv hv' => hS_indep u (hS'_sub hu) v hv (hS'_sub hv'), ?_, ?_⟩
      · -- Existence of an inner end of S'
        obtain ⟨r1, har1, hr1b, hr1eq⟩ := hS_idx w0 (hS'_sub hw0S')
        have hr01_ne : r0 ≠ r1 := fun h => hw0_ne_u0 (hr1eq.symm.trans (h ▸ hr0eq))
        by_cases hlt : r0 < r1
        · refine ⟨r0, r0 + 1, r1, by omega, ?_, by omega, hr0eq ▸ hu0S', hr1eq ▸ hw0S', ?_, Or.inl (by simpa [hr0eq] using hu0S')⟩
          · by_contra h
            have : r1 = r0 + 1 := by omega
            exact hS_no_consec r0 (by omega) (hr0eq ▸ hS'_sub hu0S') (this ▸ hr1eq ▸ hS'_sub hw0S')
          · intro h
            exact hS_no_consec r0 (by omega) (hr0eq ▸ hS'_sub hu0S') (hS'_sub h)
        · refine ⟨r1, r1 + 1, r0, by omega, ?_, by omega, hr1eq ▸ hw0S', hr0eq ▸ hu0S', ?_, Or.inl (by simpa [hr1eq] using hw0S')⟩
          · by_contra h
            have : r0 = r1 + 1 := by omega
            exact hS_no_consec r1 (by omega) (hr1eq ▸ hS'_sub hw0S') (this ▸ hr0eq ▸ hS'_sub hu0S')
          · intro h
            exact hS_no_consec r1 (by omega) (hr1eq ▸ hS'_sub hw0S') (hS'_sub h)
      · -- Every inner end of S' has an outside neighbor adjacent to S'
        intro i j k hij hjk hk hiS' hkS' _ hjnbr
        have hai : a ≤ i := Finset.min'_le I_S i
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS'_sub hiS'⟩)
        have hkb : k ≤ b := Finset.le_max' I_S k
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS'_sub hkS'⟩)
        obtain ⟨w, hwS', _, hcw⟩ := hinner_has_chord j (by omega) (by omega) hjnbr
        have hs := hchordO_spec (P.getVert j) w hcw
        exact ⟨chordO (P.getVert j) w, hs.1, hs.2.1, w, hwS', hs.2.2.1⟩
    exact absurd (hmin S' hS'_closed) (by omega)

end MainProof

end OMA.P_mo_251558_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R1.H1 := by
  intro V _ _ G _ s t P _ _ hP _ hS_ex
  classical
  by_cases hconsec : ∃ o, o ∉ P.support ∧ ∃ i < P.length,
      G.Adj (P.getVert i) o ∧ G.Adj o (P.getVert (i + 1))
  · obtain ⟨o, ho, i, hi, h1, h2⟩ := hconsec
    exact OMA.P_mo_251558_R1_H2_R1_H1.case_consecutive P hP o ho i hi h1 h2
  · have hno_adj : ∀ o, o ∉ P.support → ∀ i < P.length,
        ¬ (G.Adj (P.getVert i) o ∧ G.Adj o (P.getVert (i + 1))) :=
      fun o ho i hi h => hconsec ⟨o, ho, i, hi, h⟩
    have hex_n : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ OMA.P_mo_251558_R1_H2_R1_H1.IsClosed G P S := by
      obtain ⟨S, hS⟩ := hS_ex
      exact ⟨S.card, S, rfl, hS⟩
    obtain ⟨S, hScard, hS⟩ := Nat.find_spec hex_n
    have hmin : ∀ S' : Finset V, OMA.P_mo_251558_R1_H2_R1_H1.IsClosed G P S' → S.card ≤ S'.card := by
      intro S' hS'
      rw [hScard]
      exact Nat.find_min' hex_n ⟨S', rfl, hS'⟩
    exact OMA.P_mo_251558_R1_H2_R1_H1.solve_of_minimal_closed P hP hno_adj S hS hmin
