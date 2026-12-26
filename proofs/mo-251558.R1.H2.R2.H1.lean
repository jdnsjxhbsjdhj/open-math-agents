import OMAReductions.R_mo_251558_R1_H2_R2
import Mathlib

-- Step mo-251558.R1.H2.R2.H1: subpath component parity
-- Credit: @bigdegenenergy
-- Reuses the Thomason lollipop and T-join parity engine of mo-251558.R1.H1 (@oceancheol).

namespace OMA.P_mo_251558_R1_H2_R2_H1

variable {V : Type} [DecidableEq V]

/-- Reverse the part of the list before the first occurrence of `x`. -/
def rotAux (x : V) : List V → List V → List V
  | acc, [] => acc
  | acc, y :: ys => if y = x then acc ++ y :: ys else rotAux x (y :: acc) ys

theorem rotAux_eq (x : V) (pre A : List V) (h : x ∉ pre) (acc : List V) :
    rotAux x acc (pre ++ x :: A) = pre.reverse ++ acc ++ x :: A := by
  induction pre generalizing acc with
  | nil => simp [rotAux]
  | cons y ys ih =>
    have hy : y ≠ x := fun e => h (by simp [e])
    have hx : x ∉ ys := fun e => h (by simp [e])
    simp [rotAux, hy, ih hx]

def rot (x : V) (l : List V) : List V := rotAux x [] l

theorem rot_eq (x : V) (pre A : List V) (h : x ∉ pre) :
    rot x (pre ++ x :: A) = pre.reverse ++ x :: A := by
  simp [rot, rotAux_eq x pre A h]

omit [DecidableEq V] in
theorem last_app (pre : List V) (x : V) (A : List V) :
    (pre ++ x :: A).getLast? = (x :: A).getLast? := by
  rw [List.getLast?_append]
  cases h : (x :: A).getLast? with
  | none => simp at h
  | some a => rfl

omit [DecidableEq V] in
theorem mem_of_head {l : List V} {a : V} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => simp at h
  | cons b r =>
    simp at h
    simp [h]

variable (H : SimpleGraph V) (s : V) (W : Finset V)

/-- A path from `s` (stored last) through all of `W`. -/
def IsP (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain H.Adj ∧ l.getLast? = some s ∧ ∀ w ∈ W, w ∈ l

/-- A move at the end `e` of the path: a neighbour `x` of `e`; if `x` is the vertex before `e`
(the move then deletes `e`), `e` must be optional. -/
def IsDart (l : List V) (x : V) : Prop :=
  ∃ e rest, l = e :: rest ∧ H.Adj e x ∧ (rest.head? = some x → e ∉ W)

/-- Perform the move. -/
def step (l : List V) (x : V) : List V × V :=
  match l with
  | [] => ([], x)
  | e :: rest =>
    if x ∈ rest then
      if rest.head? = some x then (rest, e) else (rot x (e :: rest), x)
    else (x :: e :: rest, e)

theorem step_del (e x : V) (r : List V) : step (e :: x :: r) x = (x :: r, e) := by
  simp [step]

theorem step_ext (e x : V) (rest : List V) (h : x ∉ rest) :
    step (e :: rest) x = (x :: e :: rest, e) := by
  simp [step, h]

theorem step_rot (e x : V) (rest : List V) (h : x ∈ rest) (h2 : rest.head? ≠ some x) :
    step (e :: rest) x = (rot x (e :: rest), x) := by
  simp [step, h, h2]

theorem step_spec {l : List V} {x : V} (hP : IsP H s W l) (hD : IsDart H W l x) :
    IsP H s W (step l x).1 ∧ IsDart H W (step l x).1 (step l x).2 ∧
      step (step l x).1 (step l x).2 = (l, x) ∧ (step l x).1 ≠ l := by
  obtain ⟨e, rest, rfl, hadj, hW⟩ := hD
  obtain ⟨hnd, hch, hlast, hWl⟩ := hP
  have hxe : x ≠ e := (H.ne_of_adj hadj).symm
  have herest : e ∉ rest := (List.nodup_cons.mp hnd).1
  by_cases hx : x ∈ rest
  · by_cases hh : rest.head? = some x
    · -- deletion of the end
      obtain ⟨r, rfl⟩ : ∃ r, rest = x :: r := by
        cases rest with
        | nil => simp at hh
        | cons y r =>
          simp at hh
          exact ⟨r, by rw [hh]⟩
      have heW : e ∉ W := hW rfl
      rw [step_del]
      refine ⟨⟨(List.nodup_cons.mp hnd).2, (List.isChain_cons_cons.mp hch).2, ?_, ?_⟩,
        ⟨x, r, rfl, hadj.symm, ?_⟩, ?_, ?_⟩
      · simpa using hlast
      · intro w hw
        rcases List.mem_cons.mp (hWl w hw) with h | h
        · exact absurd (h ▸ hw) heW
        · exact h
      · intro h
        exact absurd (List.mem_cons_of_mem x (mem_of_head h)) herest
      · show step (x :: r) e = (e :: x :: r, x)
        have : e ∉ r := fun h => herest (List.mem_cons_of_mem x h)
        rw [step_ext x e r this]
      · intro h
        have := congrArg List.length h
        simp at this
    · -- rotation
      obtain ⟨pre0, A, rfl⟩ := List.append_of_mem hx
      have hpre0 : pre0 ≠ [] := by
        rintro rfl
        simp at hh
      obtain ⟨y, B, rfl⟩ : ∃ (y : V) (B : List V), pre0 = B.reverse ++ [y] := by
        have h1 : pre0.reverse ≠ [] := by simpa using hpre0
        obtain ⟨y, B, h2⟩ := List.exists_cons_of_ne_nil h1
        exact ⟨y, B, by simpa using congrArg List.reverse h2⟩
      -- l = pre ++ x :: A with pre = e :: (B.reverse ++ [y])
      have hl : e :: (B.reverse ++ [y] ++ x :: A) = (e :: (B.reverse ++ [y])) ++ x :: A := by
        simp
      have hxpre : x ∉ e :: (B.reverse ++ [y]) := by
        rw [hl] at hnd
        have := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
        intro h
        exact this (List.mem_append_left _ h)
      have hrot : rot x (e :: (B.reverse ++ [y] ++ x :: A))
          = (e :: (B.reverse ++ [y])).reverse ++ x :: A := by
        rw [hl]
        exact rot_eq x _ A hxpre
      have hform : (e :: (B.reverse ++ [y])).reverse ++ x :: A = y :: (B ++ e :: x :: A) := by
        simp
      have hperm : ((e :: (B.reverse ++ [y])).reverse ++ x :: A).Perm
          ((e :: (B.reverse ++ [y])) ++ x :: A) :=
        (List.reverse_perm _).append_right _
      have hch2 := hch
      rw [hl, List.isChain_split] at hch2
      have hyx : H.Adj y x := by
        have h3 : (e :: (B.reverse ++ [y]) ++ [x]) = (e :: B.reverse) ++ y :: x :: [] := by simp
        have h4 := hch2.1
        rw [h3, List.isChain_append_cons_cons] at h4
        exact h4.2.1
      have hhead : (B ++ e :: x :: A).head? ≠ some x := by
        intro h
        cases B with
        | nil =>
          simp at h
          exact hxe h.symm
        | cons b B' =>
          simp at h
          exact hxpre (by simp [h])
      have hxtail : x ∈ B ++ e :: x :: A := by simp
      rw [step_rot e x _ hx hh, hrot]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hl] at hnd
        exact (hperm.nodup_iff).mpr hnd
      · rw [List.isChain_split]
        refine ⟨?_, hch2.2⟩
        have h5 : (e :: (B.reverse ++ [y])).reverse ++ [x] = (x :: e :: (B.reverse ++ [y])).reverse := by
          simp
        rw [h5, List.isChain_reverse, List.isChain_cons_cons]
        exact ⟨hadj, (hch2.1.left_of_append).imp (fun a b h => h.symm)⟩
      · rw [last_app]
        rw [hl, last_app] at hlast
        exact hlast
      · intro w hw
        have := hWl w hw
        rw [hl] at this
        exact (hperm.mem_iff).mpr this
      · rw [hform]
        exact ⟨y, B ++ e :: x :: A, rfl, hyx, fun h => absurd h hhead⟩
      · show step ((e :: (B.reverse ++ [y])).reverse ++ x :: A) x = _
        rw [hform, step_rot y x _ hxtail hhead, ← hform]
        have hx2 : x ∉ (e :: (B.reverse ++ [y])).reverse := by
          rw [List.mem_reverse]
          exact hxpre
        rw [rot_eq x _ A hx2, List.reverse_reverse, ← hl]
      · rw [hform]
        intro h
        have hye : y = e := (List.cons.inj h).1
        apply herest
        rw [← hye]
        simp
  · -- extension
    rw [step_ext e x rest hx]
    have hxl : x ∉ e :: rest := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hxe h
      · exact hx h
    refine ⟨⟨List.nodup_cons.mpr ⟨hxl, hnd⟩, List.isChain_cons_cons.mpr ⟨hadj.symm, hch⟩, ?_, ?_⟩,
      ⟨x, e :: rest, rfl, hadj.symm, ?_⟩, ?_, ?_⟩
    · simpa using hlast
    · intro w hw
      exact List.mem_cons_of_mem x (hWl w hw)
    · intro _ hxW
      exact hxl (hWl x hxW)
    · show step (x :: e :: rest) e = (e :: rest, x)
      rw [step_del]
    · intro h
      have := congrArg List.length h
      simp at this

section Count

variable [Fintype V] [DecidableRel H.Adj]

/-- All duplicate-free lists of vertices. -/
noncomputable def NL : Finset (List V) :=
  (Finset.univ : Finset {l : List V // l.Nodup}).map ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq V] in
theorem mem_NL (l : List V) : l ∈ (NL : Finset (List V)) ↔ l.Nodup := by
  simp [NL]

open Classical in
/-- The paths from `s` through all of `W`, as a finite set. -/
noncomputable def Pset : Finset (List V) := NL.filter (fun l => IsP H s W l)

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem mem_Pset (l : List V) : l ∈ Pset H s W ↔ IsP H s W l := by
  classical
  simp only [Pset, Finset.mem_filter, mem_NL]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

open Classical in
/-- The indicator of the moves, with values in the integers modulo two. -/
noncomputable def g (p : List V × V) : ZMod 2 := if IsDart H W p.1 p.2 then 1 else 0

open Classical in
/-- The involution on pairs (path, move). -/
noncomputable def iota (p : List V × V) : List V × V :=
  if IsDart H W p.1 p.2 then step p.1 p.2 else p

theorem two_zero (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

omit [DecidableRel H.Adj] in
/-- The total number of moves is even. -/
theorem sum_g : ∑ p ∈ Pset H s W ×ˢ (Finset.univ : Finset V), g H W p = 0 := by
  classical
  refine Finset.sum_involution (fun p _ => iota H W p) ?_ ?_ ?_ ?_
  · intro p hp
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [g, iota, if_pos hD, if_pos h.2.1]
      exact two_zero 1
    · simp [g, iota, hD]
  · intro p hp hne
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [iota, if_pos hD]
      intro heq
      exact h.2.2.2 (congrArg Prod.fst heq)
    · simp [g, hD] at hne
  · intro p hp
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [iota, if_pos hD]
      exact Finset.mem_product.mpr ⟨(mem_Pset H s W _).mpr h.1, Finset.mem_univ _⟩
    · simp only [iota, if_neg hD]
      exact hp
  · intro p hp
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [iota, if_pos hD, if_pos h.2.1]
      exact h.2.2.1
    · simp only [iota, if_neg hD]

/-- The number of moves at a path with end `e` and at least two vertices. -/
theorem sum_g_row (e p : V) (r : List V) (hP : IsP H s W (e :: p :: r)) :
    ∑ x : V, g H W (e :: p :: r, x) = (H.degree e : ZMod 2) + (if e ∈ W then 1 else 0) := by
  classical
  have hadj : H.Adj e p := (List.isChain_cons_cons.mp hP.2.1).1
  have hD : ∀ x, IsDart H W (e :: p :: r) x ↔ (H.Adj e x ∧ (p = x → e ∉ W)) := by
    intro x
    constructor
    · rintro ⟨e', rest', heq, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact ⟨h1, fun hpx => h2 (by simp [hpx])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨e, p :: r, rfl, h1, fun h => h2 (by simpa using h)⟩
  have hsum : ∑ x : V, g H W (e :: p :: r, x)
      = ((Finset.univ.filter (fun x => H.Adj e x ∧ (p = x → e ∉ W))).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [g]
    by_cases h : IsDart H W (e :: p :: r) x
    · rw [if_pos h, if_pos ((hD x).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hD x).mpr h'))]
  rw [hsum]
  by_cases heW : e ∈ W
  · have hf : Finset.univ.filter (fun x => H.Adj e x ∧ (p = x → e ∉ W))
        = (H.neighborFinset e).erase p := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun hxp => h2 hxp.symm heW, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun hpx => absurd hpx.symm h1⟩
    have hp : p ∈ H.neighborFinset e := by simpa using hadj
    have hc : ((H.neighborFinset e).erase p).card + 1 = H.degree e := by
      rw [Finset.card_erase_of_mem hp, SimpleGraph.card_neighborFinset_eq_degree]
      have : 0 < H.degree e := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p, hp⟩
      omega
    rw [hf, if_pos heW, ← hc]
    push_cast
    rw [add_assoc, two_zero, add_zero]
  · have hf : Finset.univ.filter (fun x => H.Adj e x ∧ (p = x → e ∉ W)) = H.neighborFinset e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ => heW⟩⟩
    rw [hf, if_neg heW, add_zero, SimpleGraph.card_neighborFinset_eq_degree]

open Classical in
/-- **Parity lemma.** Let `s ≠ t` be vertices of a finite graph `H` and let `W` be a set of
vertices that contains a vertex other than `s`. Suppose that a vertex `v ∉ {s, t}` lies in `W`
exactly when its degree is odd, and that `t` lies in `W` exactly when its degree is even.
Then the number of paths from `s` to `t` that pass through every vertex of `W` is even. -/
theorem even_card_paths (t : V)
    (h1 : ∀ v, v ≠ s → v ≠ t → (v ∈ W ↔ Odd (H.degree v)))
    (ht : t ∈ W ↔ Even (H.degree t)) (hne : ∃ w ∈ W, w ≠ s) :
    Even ((Pset H s W).filter (fun l => l.head? = some t)).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter]
  have key_row : ∀ l ∈ Pset H s W, (if l.head? = some t then (1 : ZMod 2) else 0)
      = ∑ x : V, g H W (l, x) := by
    intro l hl
    have hP : IsP H s W l := (mem_Pset H s W l).mp hl
    obtain ⟨hnd, hch, hlast, hWl⟩ := hP
    cases l with
    | nil => simp at hlast
    | cons e rest =>
      cases rest with
      | nil =>
        exfalso
        obtain ⟨w, hw, hws⟩ := hne
        have h2 := hWl w hw
        simp at hlast
        simp at h2
        exact hws (h2.trans hlast)
      | cons p r =>
        rw [sum_g_row H s W e p r ⟨hnd, hch, hlast, hWl⟩]
        have hes : e ≠ s := by
          intro hes
          have h3 : s ∈ p :: r := by
            have h4 : (p :: r).getLast? = some s := by simpa using hlast
            exact List.mem_of_getLast? h4
          exact (List.nodup_cons.mp hnd).1 (hes ▸ h3)
        by_cases het : e = t
        · subst het
          rw [if_pos (by simp)]
          by_cases heW : e ∈ W
          · rw [if_pos heW, ZMod.natCast_eq_zero_iff_even.mpr (ht.mp heW), zero_add]
          · have hodd : Odd (H.degree e) := by
              rw [← Nat.not_even_iff_odd]
              exact fun h => heW (ht.mpr h)
            rw [if_neg heW, ZMod.natCast_eq_one_iff_odd.mpr hodd, add_zero]
        · rw [if_neg (by simpa using het)]
          by_cases heW : e ∈ W
          · rw [if_pos heW, ZMod.natCast_eq_one_iff_odd.mpr ((h1 e hes het).mp heW)]
            exact (two_zero 1).symm
          · have hev : Even (H.degree e) := by
              rw [← Nat.not_odd_iff_even]
              exact fun h => heW ((h1 e hes het).mpr h)
            rw [if_neg heW, ZMod.natCast_eq_zero_iff_even.mpr hev, add_zero]
  push_cast
  have key : ∑ l ∈ Pset H s W, (if l.head? = some t then (1 : ZMod 2) else 0)
      = ∑ l ∈ Pset H s W, ∑ x : V, g H W (l, x) := by
    refine Finset.sum_congr rfl (fun l hl => ?_)
    exact key_row l hl
  rw [key, ← Finset.sum_product, sum_g]

end Count

section Bridge

variable {V : Type} [DecidableEq V]

/-- A chain from `a` to `b` is the support of a walk. -/
theorem exists_walk (G : SimpleGraph V) : ∀ (l : List V) (a b : V), l.IsChain G.Adj →
    l.head? = some a → l.getLast? = some b → ∃ q : G.Walk a b, q.support = l
  | [], a, b, _, h, _ => by simp at h
  | [x], a, b, _, h1, h2 => by
    simp at h1 h2
    subst h1
    subst h2
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: r, a, b, hc, h1, h2 => by
    simp at h1
    subst h1
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨q, hq⟩ := exists_walk G (y :: r) y b hc' rfl (by simpa using h2)
    exact ⟨SimpleGraph.Walk.cons hxy q, by simp [hq]⟩

omit [DecidableEq V] in
theorem chain_imp_mem {R S : V → V → Prop} : ∀ (l : List V), l.IsChain R →
    (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.IsChain S
  | [], _, _ => List.IsChain.nil
  | [x], _, _ => List.IsChain.singleton x
  | x :: y :: r, hc, h => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    refine List.isChain_cons_cons.mpr ⟨h x (by simp) y (by simp) hxy, ?_⟩
    exact chain_imp_mem (y :: r) hc'
      (fun a ha b hb => h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

/-- In the graph formed by the edges of a path `P`, the only duplicate-free chain that starts at
the first vertex of `P` and visits exactly the vertices of `P` is `P` itself. -/
theorem path_unique {G : SimpleGraph V} : ∀ {s t : V} (P : G.Walk s t), P.IsPath →
    ∀ m : List V, m.Nodup → m.IsChain (fun a b => s(a, b) ∈ P.edges) → m.head? = some s →
      m.Perm P.support → m = P.support := by
  intro s t P
  induction P with
  | nil =>
    intro _ m _ _ _ hperm
    simpa using hperm
  | @cons s u t h p ih =>
    intro hP m hnd hch hhead hperm
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    obtain ⟨hp, hsp⟩ := hP
    rw [SimpleGraph.Walk.support_cons] at hperm
    cases m with
    | nil => simp at hhead
    | cons x m' =>
      simp at hhead
      subst hhead
      have hperm' : m'.Perm p.support := List.Perm.cons_inv hperm
      have hsm' : x ∉ m' := (List.nodup_cons.mp hnd).1
      have hnd' : m'.Nodup := (List.nodup_cons.mp hnd).2
      cases m' with
      | nil =>
        exfalso
        have := hperm'.length_eq
        simp [SimpleGraph.Walk.length_support] at this
      | cons w m'' =>
        obtain ⟨hxw, hch'⟩ := List.isChain_cons_cons.mp hch
        rw [SimpleGraph.Walk.edges_cons] at hxw
        have hwu : w = u := by
          rcases List.mem_cons.mp hxw with h1 | h1
          · rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact h2
            · exact absurd h2 (SimpleGraph.ne_of_adj _ h)
          · exact absurd (p.fst_mem_support_of_mem_edges h1) hsp
        subst hwu
        have hch'' : (w :: m'').IsChain (fun a b => s(a, b) ∈ p.edges) := by
          refine chain_imp_mem (w :: m'') hch' (fun a ha b hb hab => ?_)
          rw [SimpleGraph.Walk.edges_cons] at hab
          rcases List.mem_cons.mp hab with h1 | h1
          · exfalso
            rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h2⟩
            · exact hsm' (h2 ▸ ha)
            · exact hsm' (h2 ▸ hb)
          · exact h1
        have := ih hp (w :: m'') hnd' hch'' rfl hperm'
        rw [this, SimpleGraph.Walk.support_cons]

variable [Fintype V]

/-- **General certificate for mo-251558.** Let `P` be an `s`-`t` path of `G` such that every edge
of `G` off `P` joins a vertex of `P` to a vertex outside `P`. Let `H` be a subgraph of `G`
containing the edges of `P`, and let `W` be a set of vertices of `P` that satisfies the degree
conditions of the parity lemma. If every `s`-`t` path of `H` through `W` passes through all the
vertices of `P` (no vertex of `P` can be skipped), then `G` has a longer `s`-`t` path. -/
theorem longer_path_of_certificate (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hPH : ∀ e ∈ P.edges, e ∈ H.edgeSet)
    (W : Finset V) (hWP : ∀ w ∈ W, w ∈ P.support)
    (h1 : ∀ v, v ≠ s → v ≠ t → (v ∈ W ↔ Odd (H.degree v)))
    (ht : t ∈ W ↔ Even (H.degree t)) (hne : ∃ w ∈ W, w ≠ s)
    (hkey : ∀ l : List V, IsP H s W l → l.head? = some t → ∀ v ∈ P.support, v ∈ l) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  have hE := even_card_paths H s W t h1 ht hne
  -- the path `P` itself, stored from `t` to `s`
  have hsymm : ∀ a b, H.Adj b a → H.Adj a b := fun a b h => h.symm
  have hPchain : P.support.IsChain H.Adj := by
    have := (P.transfer H hPH).isChain_adj_support
    rwa [SimpleGraph.Walk.support_transfer] at this
  have hlP : P.support.reverse ∈ (Pset H s W).filter (fun l => l.head? = some t) := by
    rw [Finset.mem_filter, mem_Pset]
    refine ⟨⟨List.nodup_reverse.mpr hP.support_nodup, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact hPchain.imp (fun a b h => h.symm)
    · rw [List.getLast?_reverse, SimpleGraph.Walk.support_eq_cons]
      rfl
    · intro w hw
      exact List.mem_reverse.mpr (hWP w hw)
    · rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp), P.getLast_support]
  have hcard : 1 < ((Pset H s W).filter (fun l => l.head? = some t)).card := by
    have hpos := Finset.card_pos.mpr ⟨_, hlP⟩
    rcases hE with ⟨c, hc⟩
    omega
  obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne hcard P.support.reverse
  rw [Finset.mem_filter, mem_Pset] at hl
  obtain ⟨⟨hnd, hch, hlast, hWl⟩, hhead⟩ := hl
  have hmchainH : l.reverse.IsChain H.Adj := by
    rw [List.isChain_reverse]
    exact hch.imp (fun a b h => h.symm)
  have hmchain : l.reverse.IsChain G.Adj := hmchainH.imp (fun a b h => hHG h)
  obtain ⟨Q, hQ⟩ := exists_walk G l.reverse s t hmchain
    (by rw [List.head?_reverse]; exact hlast) (by rw [List.getLast?_reverse]; exact hhead)
  have hQpath : Q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hQ]
    exact List.nodup_reverse.mpr hnd
  refine ⟨Q, hQpath, ?_⟩
  have hsub : P.support ⊆ l.reverse := fun w hw =>
    List.mem_reverse.mpr (hkey l ⟨hnd, hch, hlast, hWl⟩ hhead w hw)
  have hsp : List.Subperm P.support l.reverse := List.subperm_of_subset hP.support_nodup hsub
  have hlen := hsp.length_le
  have hQlen : l.reverse.length = Q.length + 1 := by rw [← hQ, SimpleGraph.Walk.length_support]
  have hPlen := P.length_support
  by_contra hnot
  have hle : l.reverse.length ≤ P.support.length := by omega
  have hperm : P.support.Perm l.reverse := hsp.perm_of_length_le hle
  have hmem : ∀ a ∈ l.reverse, a ∈ P.support := fun a ha => hperm.mem_iff.mpr ha
  have hchP : l.reverse.IsChain (fun a b => s(a, b) ∈ P.edges) := by
    refine chain_imp_mem l.reverse hmchainH (fun a ha b hb hab => ?_)
    by_contra hnotin
    have h1 := hbip a b (hHG hab) hnotin
    exact (h1.mp (hmem a ha)) (hmem b hb)
  have huniq := path_unique P hP l.reverse (List.nodup_reverse.mpr hnd) hchP
    (by rw [List.head?_reverse]; exact hlast) hperm.symm
  apply hne
  rw [← huniq, List.reverse_reverse]

/-- **Partial result for mo-251558.** Let `P` be an `s`-`t` path of `G` (`s ≠ t`) such that every
edge of `G` off `P` joins a vertex of `P` to a vertex outside `P`. If `G` has a subgraph `H`
containing the edges of `P` in which every vertex outside `P` has even degree, every interior
vertex of `P` has odd degree and `t` has even degree, then `G` has a longer `s`-`t` path. -/
theorem longer_path_of_parity (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hst : s ≠ t)
    (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hPH : ∀ e ∈ P.edges, e ∈ H.edgeSet)
    (hodd : ∀ v ∈ P.support, v ≠ s → v ≠ t → Odd (H.degree v))
    (ht : Even (H.degree t))
    (hev : ∀ v, v ∉ P.support → Even (H.degree v)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  have hE := even_card_paths H s P.support.toFinset t
    (fun v hvs hvt => by
      rw [List.mem_toFinset]
      constructor
      · exact fun hv => hodd v hv hvs hvt
      · intro ho
        by_contra hv
        exact (Nat.not_odd_iff_even.mpr (hev v hv)) ho)
    (iff_of_true (List.mem_toFinset.mpr P.end_mem_support) ht)
    ⟨t, List.mem_toFinset.mpr P.end_mem_support, hst.symm⟩
  -- the path `P` itself, stored from `t` to `s`
  have hsymm : ∀ a b, H.Adj b a → H.Adj a b := fun a b h => h.symm
  have hPchain : P.support.IsChain H.Adj := by
    have := (P.transfer H hPH).isChain_adj_support
    rwa [SimpleGraph.Walk.support_transfer] at this
  have hlP : P.support.reverse ∈ (Pset H s P.support.toFinset).filter (fun l => l.head? = some t) := by
    rw [Finset.mem_filter, mem_Pset]
    refine ⟨⟨List.nodup_reverse.mpr hP.support_nodup, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact hPchain.imp (fun a b h => h.symm)
    · rw [List.getLast?_reverse, SimpleGraph.Walk.support_eq_cons]
      rfl
    · intro w hw
      exact List.mem_reverse.mpr (List.mem_toFinset.mp hw)
    · rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp), P.getLast_support]
  have hcard : 1 < ((Pset H s P.support.toFinset).filter (fun l => l.head? = some t)).card := by
    have hpos := Finset.card_pos.mpr ⟨_, hlP⟩
    rcases hE with ⟨c, hc⟩
    omega
  obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne hcard P.support.reverse
  rw [Finset.mem_filter, mem_Pset] at hl
  obtain ⟨⟨hnd, hch, hlast, hWl⟩, hhead⟩ := hl
  have hmchainH : l.reverse.IsChain H.Adj := by
    rw [List.isChain_reverse]
    exact hch.imp (fun a b h => h.symm)
  have hmchain : l.reverse.IsChain G.Adj := hmchainH.imp (fun a b h => hHG h)
  obtain ⟨Q, hQ⟩ := exists_walk G l.reverse s t hmchain
    (by rw [List.head?_reverse]; exact hlast) (by rw [List.getLast?_reverse]; exact hhead)
  have hQpath : Q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hQ]
    exact List.nodup_reverse.mpr hnd
  refine ⟨Q, hQpath, ?_⟩
  have hsub : P.support ⊆ l.reverse := fun w hw =>
    List.mem_reverse.mpr (hWl w (List.mem_toFinset.mpr hw))
  have hsp : List.Subperm P.support l.reverse := List.subperm_of_subset hP.support_nodup hsub
  have hlen := hsp.length_le
  have hQlen : l.reverse.length = Q.length + 1 := by rw [← hQ, SimpleGraph.Walk.length_support]
  have hPlen := P.length_support
  by_contra hnot
  have hle : l.reverse.length ≤ P.support.length := by omega
  have hperm : P.support.Perm l.reverse := hsp.perm_of_length_le hle
  have hmem : ∀ a ∈ l.reverse, a ∈ P.support := fun a ha => hperm.mem_iff.mpr ha
  have hchP : l.reverse.IsChain (fun a b => s(a, b) ∈ P.edges) := by
    refine chain_imp_mem l.reverse hmchainH (fun a ha b hb hab => ?_)
    by_contra hnotin
    have h1 := hbip a b (hHG hab) hnotin
    exact (h1.mp (hmem a ha)) (hmem b hb)
  have huniq := path_unique P hP l.reverse (List.nodup_reverse.mpr hnd) hchP
    (by rw [List.head?_reverse]; exact hlast) hperm.symm
  apply hne
  rw [← huniq, List.reverse_reverse]

end Bridge

section TJoin

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Toggle the edge `ab` in `H`. -/
def toggle (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := (H.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨ (¬ H.Adj x y ∧ s(x, y) = s(a, b) ∧ a ≠ b)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨fun h => h1 h.symm, by rwa [Sym2.eq_swap], h3⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · exact H.irrefl h1
    · rcases Sym2.eq_iff.mp h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact h3 (h4.symm.trans h5)
      · exact h3 (h5.symm.trans h4)⟩

omit [Fintype V] [DecidableEq V] in
theorem toggle_comm (H : SimpleGraph V) (a b : V) : toggle H a b = toggle H b a := by
  ext x y
  simp only [toggle]
  rw [Sym2.eq_swap (a := a) (b := b)]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3.symm⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3.symm⟩

theorem z2_a (x : ZMod 2) : x + 1 + 1 = x := by
  revert x
  decide

theorem z2_b (x y z w : ZMod 2) : x + y + z + z + w = x + y + w := by
  revert x y z w
  decide

open Classical in
/-- Toggling the edge `ab` changes the parity of the degree exactly at `a`. -/
theorem toggle_degree_left (H : SimpleGraph V) (a b : V) (hab : a ≠ b) :
    ((toggle H a b).degree a : ZMod 2) = (H.degree a : ZMod 2) + 1 := by
  have hmem : ∀ y, (toggle H a b).Adj a y ↔ (H.Adj a y ∧ y ≠ b) ∨ (¬ H.Adj a y ∧ y = b) := by
    intro y
    change ((H.Adj a y ∧ s(a, y) ≠ s(a, b)) ∨ (¬ H.Adj a y ∧ s(a, y) = s(a, b) ∧ a ≠ b)) ↔ _
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl ⟨h1, fun e => h2 (by rw [e])⟩
      · exact Or.inr ⟨h1, Sym2.congr_right.mp h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, fun e => h2 (Sym2.congr_right.mp e)⟩
      · exact Or.inr ⟨h1, by rw [h2], hab⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h : H.Adj a b
  · have hset : (toggle H a b).neighborFinset a = (H.neighborFinset a).erase b := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, hmem, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h2, h1⟩
        · exact absurd (h2 ▸ h) h1
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h2, h1⟩
    have hb : b ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    have hc : ((H.neighborFinset a).erase b).card + 1 = (H.neighborFinset a).card := by
      rw [Finset.card_erase_of_mem hb]
      have : 0 < (H.neighborFinset a).card := Finset.card_pos.mpr ⟨b, hb⟩
      omega
    rw [hset, ← hc]
    push_cast
    rw [z2_a]
  · have hset : (toggle H a b).neighborFinset a = insert b (H.neighborFinset a) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, hmem, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro (h1 | h1)
        · exact Or.inr ⟨fun h2 => h (h1 ▸ h2), h1⟩
        · exact Or.inl ⟨h1, fun h2 => h (h2 ▸ h1)⟩
    have hb : b ∉ H.neighborFinset a := fun hb => h ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
    rw [hset, Finset.card_insert_of_notMem hb]
    push_cast
    rfl

open Classical in
/-- Toggling the edge `ab` changes the parity of the degree exactly at `a` and at `b`. -/
theorem toggle_degree (H : SimpleGraph V) (a b : V) (hab : a ≠ b) (v : V) :
    ((toggle H a b).degree v : ZMod 2)
      = (H.degree v : ZMod 2) + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    rw [if_pos rfl, if_neg hab, add_zero]
    exact toggle_degree_left H v b hab
  · by_cases hvb : v = b
    · subst hvb
      rw [if_neg hva, if_pos rfl, add_zero, toggle_comm]
      exact toggle_degree_left H v a (Ne.symm hab)
    · rw [if_neg hva, if_neg hvb, add_zero, add_zero]
      have hset : (toggle H a b).neighborFinset v = H.neighborFinset v := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        simp only [toggle]
        have hne : s(v, y) ≠ s(a, b) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hva h1
          · exact hvb h1
        constructor
        · rintro (h | ⟨_, h2, _⟩)
          · exact h.1
          · exact absurd h2 hne
        · intro h
          exact Or.inl ⟨h, hne⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hset]

omit [Fintype V] [DecidableEq V] in
theorem toggle_le (G H : SimpleGraph V) (a b : V) (hH : H ≤ G) (hab : G.Adj a b) :
    toggle H a b ≤ G := by
  intro x y h
  rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩
  · exact hH h1
  · rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]
      exact hab
    · rw [h3, h4]
      exact hab.symm

open Classical in
/-- Along a walk of `B` the parities can be flipped at its two ends, keeping a set `E` of edges
that are not edges of `B`. -/
theorem flip_walk (G B : SimpleGraph V) (hBG : B ≤ G) (E : Set (Sym2 V))
    (hBE : ∀ x y, B.Adj x y → s(x, y) ∉ E) :
    ∀ {a b : V} (_ : B.Walk a b) (H : SimpleGraph V), H ≤ G → (∀ e ∈ E, e ∈ H.edgeSet) →
      ∃ H' : SimpleGraph V, H' ≤ G ∧ (∀ e ∈ E, e ∈ H'.edgeSet) ∧
        ∀ v, (H'.degree v : ZMod 2)
          = (H.degree v : ZMod 2) + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  intro a b w
  induction w with
  | @nil a =>
    intro H hH hE
    refine ⟨H, hH, hE, fun v => ?_⟩
    by_cases h : v = a
    · rw [if_pos h, z2_a]
    · rw [if_neg h, add_zero, add_zero]
  | @cons a u b h w ih =>
    intro H hH hE
    have hau : a ≠ u := B.ne_of_adj h
    obtain ⟨H', h1, h2, h3⟩ := ih (toggle H a u) (toggle_le G H a u hH (hBG h)) (by
      intro e he
      have hne : e ≠ s(a, u) := fun h' => hBE a u h (h' ▸ he)
      have hin := hE e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hin ⊢
        exact Or.inl ⟨hin, hne⟩)
    refine ⟨H', h1, h2, fun v => ?_⟩
    rw [h3 v, toggle_degree H a u hau v]
    exact z2_b _ _ _ _

open Classical in
/-- In a connected `B` the parities of any list of vertices can be flipped (the parity of `s`
is not controlled). -/
theorem flip_list (G B : SimpleGraph V) (hBG : B ≤ G) (E : Set (Sym2 V))
    (hBE : ∀ x y, B.Adj x y → s(x, y) ∉ E) (hconn : B.Connected) (s : V) :
    ∀ (L : List V) (H : SimpleGraph V), H ≤ G → (∀ e ∈ E, e ∈ H.edgeSet) →
      ∃ H' : SimpleGraph V, H' ≤ G ∧ (∀ e ∈ E, e ∈ H'.edgeSet) ∧
        ∀ v, v ≠ s → (H'.degree v : ZMod 2) = (H.degree v : ZMod 2) + (L.count v : ZMod 2) := by
  intro L
  induction L with
  | nil =>
    intro H hH hE
    exact ⟨H, hH, hE, fun v _ => by simp⟩
  | cons x L ih =>
    intro H hH hE
    obtain ⟨w⟩ := hconn.preconnected x s
    obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
    obtain ⟨H2, h4, h5, h6⟩ := ih H1 h1 h2
    refine ⟨H2, h4, h5, fun v hv => ?_⟩
    rw [h6 v hv, h3 v, if_neg hv, add_zero, List.count_cons]
    by_cases hvx : v = x
    · subst hvx
      simp only [if_true, beq_self_eq_true]
      push_cast
      ring
    · have : (x == v) = false := by simpa using fun h => hvx h.symm
      simp only [if_neg hvx, this, add_zero]
      push_cast
      simp

open Classical in
/-- The graph formed by the edges of a trail has odd degree exactly at its two ends. -/
theorem trail_graph (G : SimpleGraph V) : ∀ {a b : V} (w : G.Walk a b), w.IsTrail →
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ e, e ∈ H.edgeSet ↔ e ∈ w.edges) ∧
      ∀ v, (H.degree v : ZMod 2) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  intro a b w
  induction w with
  | @nil a =>
    intro _
    refine ⟨⊥, bot_le, fun e => by simp, fun v => ?_⟩
    by_cases h : v = a
    · rw [if_pos h]
      simp [two_zero]
    · rw [if_neg h]
      simp
  | @cons a u b h w ih =>
    intro hw
    rw [SimpleGraph.Walk.isTrail_cons] at hw
    obtain ⟨H, h1, h2, h3⟩ := ih hw.1
    have hau : a ≠ u := G.ne_of_adj h
    have hnot : ¬ H.Adj a u := fun h' => hw.2 ((h2 s(a, u)).mp h')
    refine ⟨toggle H a u, toggle_le G H a u h1 h, fun e => ?_, fun v => ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet]
        constructor
        · rintro (⟨h4, _⟩ | ⟨_, h5, _⟩)
          · exact Or.inr ((h2 s(x, y)).mp h4)
          · exact Or.inl h5
        · rintro (h4 | h4)
          · refine Or.inr ⟨fun h5 => ?_, h4, hau⟩
            exact hw.2 (h4 ▸ (h2 s(x, y)).mp h5)
          · exact Or.inl ⟨(h2 s(x, y)).mpr h4, fun h5 => hw.2 (h5 ▸ h4)⟩
    · rw [toggle_degree H a u hau v, h3 v]
      have : ∀ x y z : ZMod 2, y + z + x + y = x + z := by decide
      exact this _ _ _

/-- **mo-251558 when the graph of the edges off the path is connected.** Let `P` be an `s`-`t`
path of `G` with `s ≠ t` such that every edge of `G` off `P` joins a vertex of `P` to a vertex
outside `P`. If the graph `G` minus the edges of `P` is connected, then `G` has a longer `s`-`t`
path. (No assumption on degrees is needed in this case.) -/
theorem longer_path_of_connected (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hst : s ≠ t)
    (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hconn : (G.deleteEdges {e | e ∈ P.edges}).Connected) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  obtain ⟨H0, h1, h2, h3⟩ := trail_graph G P hP.isTrail
  obtain ⟨H, h4, h5, h6⟩ := flip_list G (G.deleteEdges {e | e ∈ P.edges})
    (SimpleGraph.deleteEdges_le _) {e | e ∈ P.edges}
    (fun x y hxy => ((SimpleGraph.deleteEdges_adj).mp hxy).2) hconn s P.support H0 h1
    (fun e he => (h2 e).mpr he)
  refine longer_path_of_parity G s t P hst hP hbip H h4 (fun e he => h5 e he) ?_ ?_ ?_
  · intro v hv hvs hvt
    have := h6 v hvs
    rw [h3 v, if_neg hvs, if_neg hvt, List.count_eq_one_of_mem hP.support_nodup hv] at this
    rw [← ZMod.natCast_eq_one_iff_odd, this]
    simp
  · have := h6 t hst.symm
    rw [h3 t, if_neg hst.symm, if_pos rfl,
      List.count_eq_one_of_mem hP.support_nodup P.end_mem_support] at this
    rw [← ZMod.natCast_eq_zero_iff_even, this]
    simp [two_zero]
  · intro v hv
    have hvs : v ≠ s := fun h => hv (h ▸ P.start_mem_support)
    have hvt : v ≠ t := fun h => hv (h ▸ P.end_mem_support)
    have := h6 v hvs
    rw [h3 v, if_neg hvs, if_neg hvt, List.count_eq_zero_of_not_mem hv] at this
    rw [← ZMod.natCast_eq_zero_iff_even, this]
    simp

open Classical in
/-- Parities can be flipped on a set `T` (not containing `s`) as soon as every component of `B`
that does not contain `s` meets `T` in an even number of vertices. -/
theorem flip_set (G B : SimpleGraph V) (hBG : B ≤ G) (E : Set (Sym2 V))
    (hBE : ∀ x y, B.Adj x y → s(x, y) ∉ E) (s : V) :
    ∀ (k : ℕ) (T : Finset V), T.card = k → s ∉ T →
      (∀ x, ¬ B.Reachable x s → Even (T.filter (fun y => B.Reachable x y)).card) →
      ∀ H : SimpleGraph V, H ≤ G → (∀ e ∈ E, e ∈ H.edgeSet) →
        ∃ H' : SimpleGraph V, H' ≤ G ∧ (∀ e ∈ E, e ∈ H'.edgeSet) ∧
          ∀ v, v ≠ s →
            (H'.degree v : ZMod 2) = (H.degree v : ZMod 2) + (if v ∈ T then 1 else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hsT hpar H hH hE
    by_cases hTe : T = ∅
    · subst hTe
      exact ⟨H, hH, hE, fun v _ => by simp⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
      by_cases hxs : B.Reachable x s
      · obtain ⟨w⟩ := hxs
        obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
        have hcard : (T.erase x).card < k := by
          rw [Finset.card_erase_of_mem hx, hT]
          omega
        obtain ⟨H2, h4, h5, h6⟩ := ih (T.erase x).card hcard (T.erase x) rfl
          (fun h => hsT (Finset.mem_of_mem_erase h))
          (fun z hz => by
            have hfe : (T.erase x).filter (fun y => B.Reachable z y)
                = T.filter (fun y => B.Reachable z y) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, h⟩, h'⟩
                exact ⟨h, h'⟩
              · rintro ⟨h, h'⟩
                refine ⟨⟨?_, h⟩, h'⟩
                intro hyx
                exact hz ((hyx ▸ h').trans ⟨w⟩)
            rw [hfe]
            exact hpar z hz)
          H1 h1 h2
        refine ⟨H2, h4, h5, fun v hv => ?_⟩
        rw [h6 v hv, h3 v, if_neg hv, add_zero]
        by_cases hvx : v = x
        · subst hvx
          simp [hx]
        · simp [hvx, Finset.mem_erase]
      · have hev := hpar x hxs
        have hxF : x ∈ T.filter (fun y => B.Reachable x y) :=
          Finset.mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩
        have h2le : 1 < (T.filter (fun y => B.Reachable x y)).card := by
          have := Finset.card_pos.mpr ⟨x, hxF⟩
          rcases hev with ⟨c, hc⟩
          omega
        obtain ⟨y, hyF, hyx⟩ := Finset.exists_mem_ne h2le x
        obtain ⟨hyT, hxy⟩ := Finset.mem_filter.mp hyF
        obtain ⟨w⟩ := hxy
        obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
        have hyT' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hyx, hyT⟩
        have hcard : ((T.erase x).erase y).card < k := by
          rw [Finset.card_erase_of_mem hyT', Finset.card_erase_of_mem hx, hT]
          omega
        obtain ⟨H2, h4, h5, h6⟩ := ih _ hcard ((T.erase x).erase y) rfl
          (fun h => hsT (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
          (fun z hz => by
            by_cases hzx : B.Reachable z x
            · have hzy : B.Reachable z y := hzx.trans ⟨w⟩
              have hfe : ((T.erase x).erase y).filter (fun u => B.Reachable z u)
                  = ((T.filter (fun u => B.Reachable z u)).erase x).erase y := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase]
                tauto
              have hxm : x ∈ T.filter (fun u => B.Reachable z u) :=
                Finset.mem_filter.mpr ⟨hx, hzx⟩
              have hym : y ∈ (T.filter (fun u => B.Reachable z u)).erase x :=
                Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyT, hzy⟩⟩
              have hpos := Finset.card_pos.mpr ⟨y, hym⟩
              rw [Finset.card_erase_of_mem hxm] at hpos
              rw [hfe, Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hxm]
              rcases hpar z hz with ⟨c, hc⟩
              exact ⟨c - 1, by omega⟩
            · have hzy : ¬ B.Reachable z y := fun h => hzx (h.trans ⟨w.reverse⟩)
              have hfe : ((T.erase x).erase y).filter (fun u => B.Reachable z u)
                  = T.filter (fun u => B.Reachable z u) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, _, h⟩, h'⟩
                  exact ⟨h, h'⟩
                · rintro ⟨h, h'⟩
                  exact ⟨⟨fun e => hzy (e ▸ h'), fun e => hzx (e ▸ h'), h⟩, h'⟩
              rw [hfe]
              exact hpar z hz)
          H1 h1 h2
        refine ⟨H2, h4, h5, fun v hv => ?_⟩
        rw [h6 v hv, h3 v]
        by_cases hvx : v = x
        · subst hvx
          have hvy : v ≠ y := fun e => hyx e.symm
          simp [hx, hvy]
        · by_cases hvy : v = y
          · subst hvy
            simp [hyT, hvx]
          · simp [hvx, hvy, Finset.mem_erase]

open Classical in
/-- **mo-251558 under a parity condition on the components.** Let `P` be an `s`-`t` path of `G`
with `s ≠ t` such that every edge of `G` off `P` joins a vertex of `P` to a vertex outside `P`,
and let `B` be `G` minus the edges of `P`. If every connected component of `B` that does not
contain `s` contains an even number of vertices of `P`, then `G` has a longer `s`-`t` path. -/
theorem longer_path_of_component_parity (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hst : s ≠ t) (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hpar : ∀ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s →
      Even ((P.support.toFinset.erase s).filter
        (fun y => (G.deleteEdges {e | e ∈ P.edges}).Reachable x y)).card) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨H0, h1, h2, h3⟩ := trail_graph G P hP.isTrail
  have key := flip_set G (G.deleteEdges {e | e ∈ P.edges})
    (SimpleGraph.deleteEdges_le _) {e | e ∈ P.edges}
    (fun x y hxy => ((SimpleGraph.deleteEdges_adj).mp hxy).2) s
    (P.support.toFinset.erase s).card (P.support.toFinset.erase s) rfl
    (Finset.notMem_erase s _)
  obtain ⟨H, h4, h5, h6⟩ := key (by
    intro x hx
    convert hpar x hx) H0 h1 (fun e he => (h2 e).mpr he)
  refine longer_path_of_parity G s t P hst hP hbip H h4 (fun e he => h5 e he) ?_ ?_ ?_
  · intro v hv hvs hvt
    have := h6 v hvs
    rw [h3 v, if_neg hvs, if_neg hvt,
      if_pos (Finset.mem_erase.mpr ⟨hvs, List.mem_toFinset.mpr hv⟩)] at this
    rw [← ZMod.natCast_eq_one_iff_odd, this]
    simp
  · have := h6 t hst.symm
    rw [h3 t, if_neg hst.symm, if_pos rfl,
      if_pos (Finset.mem_erase.mpr ⟨hst.symm, List.mem_toFinset.mpr P.end_mem_support⟩)] at this
    rw [← ZMod.natCast_eq_zero_iff_even, this]
    simp [two_zero]
  · intro v hv
    have hvs : v ≠ s := fun h => hv (h ▸ P.start_mem_support)
    have hvt : v ≠ t := fun h => hv (h ▸ P.end_mem_support)
    have := h6 v hvs
    rw [h3 v, if_neg hvs, if_neg hvt,
      if_neg (fun h => hv (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)))] at this
    rw [← ZMod.natCast_eq_zero_iff_even, this]
    simp

open Classical in
/-- Two free vertices: parities can be flipped on a set `T` as soon as every component of `B`
that contains neither `s` nor `t` meets `T` in an even number of vertices (the parities of `s`
and `t` are not controlled). -/
theorem flip_set2 (G B : SimpleGraph V) (hBG : B ≤ G) (E : Set (Sym2 V))
    (hBE : ∀ x y, B.Adj x y → s(x, y) ∉ E) (s t : V) :
    ∀ (k : ℕ) (T : Finset V), T.card = k →
      (∀ x, ¬ B.Reachable x s → ¬ B.Reachable x t →
        Even (T.filter (fun y => B.Reachable x y)).card) →
      ∀ H : SimpleGraph V, H ≤ G → (∀ e ∈ E, e ∈ H.edgeSet) →
        ∃ H' : SimpleGraph V, H' ≤ G ∧ (∀ e ∈ E, e ∈ H'.edgeSet) ∧
          ∀ v, v ≠ s → v ≠ t →
            (H'.degree v : ZMod 2) = (H.degree v : ZMod 2) + (if v ∈ T then 1 else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hpar H hH hE
    by_cases hTe : T = ∅
    · subst hTe
      exact ⟨H, hH, hE, fun v _ _ => by simp⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
      by_cases hxb : ∃ c, (c = s ∨ c = t) ∧ B.Reachable x c
      · obtain ⟨c, hc, ⟨w⟩⟩ := hxb
        obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
        have hcard : (T.erase x).card < k := by
          rw [Finset.card_erase_of_mem hx, hT]
          omega
        obtain ⟨H2, h4, h5, h6⟩ := ih (T.erase x).card hcard (T.erase x) rfl
          (fun z hz hz' => by
            have hfe : (T.erase x).filter (fun y => B.Reachable z y)
                = T.filter (fun y => B.Reachable z y) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, h⟩, h'⟩
                exact ⟨h, h'⟩
              · rintro ⟨h, h'⟩
                refine ⟨⟨?_, h⟩, h'⟩
                intro hyx
                rcases hc with hc | hc
                · exact hz (hc ▸ (hyx ▸ h').trans ⟨w⟩)
                · exact hz' (hc ▸ (hyx ▸ h').trans ⟨w⟩)
            rw [hfe]
            exact hpar z hz hz')
          H1 h1 h2
        refine ⟨H2, h4, h5, fun v hv hv' => ?_⟩
        have hvc : v ≠ c := by
          rcases hc with hc | hc
          · exact hc ▸ hv
          · exact hc ▸ hv'
        rw [h6 v hv hv', h3 v, if_neg hvc, add_zero]
        by_cases hvx : v = x
        · subst hvx
          simp [hx]
        · simp [hvx, Finset.mem_erase]
      · have hxs : ¬ B.Reachable x s := fun h => hxb ⟨s, Or.inl rfl, h⟩
        have hxt : ¬ B.Reachable x t := fun h => hxb ⟨t, Or.inr rfl, h⟩
        have hev := hpar x hxs hxt
        have hxF : x ∈ T.filter (fun y => B.Reachable x y) :=
          Finset.mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩
        have h2le : 1 < (T.filter (fun y => B.Reachable x y)).card := by
          have := Finset.card_pos.mpr ⟨x, hxF⟩
          rcases hev with ⟨c, hc⟩
          omega
        obtain ⟨y, hyF, hyx⟩ := Finset.exists_mem_ne h2le x
        obtain ⟨hyT, hxy⟩ := Finset.mem_filter.mp hyF
        obtain ⟨w⟩ := hxy
        obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
        have hyT' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hyx, hyT⟩
        have hcard : ((T.erase x).erase y).card < k := by
          rw [Finset.card_erase_of_mem hyT', Finset.card_erase_of_mem hx, hT]
          omega
        obtain ⟨H2, h4, h5, h6⟩ := ih _ hcard ((T.erase x).erase y) rfl
          (fun z hz hz' => by
            by_cases hzx : B.Reachable z x
            · have hzy : B.Reachable z y := hzx.trans ⟨w⟩
              have hfe : ((T.erase x).erase y).filter (fun u => B.Reachable z u)
                  = ((T.filter (fun u => B.Reachable z u)).erase x).erase y := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase]
                tauto
              have hxm : x ∈ T.filter (fun u => B.Reachable z u) :=
                Finset.mem_filter.mpr ⟨hx, hzx⟩
              have hym : y ∈ (T.filter (fun u => B.Reachable z u)).erase x :=
                Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyT, hzy⟩⟩
              have hpos := Finset.card_pos.mpr ⟨y, hym⟩
              rw [Finset.card_erase_of_mem hxm] at hpos
              rw [hfe, Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hxm]
              rcases hpar z hz hz' with ⟨c, hc⟩
              exact ⟨c - 1, by omega⟩
            · have hzy : ¬ B.Reachable z y := fun h => hzx (h.trans ⟨w.reverse⟩)
              have hfe : ((T.erase x).erase y).filter (fun u => B.Reachable z u)
                  = T.filter (fun u => B.Reachable z u) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, _, h⟩, h'⟩
                  exact ⟨h, h'⟩
                · rintro ⟨h, h'⟩
                  exact ⟨⟨fun e => hzy (e ▸ h'), fun e => hzx (e ▸ h'), h⟩, h'⟩
              rw [hfe]
              exact hpar z hz hz')
          H1 h1 h2
        refine ⟨H2, h4, h5, fun v hv hv' => ?_⟩
        rw [h6 v hv hv', h3 v]
        by_cases hvx : v = x
        · subst hvx
          have hvy : v ≠ y := fun e => hyx e.symm
          simp [hx, hvy]
        · by_cases hvy : v = y
          · subst hvy
            simp [hyT, hvx]
          · simp [hvx, hvy, Finset.mem_erase]

open Classical in
/-- **mo-251558 under the sharp parity condition.** Let `P` be an `s`-`t` path of `G` with an
interior vertex, such that every edge of `G` off `P` joins a vertex of `P` to a vertex outside
`P`, and let `B` be `G` minus the edges of `P`. If every connected component of `B` that contains
neither `s` nor `t` contains an even number of vertices of `P`, then `G` has a longer `s`-`t`
path. -/
theorem longer_path_of_component_parity2 (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hP : P.IsPath) (hint : ∃ v ∈ P.support, v ≠ s ∧ v ≠ t)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hpar : ∀ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s →
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t →
      Even (((P.support.toFinset.erase s).erase t).filter
        (fun y => (G.deleteEdges {e | e ∈ P.edges}).Reachable x y)).card) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨H0, h1, h2, h3⟩ := trail_graph G P hP.isTrail
  have key := flip_set2 G (G.deleteEdges {e | e ∈ P.edges})
    (SimpleGraph.deleteEdges_le _) {e | e ∈ P.edges}
    (fun x y hxy => ((SimpleGraph.deleteEdges_adj).mp hxy).2) s t
    ((P.support.toFinset.erase s).erase t).card ((P.support.toFinset.erase s).erase t) rfl
  obtain ⟨H, h4, h5, h6⟩ := key (by
    intro x hx hx'
    convert hpar x hx hx') H0 h1 (fun e he => (h2 e).mpr he)
  have hdeg : ∀ v, v ≠ s → v ≠ t → (v ∈ P.support ↔ Odd (H.degree v)) := by
    intro v hvs hvt
    have := h6 v hvs hvt
    rw [h3 v, if_neg hvs, if_neg hvt] at this
    by_cases hv : v ∈ P.support
    · rw [if_pos (Finset.mem_erase.mpr ⟨hvt, Finset.mem_erase.mpr ⟨hvs, List.mem_toFinset.mpr hv⟩⟩)]
        at this
      refine iff_of_true hv ?_
      rw [← ZMod.natCast_eq_one_iff_odd, this]
      simp
    · rw [if_neg (fun h => hv (List.mem_toFinset.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))] at this
      refine iff_of_false hv ?_
      rw [Nat.not_odd_iff_even, ← ZMod.natCast_eq_zero_iff_even, this]
      simp
  obtain ⟨v0, hv0, hv0s, hv0t⟩ := hint
  by_cases htev : Even (H.degree t)
  · refine longer_path_of_certificate G s t P hP hbip H h4 (fun e he => h5 e he)
      P.support.toFinset (fun w hw => List.mem_toFinset.mp hw) ?_ ?_ ?_ ?_
    · intro v hvs hvt
      rw [List.mem_toFinset]
      exact hdeg v hvs hvt
    · exact iff_of_true (List.mem_toFinset.mpr P.end_mem_support) htev
    · exact ⟨v0, List.mem_toFinset.mpr hv0, hv0s⟩
    · intro l hl _ v hv
      exact hl.2.2.2 v (List.mem_toFinset.mpr hv)
  · refine longer_path_of_certificate G s t P hP hbip H h4 (fun e he => h5 e he)
      (P.support.toFinset.erase t) (fun w hw => List.mem_toFinset.mp (Finset.mem_of_mem_erase hw))
      ?_ ?_ ?_ ?_
    · intro v hvs hvt
      rw [Finset.mem_erase, List.mem_toFinset]
      constructor
      · exact fun h => (hdeg v hvs hvt).mp h.2
      · exact fun h => ⟨hvt, (hdeg v hvs hvt).mpr h⟩
    · exact iff_of_false (Finset.notMem_erase t _) htev
    · exact ⟨v0, Finset.mem_erase.mpr ⟨hv0t, List.mem_toFinset.mpr hv0⟩, hv0s⟩
    · intro l hl hhead v hv
      by_cases hvt : v = t
      · rw [hvt]
        exact mem_of_head hhead
      · exact hl.2.2.2 v (Finset.mem_erase.mpr ⟨hvt, List.mem_toFinset.mpr hv⟩)


end TJoin

section SubpathSplice

variable {V : Type} {G : SimpleGraph V}

def walkTake {u v : V} : ∀ (p : G.Walk u v) (k : ℕ), G.Walk u (p.getVert k)
  | .nil, _ => .nil
  | .cons _ _, 0 => .nil
  | .cons h q, k + 1 => .cons h (walkTake q k)

def walkDrop {u v : V} : ∀ (p : G.Walk u v) (k : ℕ), G.Walk (p.getVert k) v
  | .nil, _ => .nil
  | .cons h q, 0 => .cons h q
  | .cons _ q, k + 1 => walkDrop q k

theorem walkTake_append_walkDrop {u v : V} (p : G.Walk u v) (k : ℕ) :
    (walkTake p k).append (walkDrop p k) = p := by
  induction p generalizing k with
  | nil => simp [walkTake, walkDrop]
  | cons h q ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (SimpleGraph.Walk.cons h) (ih k)

theorem walkTake_length {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length) :
    (walkTake p k).length = k := by
  induction p generalizing k with
  | nil =>
    simp at hk
    subst hk
    rfl
  | cons h q ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (SimpleGraph.Walk.cons h (walkTake q k)).length = k + 1
      rw [SimpleGraph.Walk.length_cons, ih k (by simpa using hk)]

theorem walkDrop_length {u v : V} (p : G.Walk u v) (k : ℕ) :
    (walkDrop p k).length = p.length - k := by
  induction p generalizing k with
  | nil => simp [walkDrop]
  | cons h q ih =>
    cases k with
    | zero =>
      change (SimpleGraph.Walk.cons h q).length = (SimpleGraph.Walk.cons h q).length - 0
      omega
    | succ k =>
      change (walkDrop q k).length = (q.length + 1) - (k + 1)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih k

theorem walkDrop_getVert {u v : V} (p : G.Walk u v) (k r : ℕ) :
    (walkDrop p k).getVert r = p.getVert (k + r) := by
  induction p generalizing k with
  | nil => simp [walkDrop]
  | cons h q ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add]
      rfl
    | succ k =>
      rw [Nat.succ_add]
      exact ih k

theorem walkTake_getVert {u v : V} (p : G.Walk u v) (k r : ℕ) (hr : r ≤ k) :
    (walkTake p k).getVert r = p.getVert r := by
  induction p generalizing k r with
  | nil => rfl
  | cons h q ih =>
    cases k with
    | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      rfl
    | succ k =>
      cases r with
      | zero => rfl
      | succ r =>
        change (SimpleGraph.Walk.cons h (walkTake q k)).getVert (r + 1) = q.getVert r
        rw [SimpleGraph.Walk.getVert_cons_succ]
        exact ih k r (by omega)

theorem mem_support_walkTake {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length)
    {x : V} (hx : x ∈ (walkTake p k).support) :
    ∃ i, i ≤ k ∧ x = p.getVert i := by
  induction p generalizing k with
  | nil =>
    change x ∈ (SimpleGraph.Walk.nil : G.Walk _ _).support at hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, Nat.zero_le _, hx⟩
  | cons h q ih =>
    cases k with
    | zero =>
      change x ∈ (SimpleGraph.Walk.nil : G.Walk _ _).support at hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact ⟨0, le_rfl, hx⟩
    | succ k =>
      change x ∈ (SimpleGraph.Walk.cons h (walkTake q k)).support at hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih k (by simpa using hk) hx
        exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

theorem mem_support_walkDrop {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length)
    {x : V} (hx : x ∈ (walkDrop p k).support) :
    ∃ i, k ≤ i ∧ i ≤ p.length ∧ x = p.getVert i := by
  induction p generalizing k with
  | nil =>
    change x ∈ (SimpleGraph.Walk.nil : G.Walk _ _).support at hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    simp at hk
    subst hk
    exact ⟨0, le_rfl, le_rfl, hx⟩
  | cons h q ih =>
    cases k with
    | zero =>
      change x ∈ (SimpleGraph.Walk.cons h q).support at hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, le_rfl, Nat.zero_le _, rfl⟩
      · have hq0 : (walkDrop q 0).support = q.support := by cases q <;> rfl
        obtain ⟨i, _, hi, rfl⟩ := ih 0 (Nat.zero_le _) (hq0.symm ▸ hx)
        exact ⟨i + 1, Nat.zero_le _, Nat.succ_le_succ hi, rfl⟩
    | succ k =>
      change x ∈ (walkDrop q k).support at hx
      obtain ⟨i, hki, hi, rfl⟩ := ih k (by simpa using hk) hx
      exact ⟨i + 1, Nat.succ_le_succ hki, Nat.succ_le_succ hi, rfl⟩

theorem edges_walkTake_subset {u v : V} (p : G.Walk u v) (k : ℕ)
    {e : Sym2 V} (he : e ∈ (walkTake p k).edges) : e ∈ p.edges := by
  induction p generalizing k with
  | nil =>
    change e ∈ (SimpleGraph.Walk.nil : G.Walk _ _).edges at he
    simp at he
  | cons h q ih =>
    cases k with
    | zero =>
      change e ∈ (SimpleGraph.Walk.nil : G.Walk _ _).edges at he
      simp at he
    | succ k =>
      change e ∈ (SimpleGraph.Walk.cons h (walkTake q k)).edges at he
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (ih k he)

theorem edges_walkDrop_subset {u v : V} (p : G.Walk u v) (k : ℕ)
    {e : Sym2 V} (he : e ∈ (walkDrop p k).edges) : e ∈ p.edges := by
  induction p generalizing k with
  | nil =>
    change e ∈ (SimpleGraph.Walk.nil : G.Walk _ _).edges at he
    simp at he
  | cons h q ih =>
    cases k with
    | zero => exact he
    | succ k =>
      change e ∈ (walkDrop q k).edges at he
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih k he)

theorem isPath_walkTake {u v : V} {p : G.Walk u v} (hp : p.IsPath) (k : ℕ) :
    (walkTake p k).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have hnd : p.support.Nodup := hp.support_nodup
  rw [← walkTake_append_walkDrop p k, SimpleGraph.Walk.support_append] at hnd
  exact (List.nodup_append.mp hnd).1

theorem isPath_walkDrop {u v : V} {p : G.Walk u v} (hp : p.IsPath) (k : ℕ) :
    (walkDrop p k).IsPath := by
  induction p generalizing k with
  | nil => exact hp
  | cons h q ih =>
    cases k with
    | zero => exact hp
    | succ k => exact ih (SimpleGraph.Walk.cons_isPath_iff h q |>.mp hp).1 k

def walkSeg {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  (walkTake (walkDrop p i) (j - i)).copy rfl
    (by rw [walkDrop_getVert, Nat.add_sub_of_le hij])

theorem walkSeg_length {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSeg p i j hij).length = j - i := by
  simp only [walkSeg, SimpleGraph.Walk.length_copy]
  exact walkTake_length (walkDrop p i) (j - i) (by rw [walkDrop_length]; omega)

theorem isPath_walkSeg {u v : V} {p : G.Walk u v} (hp : p.IsPath) (i j : ℕ) (hij : i ≤ j) :
    (walkSeg p i j hij).IsPath := by
  simpa [walkSeg] using isPath_walkTake (isPath_walkDrop hp i) (j - i)

theorem edges_walkSeg_subset {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j)
    {e : Sym2 V} (he : e ∈ (walkSeg p i j hij).edges) : e ∈ p.edges := by
  simp only [walkSeg, SimpleGraph.Walk.edges_copy] at he
  exact edges_walkDrop_subset p i (edges_walkTake_subset (walkDrop p i) (j - i) he)

theorem mem_support_walkSeg_iff {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ p.length) {x : V} :
    x ∈ (walkSeg p i j hij).support ↔ ∃ r, i ≤ r ∧ r ≤ j ∧ x = p.getVert r := by
  constructor
  · intro hx
    simp only [walkSeg, SimpleGraph.Walk.support_copy] at hx
    obtain ⟨d, hd, rfl⟩ := mem_support_walkTake (walkDrop p i) (j - i)
      (by rw [walkDrop_length]; omega) hx
    rw [walkDrop_getVert]
    exact ⟨i + d, Nat.le_add_right i d, by omega, rfl⟩
  · rintro ⟨r, hir, hrj, rfl⟩
    simp only [walkSeg, SimpleGraph.Walk.support_copy]
    have hget : (walkTake (walkDrop p i) (j - i)).getVert (r - i) = p.getVert r := by
      rw [walkTake_getVert (walkDrop p i) (j - i) (r - i) (by omega),
          walkDrop_getVert, Nat.add_sub_of_le hir]
    rw [← hget]
    exact SimpleGraph.Walk.getVert_mem_support _ _

theorem getVert_inj {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hget : p.support[i]'hi' = p.support[j]'hj' := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi,
        SimpleGraph.Walk.getVert_eq_support_getElem p hj] at heq
    exact heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp hget

theorem isPath_append_of_disjoint {u w v : V} {q1 : G.Walk u w} {q2 : G.Walk w v}
    (h1 : q1.IsPath) (h2 : q2.IsPath)
    (hdisj : ∀ x ∈ q1.support, x ∈ q2.support → x = w) :
    (q1.append q2).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨h1.support_nodup, h2.support_nodup.tail, ?_⟩
  intro x hx1 y hy2 hxy
  subst hxy
  have hcons := q2.cons_tail_support
  have hx2 : x ∈ q2.support := by
    rw [← hcons]
    exact List.mem_cons_of_mem w hy2
  have hxw : x = w := hdisj x hx1 hx2
  subst hxw
  have hnd2 := h2.support_nodup
  rw [← hcons, List.nodup_cons] at hnd2
  exact hnd2.1 hy2

theorem exists_adj_of_mem_support_of_length_pos {H : SimpleGraph V} {u v : V}
    (q : H.Walk u v) (hlen : 0 < q.length) {x : V} (hx : x ∈ q.support) :
    ∃ y, H.Adj x y := by
  induction q with
  | nil => simp at hlen
  | cons h q' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, h⟩
    · cases q' with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact ⟨_, h.symm⟩
      | cons h' q'' =>
        exact ih (by simp) hx

open Classical in
theorem subpath_parity_solves [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t) (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    {a b : ℕ} (hab : a + 2 ≤ b) (hbL : b ≤ P.length)
    (hpar : ∀ x,
      ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
          {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
          x (P.getVert a) →
      ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
          {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
          x (P.getVert b) →
      Even {y | (∃ i, a < i ∧ i < b ∧ y = P.getVert i) ∧
        (G.deleteEdges ({e | e ∈ P.edges} ∪
          {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
          x y}.ncard) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have hab_le : a ≤ b := by omega
  have haL : a ≤ P.length := by omega
  let P_pre := walkTake P a
  let P_mid := walkSeg P a b hab_le
  let P_suf := walkDrop P b
  let B_ab : SimpleGraph V := G.deleteEdges ({e | e ∈ P.edges} ∪
    {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})
  let G_ab : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ (s(u, v) ∈ P_mid.edges ∨ B_ab.Adj u v)
      symm := ⟨fun u v h => ⟨h.1.symm, by
        rcases h.2 with he | hB
        · exact Or.inl (by rwa [Sym2.eq_swap])
        · exact Or.inr hB.symm⟩⟩
      loopless := ⟨fun u h => G.ne_of_adj h.1 rfl⟩ }
  have hG_ab_le : G_ab ≤ G := fun _ _ h => h.1
  have hB_ab_mem_mid : ∀ u v, B_ab.Adj u v → u ∈ P.support → u ∈ P_mid.support := by
    intro u v hB huP
    rw [SimpleGraph.deleteEdges_adj] at hB
    by_contra huM
    apply hB.2
    refine Or.inr ⟨u, huP, ?_, by simp⟩
    intro i hi1 hi2 heq
    exact huM ((mem_support_walkSeg_iff P a b hab_le hbL).mpr ⟨i, hi1, hi2, heq⟩)
  have hP_mid_sub_P : ∀ u ∈ P_mid.support, u ∈ P.support := by
    intro u hu
    obtain ⟨i, _, _, rfl⟩ := (mem_support_walkSeg_iff P a b hab_le hbL).mp hu
    exact P.getVert_mem_support i
  let P_mid' : G_ab.Walk (P.getVert a) (P.getVert b) :=
    P_mid.transfer G_ab (fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨P_mid.edges_subset_edgeSet he, Or.inl he⟩)
  have hP_mid'_supp : P_mid'.support = P_mid.support := SimpleGraph.Walk.support_transfer _ _
  have hP_mid'_edges : P_mid'.edges = P_mid.edges := SimpleGraph.Walk.edges_transfer _ _
  have hP_mid'_len : P_mid'.length = P_mid.length := SimpleGraph.Walk.length_transfer _ _
  have hP_mid'_path : P_mid'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hP_mid'_supp]
    exact (isPath_walkSeg hP a b hab_le).support_nodup
  have hdel_eq : G_ab.deleteEdges {e | e ∈ P_mid'.edges} = B_ab := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq, hP_mid'_edges, G_ab]
    constructor
    · rintro ⟨⟨_, h | h⟩, hnot⟩
      · exact False.elim (hnot h)
      · exact h
    · intro hB
      have hB' := (SimpleGraph.deleteEdges_adj).mp hB
      refine ⟨⟨hB'.1, Or.inr hB⟩, ?_⟩
      intro he
      exact hB'.2 (Or.inl (edges_walkSeg_subset P a b hab_le he))
  have hbip_ab : ∀ u v, G_ab.Adj u v → s(u, v) ∉ P_mid'.edges →
      (u ∈ P_mid'.support ↔ v ∉ P_mid'.support) := by
    intro u v hadj hnot
    have hB : B_ab.Adj u v := by
      rw [← hdel_eq, SimpleGraph.deleteEdges_adj]
      exact ⟨hadj, hnot⟩
    have hB' := (SimpleGraph.deleteEdges_adj).mp hB
    have hnotP : s(u, v) ∉ P.edges := fun h => hB'.2 (Or.inl h)
    rw [hP_mid'_supp]
    have hu_iff : u ∈ P_mid.support ↔ u ∈ P.support :=
      ⟨hP_mid_sub_P u, hB_ab_mem_mid u v hB⟩
    have hv_iff : v ∈ P_mid.support ↔ v ∈ P.support :=
      ⟨hP_mid_sub_P v, hB_ab_mem_mid v u hB.symm⟩
    rw [hu_iff, hv_iff]
    exact hbip u v hB'.1 hnotP
  have hint_ab : ∃ v ∈ P_mid'.support, v ≠ P.getVert a ∧ v ≠ P.getVert b := by
    refine ⟨P.getVert (a + 1), ?_, ?_, ?_⟩
    · rw [hP_mid'_supp]
      exact (mem_support_walkSeg_iff P a b hab_le hbL).mpr ⟨a + 1, by omega, by omega, rfl⟩
    · intro heq
      have := getVert_inj hP (by omega) haL heq
      omega
    · intro heq
      have := getVert_inj hP (by omega) hbL heq
      omega
  have hpar_ab : ∀ x,
      ¬ (G_ab.deleteEdges {e | e ∈ P_mid'.edges}).Reachable x (P.getVert a) →
      ¬ (G_ab.deleteEdges {e | e ∈ P_mid'.edges}).Reachable x (P.getVert b) →
      Even (((P_mid'.support.toFinset.erase (P.getVert a)).erase (P.getVert b)).filter
        (fun y => (G_ab.deleteEdges {e | e ∈ P_mid'.edges}).Reachable x y)).card := by
    intro x hxa hxb
    rw [hdel_eq] at hxa hxb ⊢
    have h := hpar x hxa hxb
    have hset : {y | (∃ i, a < i ∧ i < b ∧ y = P.getVert i) ∧ B_ab.Reachable x y} =
        ((((P_mid'.support.toFinset.erase (P.getVert a)).erase (P.getVert b)).filter
          (fun y => B_ab.Reachable x y) : Finset V) : Set V) := by
      ext y
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_erase, List.mem_toFinset,
        hP_mid'_supp]
      constructor
      · rintro ⟨⟨i, hi1, hi2, rfl⟩, hr⟩
        refine ⟨⟨?_, ?_, (mem_support_walkSeg_iff P a b hab_le hbL).mpr
          ⟨i, by omega, by omega, rfl⟩⟩, hr⟩
        · intro heq; have := getVert_inj hP (by omega) hbL heq; omega
        · intro heq; have := getVert_inj hP (by omega) haL heq; omega
      · rintro ⟨⟨hyb, hya, hyM⟩, hr⟩
        obtain ⟨i, hi1, hi2, rfl⟩ := (mem_support_walkSeg_iff P a b hab_le hbL).mp hyM
        refine ⟨⟨i, ?_, ?_, rfl⟩, hr⟩
        · by_contra hle
          have : i = a := by omega
          exact hya (congrArg P.getVert this)
        · by_contra hle
          have : i = b := by omega
          exact hyb (congrArg P.getVert this)
    rw [hset, Set.ncard_coe_finset] at h
    convert h
  obtain ⟨Q_mid', hQ_mid'_path, hQ_mid'_len⟩ :=
    longer_path_of_component_parity2 G_ab (P.getVert a) (P.getVert b) P_mid'
      hP_mid'_path hint_ab hbip_ab (fun x hx hx' => by convert hpar_ab x hx hx')
  let Q_mid : G.Walk (P.getVert a) (P.getVert b) := Q_mid'.mapLe hG_ab_le
  have hQ_mid_supp : Q_mid.support = Q_mid'.support := by
    simp [Q_mid, SimpleGraph.Walk.mapLe]
  have hQ_mid_len : Q_mid.length = Q_mid'.length := by
    simp [Q_mid, SimpleGraph.Walk.mapLe]
  have hQ_mid_path : Q_mid.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hQ_mid_supp]
    exact hQ_mid'_path.support_nodup
  have hQ_mid_pos : 0 < Q_mid'.length := by
    rw [hP_mid'_len, walkSeg_length P a b hab_le hbL] at hQ_mid'_len
    omega
  have hQ_mid_mem_P : ∀ v ∈ Q_mid.support, v ∈ P.support →
      ∃ i, a ≤ i ∧ i ≤ b ∧ v = P.getVert i := by
    intro v hv hvP
    rw [hQ_mid_supp] at hv
    obtain ⟨w, hadj⟩ := exists_adj_of_mem_support_of_length_pos Q_mid' hQ_mid_pos hv
    rcases hadj.2 with he | hB
    · have hvM : v ∈ P_mid.support := P_mid.fst_mem_support_of_mem_edges he
      exact (mem_support_walkSeg_iff P a b hab_le hbL).mp hvM
    · have hvM : v ∈ P_mid.support := hB_ab_mem_mid v w hB hvP
      exact (mem_support_walkSeg_iff P a b hab_le hbL).mp hvM
  have h_mid_suf : (Q_mid.append P_suf).IsPath := by
    apply isPath_append_of_disjoint hQ_mid_path (isPath_walkDrop hP b)
    intro v hv1 hv2
    obtain ⟨j, hj1, hj2, rfl⟩ := mem_support_walkDrop P b hbL hv2
    obtain ⟨i, hi1, hi2, heq⟩ := hQ_mid_mem_P _ hv1 (P.getVert_mem_support j)
    have hij := getVert_inj hP hj2 (by omega) heq
    have hjb : j = b := by omega
    rw [hjb]
  have hQ_path : (P_pre.append (Q_mid.append P_suf)).IsPath := by
    apply isPath_append_of_disjoint (isPath_walkTake hP a) h_mid_suf
    intro v hv1 hv2
    obtain ⟨i, hi1, rfl⟩ := mem_support_walkTake P a haL hv1
    rw [SimpleGraph.Walk.mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2
    · obtain ⟨j, hj1, hj2, heq⟩ := hQ_mid_mem_P _ hv2 (P.getVert_mem_support i)
      have hij := getVert_inj hP (by omega) (by omega) heq
      have hia : i = a := by omega
      rw [hia]
    · obtain ⟨j, hj1, hj2, heq⟩ := mem_support_walkDrop P b hbL hv2
      have hij := getVert_inj hP (by omega) hj2 heq
      omega
  refine ⟨P_pre.append (Q_mid.append P_suf), hQ_path, ?_⟩
  simp only [SimpleGraph.Walk.length_append, P_pre, P_suf, hQ_mid_len]
  rw [walkTake_length P a haL, walkDrop_length P b]
  rw [hP_mid'_len, walkSeg_length P a b hab_le hbL] at hQ_mid'_len
  omega

end SubpathSplice

end OMA.P_mo_251558_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2.H1 := by
  intro V _ _ G _ s t P _ _ hP hbip ⟨a, b, hab, hbL, hpar⟩
  exact OMA.P_mo_251558_R1_H2_R2_H1.subpath_parity_solves G s t P hP hbip hab hbL hpar
