import OMAReductions.R_mo_251558_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-251558.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-251558.R1.H2.R1.H2.R1.H2.R1
-- Credit: @oceancheol

/-!
# Tight second paths on subpaths (step `mo-251558.R1.H2.R1.H2.R1.H2.R1.H1`)

This proves only the hypothesis `H1` of the reduction. It is a partial result: mo-251558 stays open
in the case `H2`.

`OMA.R17I.tight_or_longer` is the theorem. `P` is an `s`-`t` path of `G` such that every edge off
`P` joins `P` to a vertex outside `P`; `M` is a subpath of `P` from `a` to `b`; `B` is a subgraph
that contains `M` and has no edge at the other vertices of `P`; `X` is a parity set. Then `G` has a
longer `s`-`t` path, or `B` has a second `a`-`b` path as long as `M` that contains all vertices of
`M` outside `X` and a vertex outside `M` all of whose neighbours in `B` it contains. Connectedness
and the degree condition are not used.

Outline.
* `OMA.Lollipop`: a parity lemma in the style of Thomason (1978) for paths through a prescribed set
  of vertices, by the rotation argument. With the parities of the degrees corrected along walks it
  gives a second path `Q` in `B` through all vertices of `M` outside `X` (`exists_other`).
* `OMA.R17W.len_le`: `Q` is at least as long as `M`, by counting edges at the vertices of `M`.
* `OMA.T2`: closed sets, the path form of Thomassen's theorem on independent dominating sets and
  second Hamiltonian cycles. If every vertex of `Q` outside `M` has a neighbour in `B` that `Q`
  misses, then the vertices of `M` missed by `Q` give a closed set or a detour, and `B` has an
  `a`-`b` path longer than `M` (`dichotomy`). This follows Lemma 4.3 of Wu and Zhang
  (arXiv:2502.10657), which goes back to Thomassen.
* `OMA.R17I`: a longer path between the ends of `M` in `B` is spliced into `P`.
-/

namespace OMA.Lollipop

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

end TJoin

section Defect

variable {V : Type} [DecidableEq V]

/-- The first vertex of a path has only one neighbour on the path. -/
theorem path_start_nbr {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (y1 y2 : V) (h1 : s(s, y1) ∈ P.edges) (h2 : s(s, y2) ∈ P.edges) : y1 = y2 := by
  cases P with
  | nil => simp at h1
  | @cons _ w _ h p =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    have key : ∀ y, s(s, y) ∈ (SimpleGraph.Walk.cons h p).edges → y = w := by
      intro y hy
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
      rcases hy with hy | hy
      · rcases Sym2.eq_iff.mp hy with ⟨_, h'⟩ | ⟨h', h''⟩
        · exact h'
        · exact h''.trans h'
      · exact absurd (p.fst_mem_support_of_mem_edges hy) hP.2
    rw [key y1 h1, key y2 h2]

/-- The last vertex of a path has only one neighbour on the path. -/
theorem path_end_nbr {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (y1 y2 : V) (h1 : s(t, y1) ∈ P.edges) (h2 : s(t, y2) ∈ P.edges) : y1 = y2 :=
  path_start_nbr P.reverse hP.reverse y1 y2 (by simpa using h1) (by simpa using h2)

/-- A vertex has at most two neighbours on a path. -/
theorem path_three_nbr {G : SimpleGraph V} : ∀ {s t : V} (P : G.Walk s t), P.IsPath →
    ∀ v y1 y2 y3, s(v, y1) ∈ P.edges → s(v, y2) ∈ P.edges → s(v, y3) ∈ P.edges →
      y1 = y2 ∨ y1 = y3 ∨ y2 = y3 := by
  intro s t P
  induction P with
  | nil =>
    intro _ v y1 y2 y3 h
    simp at h
  | @cons u w t' h p ih =>
    intro hP v y1 y2 y3 h1 h2 h3
    have hP' := (SimpleGraph.Walk.cons_isPath_iff h p).mp hP
    by_cases hvu : v = u
    · subst hvu
      exact Or.inl (path_start_nbr (SimpleGraph.Walk.cons h p) hP y1 y2 h1 h2)
    · have key : ∀ y, s(v, y) ∈ (SimpleGraph.Walk.cons h p).edges →
          (v = w ∧ y = u) ∨ s(v, y) ∈ p.edges := by
        intro y hy
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
        rcases hy with hy | hy
        · rcases Sym2.eq_iff.mp hy with ⟨h', _⟩ | ⟨h', h''⟩
          · exact absurd h' hvu
          · exact Or.inl ⟨h', h''⟩
        · exact Or.inr hy
      by_cases hvw : v = w
      · subst hvw
        have st : ∀ y y', s(v, y) ∈ p.edges → s(v, y') ∈ p.edges → y = y' :=
          fun y y' => path_start_nbr p hP'.1 y y'
        rcases key y1 h1 with ⟨_, a1⟩ | a1 <;> rcases key y2 h2 with ⟨_, a2⟩ | a2 <;>
          rcases key y3 h3 with ⟨_, a3⟩ | a3
        all_goals first
          | exact Or.inl (a1.trans a2.symm)
          | exact Or.inr (Or.inl (a1.trans a3.symm))
          | exact Or.inr (Or.inr (a2.trans a3.symm))
          | exact Or.inl (st _ _ a1 a2)
          | exact Or.inr (Or.inl (st _ _ a1 a3))
          | exact Or.inr (Or.inr (st _ _ a2 a3))
      · have f : ∀ y, s(v, y) ∈ (SimpleGraph.Walk.cons h p).edges → s(v, y) ∈ p.edges := by
          intro y hy
          rcases key y hy with ⟨h', _⟩ | h'
          · exact absurd h' hvw
          · exact h'
        exact ih hP'.1 v y1 y2 y3 (f y1 h1) (f y2 h2) (f y3 h3)

/-- Let `l` be a path of `H ≤ G` from `t` (first) to `s` (last), let `y` be a vertex of `l` and
let `x` be a neighbour of `y` on `P` that is not on `l`. Then `y` has a neighbour on `l` that is
not a vertex of `P`. -/
theorem outside_nbr (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hP : P.IsPath) (hst : s ≠ t)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (H : SimpleGraph V) (hHG : H ≤ G) (l : List V) (hnd : l.Nodup) (hch : l.IsChain H.Adj)
    (hhead : l.head? = some t) (hlast : l.getLast? = some s)
    (x y : V) (hxy : s(y, x) ∈ P.edges) (hy : y ∈ l) (hx : x ∉ l) :
    ∃ o ∈ l, o ∉ P.support ∧ G.Adj o y := by
  have hyP : y ∈ P.support := P.fst_mem_support_of_mem_edges hxy
  have onP : ∀ c, H.Adj c y → c ∈ P.support → s(y, c) ∈ P.edges := by
    intro c hc hcP
    by_contra hnot
    exact ((hbip y c (hHG hc.symm) hnot).mp hyP) hcP
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
  have hdis := List.disjoint_of_nodup_append hnd
  rw [List.isChain_split] at hch
  obtain ⟨hch1, hch2⟩ := hch
  rcases List.eq_nil_or_concat l1 with rfl | ⟨l1', c, h1c⟩
  · have hyt : y = t := by simpa using hhead
    cases l2 with
    | nil =>
      have hys : y = s := by simpa using hlast
      exact absurd (hys.symm.trans hyt) hst
    | cons b l2' =>
      have hyb : H.Adj y b := (List.isChain_cons_cons.mp hch2).1
      refine ⟨b, by simp, ?_, hHG hyb.symm⟩
      intro hbP
      have e1 := onP b hyb.symm hbP
      rw [hyt] at e1 hxy
      have hbx := path_end_nbr P hP b x e1 hxy
      exact hx (by rw [← hbx]; simp)
  · rw [List.concat_eq_append] at h1c
    subst h1c
    have hcy : H.Adj c y := by
      have h' : (l1' ++ c :: [y]).IsChain H.Adj := by simpa using hch1
      rw [List.isChain_split] at h'
      exact (List.isChain_cons_cons.mp h'.2).1
    cases l2 with
    | nil =>
      have hys : y = s := by simpa using hlast
      refine ⟨c, by simp, ?_, hHG hcy⟩
      intro hcP
      have e1 := onP c hcy hcP
      rw [hys] at e1 hxy
      have hcx := path_start_nbr P hP c x e1 hxy
      exact hx (by rw [← hcx]; simp)
    | cons b l2' =>
      have hyb : H.Adj y b := (List.isChain_cons_cons.mp hch2).1
      have hcb : c ≠ b := fun h =>
        hdis (show c ∈ l1' ++ [c] by simp) (show c ∈ y :: b :: l2' by rw [h]; simp)
      by_cases hcP : c ∈ P.support
      · by_cases hbP : b ∈ P.support
        · exfalso
          rcases path_three_nbr P hP y c b x (onP c hcy hcP) (onP b hyb.symm hbP) hxy
            with h | h | h
          · exact hcb h
          · exact hx (by rw [← h]; simp)
          · exact hx (by rw [← h]; simp)
        · exact ⟨b, by simp, hbP, hHG hyb.symm⟩
      · exact ⟨c, by simp, hcP, hHG hcy⟩

end Defect

section Defects2

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- An interior vertex of a path has two distinct neighbours on the path. -/
theorem path_two_nbrs {G : SimpleGraph V} : ∀ {s t : V} (P : G.Walk s t), P.IsPath →
    ∀ x ∈ P.support, x ≠ s → x ≠ t →
      ∃ a b, a ≠ b ∧ s(a, x) ∈ P.edges ∧ s(b, x) ∈ P.edges := by
  intro s t P
  induction P with
  | nil =>
    intro _ x hx hxs _
    simp at hx
    exact absurd hx hxs
  | @cons u w t' h p ih =>
    intro hP x hx hxu hxt
    have hP' := (SimpleGraph.Walk.cons_isPath_iff h p).mp hP
    have hxp : x ∈ p.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · exact absurd hx hxu
      · exact hx
    by_cases hxw : x = w
    · subst hxw
      cases p with
      | nil => exact absurd rfl hxt
      | @cons _ w2 _ h2 p2 =>
        refine ⟨u, w2, ?_, ?_, ?_⟩
        · intro huw
          apply hP'.2
          rw [huw, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ p2.start_mem_support
        · simp
        · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl Sym2.eq_swap))
    · obtain ⟨a, b, hab, ha, hb⟩ := ih hP'.1 x hxp hxw hxt
      refine ⟨a, b, hab, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ ha
      · rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ hb

end Defects2

end OMA.Lollipop

namespace OMA.T2

variable {α : Type} [DecidableEq α]

/-- `Cons2 l a b`: `a` is immediately followed by `b` in `l`. -/
def Cons2 : List α → α → α → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | x :: y :: r, a, b => (x = a ∧ y = b) ∨ Cons2 (y :: r) a b

omit [DecidableEq α] in
theorem Cons2.mem : ∀ {l : List α} {a b : α}, Cons2 l a b → a ∈ l ∧ b ∈ l
  | [], _, _, h => h.elim
  | [_], _, _, h => h.elim
  | x :: y :: r, a, b, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have := Cons2.mem h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

variable (A : Finset α) (pos : α → ℕ)

/-- Number of consecutive pairs of the list with no end in `A`. -/
def nAp : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: r => (if x ∉ A ∧ y ∉ A then 1 else 0) + nAp (y :: r)

/-- The larger ends of the consecutive pairs with no end in `A`. -/
def Bset : List α → Finset α
  | [] => ∅
  | [_] => ∅
  | x :: y :: r =>
    (if x ∉ A ∧ y ∉ A then {if pos x < pos y then y else x} else ∅) ∪ Bset (y :: r)

theorem count1 : ∀ (r : List α) (x : α),
    (x :: r).IsChain (fun x y => ¬ (x ∈ A ∧ y ∈ A)) →
    nAp A (x :: r) + 2 * (x :: r).countP (· ∈ A) + 1
      = r.length + 1 + (if x ∈ A then 1 else 0) + (if r.getLastD x ∈ A then 1 else 0)
  | [], x, _ => by
    by_cases hx : x ∈ A <;> simp [nAp, hx]
  | y :: r, x, hc => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := count1 r y hc'
    rw [List.countP_cons] at ih ⊢
    rw [List.getLastD_cons]
    simp only [nAp, List.length_cons] at ih ⊢
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy] at ih hxy ⊢ <;> omega

variable {A pos}

theorem B_spec (R : α → α → Prop)
    (hRP : ∀ x y, R x y → x ∉ A → y ∉ A → pos x + 1 = pos y ∨ pos y + 1 = pos x) :
    ∀ (l : List α), l.IsChain R → ∀ z, z ∈ Bset A pos l →
      z ∉ A ∧ ∃ w, w ∉ A ∧ pos w + 1 = pos z ∧ (Cons2 l w z ∨ Cons2 l z w)
  | [], _, z, h => by simp [Bset] at h
  | [_], _, z, h => by simp [Bset] at h
  | x :: y :: r, hc, z, h => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    simp only [Bset, Finset.mem_union] at h
    rcases h with h | h
    · by_cases hc1 : x ∉ A ∧ y ∉ A
      · rw [if_pos hc1, Finset.mem_singleton] at h
        have hp := hRP x y hxy hc1.1 hc1.2
        by_cases hlt : pos x < pos y
        · rw [if_pos hlt] at h
          subst h
          exact ⟨hc1.2, x, hc1.1, by omega, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
        · rw [if_neg hlt] at h
          subst h
          exact ⟨hc1.1, y, hc1.2, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [if_neg hc1] at h
        simp at h
    · obtain ⟨hz, w, hw, hpw, hcw⟩ := B_spec R hRP (y :: r) hc' z h
      exact ⟨hz, w, hw, hpw, hcw.imp Or.inr Or.inr⟩

theorem B_card (hpos : Function.Injective pos) (R : α → α → Prop)
    (hRP : ∀ x y, R x y → x ∉ A → y ∉ A → pos x + 1 = pos y ∨ pos y + 1 = pos x) :
    ∀ (l : List α), l.Nodup → l.IsChain R → (Bset A pos l).card = nAp A l
  | [], _, _ => by simp [Bset, nAp]
  | [_], _, _ => by simp [Bset, nAp]
  | x :: y :: r, hnd, hc => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := B_card hpos R hRP (y :: r) (List.nodup_cons.mp hnd).2 hc'
    have hxn : x ∉ y :: r := (List.nodup_cons.mp hnd).1
    simp only [Bset, nAp]
    by_cases hc1 : x ∉ A ∧ y ∉ A
    · rw [if_pos hc1, if_pos hc1]
      have hp := hRP x y hxy hc1.1 hc1.2
      have hnot : (if pos x < pos y then y else x) ∉ Bset A pos (y :: r) := by
        intro hmem
        obtain ⟨_, w, _, hpw, hcw⟩ := B_spec R hRP (y :: r) hc' _ hmem
        by_cases hlt : pos x < pos y
        · rw [if_pos hlt] at hpw hcw
          have hwx : w = x := hpos (by omega)
          subst hwx
          rcases hcw with h | h
          · exact hxn h.mem.1
          · exact hxn h.mem.2
        · rw [if_neg hlt] at hcw
          rcases hcw with h | h
          · exact hxn h.mem.2
          · exact hxn h.mem.1
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot, ih]
      omega
    · rw [if_neg hc1, if_neg hc1, Finset.empty_union, ih]
      omega

/-- **Forcing lemma.** -/
theorem forcing (n : ℕ) (pos : α → ℕ) (vx : ℕ → α)
    (hpos : Function.Injective pos) (hvx : ∀ i, i ≤ n → pos (vx i) = i)
    (A : Finset α) (hA0 : ∀ a ∈ A, 0 < pos a ∧ pos a < n)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, pos a + 1 ≠ pos b)
    (R : α → α → Prop)
    (hRA : ∀ x y, R x y → ¬ (x ∈ A ∧ y ∈ A))
    (hRP : ∀ x y, R x y → x ∉ A → y ∉ A → pos x + 1 = pos y ∨ pos y + 1 = pos x)
    (x : α) (r : List α) (hnd : (x :: r).Nodup) (hch : (x :: r).IsChain R)
    (hx : x ∉ A) (hlast : r.getLastD x ∉ A)
    (hends : ∀ z, z ∉ A →
      (pos z = 0 ∨ pos z = n ∨ ∃ a ∈ A, pos a + 1 = pos z ∨ pos z + 1 = pos a) → z ∈ x :: r) :
    (∀ z, pos z ≤ n → z ∈ x :: r) ∧
    (∀ y z, y ∉ A → z ∉ A → pos y + 1 = pos z → pos z ≤ n →
      Cons2 (x :: r) y z ∨ Cons2 (x :: r) z y) := by
  classical
  set Q : List α := x :: r with hQ
  have hvxinj : ∀ z, pos z ≤ n → vx (pos z) = z := fun z hz => hpos (hvx _ hz)
  -- counting
  have c1 : nAp A Q + 2 * Q.countP (· ∈ A) + 1 = r.length + 1 + 0 + 0 := by
    have := count1 A r x (List.IsChain.imp (fun a b hab => hRA a b hab) hch)
    rwa [if_neg hx, if_neg hlast] at this
  have hB := B_card hpos R hRP Q hnd hch
  set QA : Finset α := Q.toFinset.filter (· ∈ A) with hQA
  set QN : Finset α := Q.toFinset.filter (· ∉ A) with hQN
  have hcnt : Q.countP (· ∈ A) = QA.card := by
    have : QA = (Q.filter (· ∈ A)).toFinset := by
      ext z
      simp [hQA]
    rw [List.countP_eq_length_filter, this, List.toFinset_card_of_nodup (hnd.filter _)]
  have hsplit : QA.card + QN.card = Q.length := by
    rw [hQA, hQN, Finset.card_filter_add_card_filter_not,
      List.toFinset_card_of_nodup hnd]
  have hQAle : QA.card ≤ A.card := Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)
  set LE : Finset α := insert (vx 0) (A.image (fun a => vx (pos a + 1))) with hLE
  have hLEcard : LE.card = A.card + 1 := by
    rw [hLE, Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
    · intro a ha b hb hab
      have h1 := hvx (pos a + 1) (by have := hA0 a ha; omega)
      have h2 := hvx (pos b + 1) (by have := hA0 b hb; omega)
      have : pos a + 1 = pos b + 1 := by
        have := congrArg pos hab
        simp only [h1, h2] at this
        exact this
      exact hpos (by omega)
    · intro hmem
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hmem
      have h1 := hvx (pos a + 1) (by have := hA0 a ha; omega)
      have h0 := hvx 0 (Nat.zero_le n)
      have := congrArg pos hav
      rw [h1, h0] at this
      omega
  have hLEsub : LE ⊆ QN := by
    intro z hz
    rw [hLE, Finset.mem_insert, Finset.mem_image] at hz
    have h0 := hvx 0 (Nat.zero_le n)
    rcases hz with rfl | ⟨a, ha, rfl⟩
    · have hnA : vx 0 ∉ A := fun h => by have := hA0 _ h; omega
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hends _ hnA (Or.inl h0)), hnA⟩
    · have h1 := hvx (pos a + 1) (by have := hA0 a ha; omega)
      have hnA : vx (pos a + 1) ∉ A := fun h => hAA a ha _ h h1.symm
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (hends _ hnA (Or.inr (Or.inr ⟨a, ha, Or.inl h1.symm⟩))), hnA⟩
  have hBsub : Bset A pos Q ⊆ QN \ LE := by
    intro z hz
    obtain ⟨hzA, w, hwA, hpw, hcw⟩ := B_spec R hRP Q hch z hz
    have hzQ : z ∈ Q := by
      rcases hcw with h | h
      · exact h.mem.2
      · exact h.mem.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzQ, hzA⟩, ?_⟩
    intro hzLE
    rw [hLE, Finset.mem_insert, Finset.mem_image] at hzLE
    rcases hzLE with rfl | ⟨a, ha, rfl⟩
    · have h0 := hvx 0 (Nat.zero_le n)
      omega
    · have h1 := hvx (pos a + 1) (by have := hA0 a ha; omega)
      have : w = a := hpos (by omega)
      exact hwA (this ▸ ha)
  have hsd := Finset.card_sdiff_add_card_eq_card hLEsub
  have hBle := Finset.card_le_card hBsub
  have hlen : Q.length = r.length + 1 := by simp [hQ]
  have hm : QA.card = A.card := by omega
  have hBeq : Bset A pos Q = QN \ LE := Finset.eq_of_subset_of_card_le hBsub (by omega)
  have hAQ : ∀ a ∈ A, a ∈ Q := by
    have : QA = A := Finset.eq_of_subset_of_card_le
      (fun a ha => (Finset.mem_filter.mp ha).2) (by omega)
    intro a ha
    rw [← this] at ha
    exact List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  -- downward induction along each piece
  have key : ∀ d i, i + d = n → vx i ∉ A → vx i ∈ Q ∧ (i < n → vx (i + 1) ∉ A →
      Cons2 Q (vx i) (vx (i + 1)) ∨ Cons2 Q (vx (i + 1)) (vx i)) := by
    intro d
    induction d with
    | zero =>
      intro i hi hiA
      have hpi := hvx i (by omega)
      exact ⟨hends _ hiA (Or.inr (Or.inl (by omega))), fun h => by omega⟩
    | succ d ih =>
      intro i hi hiA
      have hpi := hvx i (by omega)
      have hpi1 := hvx (i + 1) (by omega)
      by_cases hA1 : vx (i + 1) ∈ A
      · exact ⟨hends _ hiA (Or.inr (Or.inr ⟨_, hA1, Or.inr (by omega)⟩)), fun _ h => absurd hA1 h⟩
      · have hin := (ih (i + 1) (by omega) hA1).1
        have hmemB : vx (i + 1) ∈ Bset A pos Q := by
          rw [hBeq]
          refine Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hin, hA1⟩, ?_⟩
          intro hzLE
          rw [hLE, Finset.mem_insert, Finset.mem_image] at hzLE
          rcases hzLE with h | ⟨a, ha, h⟩
          · have := congrArg pos h
            rw [hpi1, hvx 0 (Nat.zero_le n)] at this
            omega
          · have h1 := hvx (pos a + 1) (by have := hA0 a ha; omega)
            have := congrArg pos h
            rw [hpi1, h1] at this
            have : a = vx i := hpos (by omega)
            exact hiA (this ▸ ha)
        obtain ⟨_, w, _, hpw, hcw⟩ := B_spec R hRP Q hch _ hmemB
        have hw : w = vx i := hpos (by omega)
        subst hw
        refine ⟨?_, fun _ _ => hcw⟩
        rcases hcw with h | h
        · exact h.mem.1
        · exact h.mem.2
  refine ⟨?_, ?_⟩
  · intro z hz
    by_cases hzA : z ∈ A
    · exact hAQ z hzA
    · have := (key (n - pos z) (pos z) (by omega) (by rw [hvxinj z hz]; exact hzA)).1
      rwa [hvxinj z hz] at this
  · intro y z hy hzA hyz hz
    have hy' : pos y ≤ n := by omega
    have := (key (n - pos y) (pos y) (by omega) (by rw [hvxinj y hy']; exact hy)).2 (by omega)
      (by rw [hyz, hvxinj z hz]; exact hzA)
    rwa [hyz, hvxinj y hy', hvxinj z hz] at this

end OMA.T2

namespace OMA.T2

open OMA.Lollipop

section Abs

variable (n : ℕ) (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1))

/-- The INNER segment ends: vertices outside `S` that are next to a vertex of `S` and lie
strictly between two vertices of `S`. Only these carry a green edge. -/
def IsEnd (v : Fin (n + 1)) : Prop :=
  v ∉ S ∧ (∃ u ∈ S, u.val + 1 = v.val ∨ v.val + 1 = u.val) ∧ (∃ a ∈ S, a.val < v.val) ∧
    (∃ b ∈ S, v.val < b.val)

/-- `G_1`: the path `0, 1, ..., n` plus one green edge `v - γ v` at every segment end `v`. -/
def G1 : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel (fun a b => a.val + 1 = b.val ∨ (IsEnd n S a ∧ b = γ a))

/-- An inner certificate in position form. -/
structure Cert : Prop where
  hS0 : ∀ u ∈ S, 0 < u.val ∧ u.val < n
  hSS : ∀ a ∈ S, ∀ b ∈ S, a.val + 1 ≠ b.val
  hin : ∃ v, IsEnd n S v
  hγ : ∀ v, IsEnd n S v → γ v ∈ S ∧ (γ v).val + 1 ≠ v.val ∧ v.val + 1 ≠ (γ v).val

variable {n S γ}

theorem IsEnd.ne0 {v : Fin (n + 1)} (hv : IsEnd n S v) : v.val ≠ 0 := by
  obtain ⟨a, _, ha⟩ := hv.2.2.1
  omega

theorem IsEnd.nen {v : Fin (n + 1)} (hv : IsEnd n S v) : v.val ≠ n := by
  obtain ⟨b, _, hb⟩ := hv.2.2.2
  have := b.isLt
  omega

theorem Cert.two_le (hC : Cert n S γ) : 2 ≤ n := by
  obtain ⟨v, hv⟩ := hC.hin
  have h0 := hv.ne0
  have hn := hv.nen
  have := v.isLt
  omega

theorem adj_end (hC : Cert n S γ) {v : Fin (n + 1)} (hv : IsEnd n S v) (x : Fin (n + 1)) :
    (G1 n S γ).Adj v x ↔ x.val + 1 = v.val ∨ v.val + 1 = x.val ∨ x = γ v := by
  rw [G1, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | ⟨_, h⟩) | (h | ⟨hx, h⟩)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact absurd (h ▸ (hC.hγ x hx).1) hv.1
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases h with h | h | h
      · omega
      · omega
      · exact hv.1 (h ▸ (hC.hγ v hv).1)
    · rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hv, h⟩)

theorem G1_noSS (hC : Cert n S γ) (x y : Fin (n + 1)) (h : (G1 n S γ).Adj x y) :
    ¬ (x ∈ S ∧ y ∈ S) := by
  rw [G1, SimpleGraph.fromRel_adj] at h
  rintro ⟨hx, hy⟩
  rcases h with ⟨_, (h | ⟨h, _⟩) | (h | ⟨h, _⟩)⟩
  · exact hC.hSS x hx y hy h
  · exact h.1 hx
  · exact hC.hSS y hy x hx h
  · exact h.1 hy

theorem G1_P (hC : Cert n S γ) (x y : Fin (n + 1)) (h : (G1 n S γ).Adj x y)
    (hx : x ∉ S) (hy : y ∉ S) : x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  rw [G1, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, (h | ⟨h, h'⟩) | (h | ⟨h, h'⟩)⟩
  · exact Or.inl h
  · exact absurd (h' ▸ (hC.hγ x h).1) hy
  · exact Or.inr h
  · exact absurd (h' ▸ (hC.hγ y h).1) hx

open Classical in
theorem deg_end_odd (hC : Cert n S γ) {v : Fin (n + 1)} (hv : IsEnd n S v) :
    Odd ((G1 n S γ).degree v) := by
  have hv0 := hv.ne0
  have hvn := hv.nen
  have hlt : v.val < n := by have := v.isLt; omega
  obtain ⟨hg1, hg2, hg3⟩ := hC.hγ v hv
  have hset : (G1 n S γ).neighborFinset v
      = {(⟨v.val - 1, by omega⟩ : Fin (n + 1)), ⟨v.val + 1, by omega⟩, γ v} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, adj_end hC hv, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
  have : ({(⟨v.val - 1, by omega⟩ : Fin (n + 1)), ⟨v.val + 1, by omega⟩, γ v} :
      Finset (Fin (n + 1))).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
  rw [this]
  decide

/-- The path `n, n-1, ..., 0` (stored with the end first, as in `IsP`). -/
def Pl (n : ℕ) : List (Fin (n + 1)) := (List.finRange (n + 1)).reverse

theorem Pl_chain (n : ℕ) (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1)) :
    (Pl n).IsChain (G1 n S γ).Adj := by
  rw [Pl, List.isChain_reverse, List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_finRange]
  rw [G1, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inr (Or.inl ?_)⟩
  · simp [Fin.ext_iff]
  · simp

end Abs

end OMA.T2

namespace OMA.T2

section ListLemmas

variable {α : Type}

/-- Unordered adjacency in a list. -/
def E2 (l : List α) (a b : α) : Prop := Cons2 l a b ∨ Cons2 l b a

theorem Cons2.snd_tail : ∀ {l : List α} {x a b : α}, Cons2 (x :: l) a b → b ∈ l
  | [], _, _, _, h => h.elim
  | y :: r, x, a, b, h => by
    rcases h with ⟨_, h2⟩ | h
    · rw [← h2]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Cons2.snd_tail h)

theorem Cons2.rel {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R → ∀ {a b}, Cons2 l a b → R a b
  | [], _, _, _, h => h.elim
  | [_], _, _, _, h => h.elim
  | x :: y :: r, hc, a, b, h => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    rcases h with ⟨h1, h2⟩ | h
    · rw [← h1, ← h2]; exact hxy
    · exact Cons2.rel hc' h

theorem Cons2.pred_unique : ∀ {l : List α}, l.Nodup → ∀ {p p' a : α},
    Cons2 l p a → Cons2 l p' a → p = p'
  | [], _, _, _, _, h, _ => h.elim
  | [_], _, _, _, _, h, _ => h.elim
  | x :: y :: r, hnd, p, p', a, h, h' => by
    have hnd' := (List.nodup_cons.mp hnd).2
    have hy : y ∉ r := (List.nodup_cons.mp hnd').1
    rcases h with ⟨h1, h2⟩ | h <;> rcases h' with ⟨h1', h2'⟩ | h'
    · rw [← h1, ← h1']
    · exact absurd (h2 ▸ Cons2.snd_tail h') hy
    · exact absurd (h2' ▸ Cons2.snd_tail h) hy
    · exact Cons2.pred_unique hnd' h h'

theorem Cons2.succ_unique : ∀ {l : List α}, l.Nodup → ∀ {q q' a : α},
    Cons2 l a q → Cons2 l a q' → q = q'
  | [], _, _, _, _, h, _ => h.elim
  | [_], _, _, _, _, h, _ => h.elim
  | x :: y :: r, hnd, q, q', a, h, h' => by
    have hnd' := (List.nodup_cons.mp hnd).2
    have hx : x ∉ y :: r := (List.nodup_cons.mp hnd).1
    rcases h with ⟨h1, h2⟩ | h <;> rcases h' with ⟨h1', h2'⟩ | h'
    · rw [← h2, ← h2']
    · exact absurd (h1 ▸ h'.mem.1) hx
    · exact absurd (h1' ▸ h.mem.1) hx
    · exact Cons2.succ_unique hnd' h h'

/-- An element of a duplicate-free list has at most two neighbours in the list. -/
theorem E2.three {l : List α} (hnd : l.Nodup) {x y z a : α} (hx : E2 l x a) (hy : E2 l y a)
    (hz : E2 l z a) : x = y ∨ x = z ∨ y = z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact Or.inl (Cons2.pred_unique hnd hx hy)
  · exact Or.inl (Cons2.pred_unique hnd hx hy)
  · exact Or.inr (Or.inl (Cons2.pred_unique hnd hx hz))
  · exact Or.inr (Or.inr (Cons2.succ_unique hnd hy hz))
  · exact Or.inr (Or.inr (Cons2.pred_unique hnd hy hz))
  · exact Or.inr (Or.inl (Cons2.succ_unique hnd hx hz))
  · exact Or.inl (Cons2.succ_unique hnd hx hy)
  · exact Or.inl (Cons2.succ_unique hnd hx hy)

end ListLemmas

section Trans

variable {n : ℕ} (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1))
variable {V : Type} (G : SimpleGraph V) (f : Fin (n + 1) → V) (ω : Fin (n + 1) → V)

variable (l : List (Fin (n + 1)))

/-- `u` is entered and left in `l` by two green edges through the same outside vertex. -/
def Dbl (u : Fin (n + 1)) : Prop :=
  ∃ v v', v ≠ v' ∧ E2 l v u ∧ E2 l v' u ∧ IsEnd n S v ∧ IsEnd n S v' ∧ γ v = u ∧ γ v' = u ∧
    ω v = ω v'

open Classical in
/-- The image of a position: the path vertex, or the common outside vertex for a `Dbl` vertex. -/
noncomputable def fT (x : Fin (n + 1)) : V :=
  if h : Dbl S γ ω l x then ω (Classical.choose h) else f x

open Classical in
/-- The outside vertex inserted between two consecutive positions of `l`. -/
noncomputable def ins (a b : Fin (n + 1)) : List V :=
  if IsEnd n S a ∧ b = γ a ∧ ¬ Dbl S γ ω l b then [ω a]
  else if IsEnd n S b ∧ a = γ b ∧ ¬ Dbl S γ ω l a then [ω b] else []

/-- The translated list. -/
noncomputable def T : List (Fin (n + 1)) → List V
  | [] => []
  | [a] => [fT S γ f ω l a]
  | a :: b :: r => fT S γ f ω l a :: (ins S γ ω l a b ++ T (b :: r))

variable {S γ G f ω l}

theorem Dbl.inS (hC : Cert n S γ) {u : Fin (n + 1)} (h : Dbl S γ ω l u) : u ∈ S := by
  obtain ⟨v, _, _, _, _, hv, _, hγ, _⟩ := h
  exact hγ ▸ (hC.hγ v hv).1

theorem Dbl.nbr (hnd : l.Nodup) {u : Fin (n + 1)} (h : Dbl S γ ω l u) {a : Fin (n + 1)}
    (ha : E2 l a u) : IsEnd n S a ∧ γ a = u ∧ ω a = ω (Classical.choose h) := by
  obtain ⟨v', hne, h1, h2, h3, h4, h5, h6, h7⟩ := Classical.choose_spec h
  rcases E2.three hnd ha h1 h2 with rfl | rfl | h'
  · exact ⟨h3, h5, rfl⟩
  · exact ⟨h4, h6, h7.symm⟩
  · exact absurd h' hne

theorem fT_of_not {x : Fin (n + 1)} (h : ¬ Dbl S γ ω l x) : fT S γ f ω l x = f x := by
  rw [fT, dif_neg h]

theorem ins_green1 {a b : Fin (n + 1)} (ha : IsEnd n S a) (hb : b = γ a)
    (hdb : ¬ Dbl S γ ω l b) : ins S γ ω l a b = [ω a] := by
  rw [ins, if_pos ⟨ha, hb, hdb⟩]

theorem ins_green2 (hC : Cert n S γ) {a b : Fin (n + 1)} (hb : IsEnd n S b) (ha : a = γ b)
    (hda : ¬ Dbl S γ ω l a) : ins S γ ω l a b = [ω b] := by
  have hnot : ¬ (IsEnd n S a ∧ b = γ a ∧ ¬ Dbl S γ ω l b) := fun h =>
    h.1.1 (ha ▸ (hC.hγ b hb).1)
  rw [ins, if_neg hnot, if_pos ⟨hb, ha, hda⟩]

theorem ins_dbl1 {a b : Fin (n + 1)} (hbS : ¬ IsEnd n S b)
    (hdb : Dbl S γ ω l b) : ins S γ ω l a b = [] := by
  rw [ins, if_neg (fun h => h.2.2 hdb), if_neg (fun h => hbS h.1)]

theorem ins_dbl2 {a b : Fin (n + 1)} (haS : ¬ IsEnd n S a)
    (hda : Dbl S γ ω l a) : ins S γ ω l a b = [] := by
  rw [ins, if_neg (fun h => haS h.1), if_neg (fun h => h.2.2 hda)]

theorem T_head (a : Fin (n + 1)) (r : List (Fin (n + 1))) :
    ∃ rest, T S γ f ω l (a :: r) = fT S γ f ω l a :: rest := by
  cases r with
  | nil => exact ⟨[], rfl⟩
  | cons b r => exact ⟨_, rfl⟩

theorem mem_ins {a b : Fin (n + 1)} {y : V} (hy : y ∈ ins S γ ω l a b) :
    ∃ v, IsEnd n S v ∧ ¬ Dbl S γ ω l (γ v) ∧ y = ω v ∧
      ((v = a ∧ γ v = b) ∨ (v = b ∧ γ v = a)) := by
  rw [ins] at hy
  split_ifs at hy with h1 h2
  · rw [List.mem_singleton] at hy
    exact ⟨a, h1.1, h1.2.1 ▸ h1.2.2, hy, Or.inl ⟨rfl, h1.2.1.symm⟩⟩
  · rw [List.mem_singleton] at hy
    exact ⟨b, h2.1, h2.2.1 ▸ h2.2.2, hy, Or.inr ⟨rfl, h2.2.1.symm⟩⟩
  · simp at hy

theorem ins_nodup (a b : Fin (n + 1)) : (ins S γ ω l a b).Nodup := by
  rw [ins]
  split_ifs <;> simp

theorem T_mem (hC : Cert n S γ) : ∀ (m : List (Fin (n + 1))) (y : V), y ∈ T S γ f ω l m →
    (∃ x ∈ m, y = fT S γ f ω l x) ∨
    (∃ v, IsEnd n S v ∧ ¬ Dbl S γ ω l (γ v) ∧ y = ω v ∧ E2 m v (γ v))
  | [], y, h => by simp [T] at h
  | [a], y, h => by
    simp only [T, List.mem_singleton] at h
    exact Or.inl ⟨a, List.mem_singleton_self a, h⟩
  | a :: b :: r, y, h => by
    have hT : T S γ f ω l (a :: b :: r)
        = fT S γ f ω l a :: (ins S γ ω l a b ++ T S γ f ω l (b :: r)) := rfl
    rw [hT, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact Or.inl ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨v, hv, hd, hyv, hcase⟩ := mem_ins h
      refine Or.inr ⟨v, hv, hd, hyv, ?_⟩
      rcases hcase with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact Or.inl (Or.inl ⟨rfl, h2.symm⟩)
      · exact Or.inr (Or.inl ⟨h2.symm, rfl⟩)
    · rcases T_mem hC (b :: r) y h with ⟨x, hx, hyx⟩ | ⟨v, hv, hd, hyv, he⟩
      · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, hyx⟩
      · exact Or.inr ⟨v, hv, hd, hyv, he.imp Or.inr Or.inr⟩

theorem T_len : ∀ m : List (Fin (n + 1)), m.length ≤ (T S γ f ω l m).length
  | [] => by simp [T]
  | [a] => by simp [T]
  | a :: b :: r => by
    have ih : (b :: r).length ≤ (T S γ f ω l (b :: r)).length := T_len (b :: r)
    have hT : T S γ f ω l (a :: b :: r)
        = fT S γ f ω l a :: (ins S γ ω l a b ++ T S γ f ω l (b :: r)) := rfl
    simp only [hT, List.length_cons, List.length_append] at ih ⊢
    omega

theorem T_len_gain : ∀ (m : List (Fin (n + 1))) (a b : Fin (n + 1)), Cons2 m a b →
    ins S γ ω l a b ≠ [] → m.length + 1 ≤ (T S γ f ω l m).length
  | [], _, _, h, _ => h.elim
  | [_], _, _, h, _ => h.elim
  | x :: y :: r, a, b, h, hne => by
    have hT : T S γ f ω l (x :: y :: r)
        = fT S γ f ω l x :: (ins S γ ω l x y ++ T S γ f ω l (y :: r)) := rfl
    simp only [hT, List.length_cons, List.length_append]
    rcases h with ⟨h1, h2⟩ | h
    · have := T_len (S := S) (γ := γ) (f := f) (ω := ω) (l := l) (y :: r)
      have hpos : 0 < (ins S γ ω l x y).length := by
        rw [h1, h2]; exact List.length_pos_of_ne_nil hne
      simp only [List.length_cons] at this
      omega
    · have : (y :: r).length + 1 ≤ (T S γ f ω l (y :: r)).length := T_len_gain (y :: r) a b h hne
      simp only [List.length_cons] at this
      omega

theorem T_last : ∀ (m : List (Fin (n + 1))) (z : Fin (n + 1)), m.getLast? = some z →
    (T S γ f ω l m).getLast? = some (fT S γ f ω l z)
  | [], _, h => by simp at h
  | [a], z, h => by
    simp at h
    simp [T, h]
  | a :: b :: r, z, h => by
    have ih : (T S γ f ω l (b :: r)).getLast? = some (fT S γ f ω l z) := T_last (b :: r) z
      (by rw [List.getLast?_cons_cons] at h; exact h)
    obtain ⟨rest, hrest⟩ := T_head (S := S) (γ := γ) (f := f) (ω := ω) (l := l) b r
    have hT : T S γ f ω l (a :: b :: r)
        = (fT S γ f ω l a :: ins S γ ω l a b) ++ T S γ f ω l (b :: r) := rfl
    rw [hT, List.getLast?_append_of_ne_nil _ (by rw [hrest]; simp), ih]

/-- A vertex of `S` that is joined in `l` to a segment end by a green edge and also to one of its
two neighbours on the path is not of type `Dbl`. -/
theorem not_dbl_of_gain (hC : Cert n S γ) (hnd : l.Nodup) {u w : Fin (n + 1)}
    (hew : E2 l w u) (hw : w.val + 1 = u.val ∨ u.val + 1 = w.val) : ¬ Dbl S γ ω l u := by
  intro h
  have := h.nbr hnd hew
  have h2 := hC.hγ w this.1
  rw [this.2.1] at h2
  omega

end Trans

end OMA.T2

namespace OMA.T2

open OMA.Lollipop

section Final

/-- The path form of Lemma 2.5 of Li and Liu (arXiv:2406.07942), as a statement about positions:
in `G_1` there is a path from `0` to `n` through all positions in which some vertex `γ v` of `S` is
joined to the segment end `v` by its green edge and also to one of its two path neighbours. -/
def GainLemma : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1)), Cert n S γ →
    ∃ l : List (Fin (n + 1)), l.Nodup ∧ l.IsChain (G1 n S γ).Adj ∧
      l.head? = some (Fin.last n) ∧ l.getLast? = some 0 ∧ (∀ z, z ∈ l) ∧
      ∃ v w, IsEnd n S v ∧ E2 l v (γ v) ∧ E2 l w (γ v) ∧
        (w.val + 1 = (γ v).val ∨ (γ v).val + 1 = w.val)

variable {V : Type}

theorem getVert_edge {G : SimpleGraph V} : ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i < p.length →
    s(p.getVert i, p.getVert (i + 1)) ∈ p.edges
  | _, _, .nil, i, h => by simp at h
  | _, _, .cons h p, 0, _ => by simp
  | _, _, .cons h p, i + 1, hi => by
    rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ,
      SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_of_mem _ (getVert_edge p i (by simpa using hi))

variable [DecidableEq V]

/-- From a list in `G` to a longer path. -/
theorem longer_of_list (G : SimpleGraph V) (s t : V) (n : ℕ) (m : List V) (hnd : m.Nodup)
    (hch : m.IsChain G.Adj) (hhead : m.head? = some t) (hlast : m.getLast? = some s)
    (hlen : n + 2 ≤ m.length) : ∃ Q : G.Walk s t, Q.IsPath ∧ n < Q.length := by
  obtain ⟨q, hq⟩ := exists_walk G m t s hch hhead hlast
  refine ⟨q.reverse, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_reverse, hq]
    exact List.nodup_reverse.mpr hnd
  · have := q.length_support
    rw [hq] at this
    rw [SimpleGraph.Walk.length_reverse]
    omega

end Final

end OMA.T2

namespace OMA.T2

open OMA.Lollipop

section ListLemmas2

variable {α : Type}

theorem E2.symm {l : List α} {a b : α} (h : E2 l a b) : E2 l b a := Or.symm h

theorem Cons2.pred_exists : ∀ {l : List α} {z : α}, z ∈ l → l.head? ≠ some z → ∃ p, Cons2 l p z
  | [], _, h, _ => by simp at h
  | [x], z, h, hh => by
    rw [List.mem_singleton] at h
    subst h
    simp at hh
  | x :: y :: r, z, h, hh => by
    by_cases hy : y = z
    · exact ⟨x, Or.inl ⟨rfl, hy⟩⟩
    · have hz : z ∈ y :: r := by
        rcases List.mem_cons.mp h with h | h
        · subst h
          simp at hh
        · exact h
      obtain ⟨p, hp⟩ := Cons2.pred_exists hz (by simpa using hy)
      exact ⟨p, Or.inr hp⟩

theorem Cons2.succ_exists : ∀ {l : List α} {z : α}, z ∈ l → l.getLast? ≠ some z →
    ∃ q, Cons2 l z q
  | [], _, h, _ => by simp at h
  | [x], z, h, hh => by
    rw [List.mem_singleton] at h
    subst h
    simp at hh
  | x :: y :: r, z, h, hh => by
    by_cases hx : x = z
    · exact ⟨y, Or.inl ⟨hx, rfl⟩⟩
    · have hz : z ∈ y :: r := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.getLast?_cons_cons] at hh
      obtain ⟨q, hq⟩ := Cons2.succ_exists hz hh
      exact ⟨q, Or.inr hq⟩

theorem Cons2.not_last : ∀ {l : List α}, l.Nodup → ∀ {a b : α}, Cons2 l a b →
    l.getLast? ≠ some a
  | [], _, _, _, h => h.elim
  | [_], _, _, _, h => h.elim
  | x :: y :: r, hnd, a, b, h => by
    rw [List.getLast?_cons_cons]
    have hnd' := (List.nodup_cons.mp hnd).2
    rcases h with ⟨h1, _⟩ | h
    · intro hl
      have : a ∈ y :: r := List.mem_of_getLast? hl
      exact (List.nodup_cons.mp hnd).1 (by rw [h1]; exact this)
    · exact Cons2.not_last hnd' h

theorem Cons2.not_head : ∀ {l : List α}, l.Nodup → ∀ {a b : α}, Cons2 l a b →
    l.head? ≠ some b
  | [], _, _, _, h => h.elim
  | x :: r, hnd, a, b, h => by
    intro hh
    have hb : b ∈ r := Cons2.snd_tail h
    have hx : x = b := by simpa using hh
    exact (List.nodup_cons.mp hnd).1 (hx ▸ hb)

theorem Cons2.two_dir : ∀ {l : List α}, l.Nodup → ∀ {p x q : α}, Cons2 l p x → Cons2 l x q →
    p ≠ q
  | [], _, _, _, _, h, _ => h.elim
  | [_], _, _, _, _, h, _ => h.elim
  | a :: b :: r, hnd, p, x, q, h, h' => by
    have hnd' := (List.nodup_cons.mp hnd).2
    have ha : a ∉ b :: r := (List.nodup_cons.mp hnd).1
    rcases h with ⟨h1, h2⟩ | h <;> rcases h' with ⟨h1', h2'⟩ | h'
    · exact absurd (by rw [h1', ← h2]; exact List.mem_cons_self) ha
    · intro hpq
      exact ha (by rw [h1, hpq]; exact h'.mem.2)
    · exact absurd (by rw [h1']; exact h.mem.2) ha
    · exact Cons2.two_dir hnd' h h'

theorem chain_of_cons2 {R : α → α → Prop} : ∀ (m : List α), (∀ a b, Cons2 m a b → R a b) →
    m.IsChain R
  | [], _ => List.IsChain.nil
  | [x], _ => List.IsChain.singleton x
  | x :: y :: r, h => List.isChain_cons_cons.mpr ⟨h x y (Or.inl ⟨rfl, rfl⟩),
      chain_of_cons2 (y :: r) (fun a b hab => h a b (Or.inr hab))⟩

/-- Two duplicate-free lists with the same first element, the second at least as long as the
first, are equal if consecutive elements of the second are neighbours in the first. -/
theorem path_unique_list : ∀ (l m : List α), l.Nodup → m.Nodup → m.IsChain (E2 l) →
    m.head? = l.head? → l.length ≤ m.length → m = l
  | [], m, _, _, _, hh, _ => by
    cases m with
    | nil => rfl
    | cons c m' => simp at hh
  | [a], m, _, _, hc, hh, _ => by
    cases m with
    | nil => simp at hh
    | cons c m' =>
      cases m' with
      | nil =>
        simp at hh
        rw [hh]
      | cons d m'' =>
        have := (List.isChain_cons_cons.mp hc).1
        rcases this with h | h <;> exact h.elim
  | a :: b :: l'', m, hl, hm, hc, hh, hlen => by
    cases m with
    | nil => simp at hh
    | cons c m' =>
      have hca : c = a := by simpa using hh
      subst hca
      cases m' with
      | nil => simp at hlen
      | cons d m'' =>
        obtain ⟨hcd, hc'⟩ := List.isChain_cons_cons.mp hc
        have ha : c ∉ b :: l'' := (List.nodup_cons.mp hl).1
        have hdb : d = b := by
          rcases hcd with h | h
          · rcases h with ⟨_, h2⟩ | h
            · exact h2.symm
            · exact absurd h.mem.1 ha
          · exact absurd (Cons2.snd_tail h) ha
        subst hdb
        have hcm : c ∉ d :: m'' := (List.nodup_cons.mp hm).1
        have hch2 : (d :: m'').IsChain (E2 (d :: l'')) := by
          refine chain_imp_mem (d :: m'') hc' (fun x hx y hy hxy => ?_)
          rcases hxy with h | h
          · rcases h with ⟨h1, _⟩ | h
            · exact absurd (h1 ▸ hx) hcm
            · exact Or.inl h
          · rcases h with ⟨h1, _⟩ | h
            · exact absurd (h1 ▸ hy) hcm
            · exact Or.inr h
        have ih := path_unique_list (d :: l'') (d :: m'') (List.nodup_cons.mp hl).2
          (List.nodup_cons.mp hm).2 hch2 rfl (by simpa using hlen)
        rw [ih]

end ListLemmas2

section Gain

variable {n : ℕ} {S : Finset (Fin (n + 1))} {γ : Fin (n + 1) → Fin (n + 1)}

/-- The vertex number `i`. -/
def vx (n : ℕ) (i : ℕ) : Fin (n + 1) := if h : i < n + 1 then ⟨i, h⟩ else 0

theorem vx_val {i : ℕ} (hi : i ≤ n) : (vx n i).val = i := by
  simp [vx, Nat.lt_succ_of_le hi]

theorem vx_eq (z : Fin (n + 1)) : vx n z.val = z := by
  unfold vx
  rw [dif_pos z.isLt]

theorem vx_eq' {z : Fin (n + 1)} {i : ℕ} (h : z.val = i) : vx n i = z := by
  rw [← h, vx_eq]

theorem vx_zero (n : ℕ) : vx n 0 = 0 := vx_eq' (z := (0 : Fin (n + 1))) (i := 0) rfl

/-- The forcing lemma for lists of positions from `n` to `0`. -/
theorem forcing_fin (A : Finset (Fin (n + 1))) (hA0 : ∀ a ∈ A, 0 < a.val ∧ a.val < n)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, a.val + 1 ≠ b.val)
    (R : Fin (n + 1) → Fin (n + 1) → Prop)
    (hRA : ∀ x y, R x y → ¬ (x ∈ A ∧ y ∈ A))
    (hRP : ∀ x y, R x y → x ∉ A → y ∉ A → x.val + 1 = y.val ∨ y.val + 1 = x.val)
    (l : List (Fin (n + 1))) (hnd : l.Nodup) (hch : l.IsChain R)
    (hhead : l.head? = some (Fin.last n)) (hlast : l.getLast? = some 0)
    (hends : ∀ z, z ∉ A →
      (z.val = 0 ∨ z.val = n ∨ ∃ a ∈ A, a.val + 1 = z.val ∨ z.val + 1 = a.val) → z ∈ l) :
    (∀ z, z ∈ l) ∧ (∀ y z, y ∉ A → z ∉ A → y.val + 1 = z.val → E2 l y z) := by
  obtain ⟨x, r, rfl⟩ : ∃ x r, l = x :: r := by
    cases l with
    | nil => simp at hhead
    | cons x r => exact ⟨x, r, rfl⟩
  have hx : x = Fin.last n := by simpa using hhead
  subst hx
  have hgl : r.getLastD (Fin.last n) = 0 := by
    rw [List.getLast?_cons] at hlast
    rw [List.getLastD_eq_getLast?]
    exact Option.some.inj hlast
  have hf := forcing n (fun v : Fin (n + 1) => v.val)
    (fun i => if h : i < n + 1 then ⟨i, h⟩ else 0)
    (fun a b h => Fin.ext h) (fun i hi => by simp [Nat.lt_succ_of_le hi])
    A hA0 hAA R hRA hRP (Fin.last n) r hnd hch
    (fun h => by have := (hA0 _ h).2; simp at this)
    (by rw [hgl]; intro h; have := (hA0 _ h).1; simp at this) hends
  exact ⟨fun z => hf.1 z (Nat.le_of_lt_succ z.isLt),
    fun y z hy hz hyz => hf.2 y z hy hz hyz (Nat.le_of_lt_succ z.isLt)⟩

theorem Pl_head (n : ℕ) : (Pl n).head? = some (Fin.last n) := by
  rw [Pl, List.head?_reverse, List.getLast?_eq_some_getLast (by simp)]
  simp [List.getLast_eq_getElem]
  rfl

theorem Pl_last (n : ℕ) : (Pl n).getLast? = some 0 := by
  rw [Pl, List.getLast?_reverse, List.finRange_succ]
  rfl

theorem Pl_nodup (n : ℕ) : (Pl n).Nodup := List.nodup_reverse.mpr (List.nodup_finRange _)

theorem Pl_mem (n : ℕ) (z : Fin (n + 1)) : z ∈ Pl n := List.mem_reverse.mpr (List.mem_finRange z)

/-- Consecutive positions are consecutive in `Pl`. -/
theorem consec_Pl (n : ℕ) (y z : Fin (n + 1)) (h : y.val + 1 = z.val) : E2 (Pl n) y z := by
  have hch : (Pl n).IsChain (fun a b : Fin (n + 1) => a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
    rw [Pl, List.isChain_reverse, List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_finRange]
    right
    simp
  exact (forcing_fin (∅ : Finset (Fin (n + 1))) (by simp) (by simp) _ (by simp)
    (fun x y h _ _ => h) (Pl n) (Pl_nodup n) hch (Pl_head n) (Pl_last n)
    (fun z _ _ => Pl_mem n z)).2 y z (by simp) (by simp) h

/-- The paths of `G_1` from `0` to `n` through all positions. -/
structure Val (n : ℕ) (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1))
    (l : List (Fin (n + 1))) : Prop where
  nd : l.Nodup
  ch : l.IsChain (G1 n S γ).Adj
  hd : l.head? = some (Fin.last n)
  lst : l.getLast? = some 0
  all : ∀ z, z ∈ l

theorem Val.len {l : List (Fin (n + 1))} (hl : Val n S γ l) : l.length = n + 1 := by
  have h1 : (Finset.univ : Finset (Fin (n + 1))) ⊆ l.toFinset := fun z _ =>
    List.mem_toFinset.mpr (hl.all z)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 := h2.trans (List.toFinset_card_le l)
  have h4 := hl.nd.length_le_card
  rw [Fintype.card_fin] at h4
  omega

/-- A path of `G_1` without green edges is `Pl`. -/
theorem no_green_eq_Pl {l : List (Fin (n + 1))} (hl : Val n S γ l)
    (h : ∀ a b, Cons2 l a b → a.val + 1 = b.val ∨ b.val + 1 = a.val) : l = Pl n := by
  refine path_unique_list (Pl n) l (Pl_nodup n) hl.nd ?_ (by rw [hl.hd, Pl_head]) ?_
  · refine chain_of_cons2 l (fun a b hab => ?_)
    rcases h a b hab with h | h
    · exact consec_Pl n a b h
    · exact (consec_Pl n b a h).symm
  · rw [hl.len]
    simp [Pl]

/-- The gain property. -/
def Gain (n : ℕ) (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1))
    (l : List (Fin (n + 1))) : Prop :=
  ∃ v w, IsEnd n S v ∧ E2 l v (γ v) ∧ E2 l w (γ v) ∧
    (w.val + 1 = (γ v).val ∨ (γ v).val + 1 = w.val)

/-- The number of path edges `i, i+1` used by `l`. -/
noncomputable def mu (l : List (Fin (n + 1))) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun i => E2 l (vx n i) (vx n (i + 1)))).card

theorem whole (hC : Cert n S γ) {l : List (Fin (n + 1))} (hl : Val n S γ l) :
    ∀ y z, y ∉ S → z ∉ S → y.val + 1 = z.val → E2 l y z :=
  (forcing_fin S hC.hS0 hC.hSS _ (G1_noSS hC) (G1_P hC) l hl.nd hl.ch hl.hd hl.lst
    (fun z _ _ => hl.all z)).2

end Gain

end OMA.T2

namespace OMA.T2

open OMA.Lollipop

section Gain2

variable {n : ℕ} {S : Finset (Fin (n + 1))} {γ : Fin (n + 1) → Fin (n + 1)}

theorem G1_green {a b : Fin (n + 1)} (h : (G1 n S γ).Adj a b)
    (hnc : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) :
    (IsEnd n S a ∧ b = γ a) ∨ (IsEnd n S b ∧ a = γ b) := by
  rw [G1, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, (h | h) | (h | h)⟩
  · exact absurd (Or.inl h) hnc
  · exact Or.inl h
  · exact absurd (Or.inr h) hnc
  · exact Or.inr h

theorem G1_of_consec {a b : Fin (n + 1)} (h : a.val + 1 = b.val) : (G1 n S γ).Adj a b := by
  rw [G1, SimpleGraph.fromRel_adj]
  exact ⟨fun e => by rw [e] at h; omega, Or.inl (Or.inl h)⟩

/-- **Second path.** In `G_1` there is a second path from `0` to `n` through all vertices. Only
the inner segment ends carry green edges; the two outer pieces are forced because they hang on
the two ends of the path. -/
theorem second_path (hC : Cert n S γ) : ∃ l : List (Fin (n + 1)), l ≠ Pl n ∧ Val n S γ l := by
  classical
  have h2 := hC.two_le
  set W : Finset (Fin (n + 1)) := Finset.univ.filter (fun v => v ≠ 0 ∧
    ((v = Fin.last n ∧ Even ((G1 n S γ).degree v)) ∨
      (v ≠ Fin.last n ∧ Odd ((G1 n S γ).degree v)))) with hW
  have hl0 : Fin.last n ≠ (0 : Fin (n + 1)) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    omega
  have hneW : ∃ w ∈ W, w ≠ 0 := by
    obtain ⟨v, hv⟩ := hC.hin
    have hv0 : v ≠ 0 := fun e => hv.ne0 (by rw [e]; rfl)
    have hvl : v ≠ Fin.last n := fun e => hv.nen (by rw [e]; rfl)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, Or.inr ⟨hvl, deg_end_odd hC hv⟩⟩, hv0⟩
  have hE := even_card_paths (G1 n S γ) 0 W (Fin.last n)
    (fun v hv0 hvt => by
      rw [hW, Finset.mem_filter]
      exact ⟨fun h => (h.2.2.resolve_left (fun h' => hvt h'.1)).2,
        fun h => ⟨Finset.mem_univ _, hv0, Or.inr ⟨hvt, h⟩⟩⟩)
    ⟨fun h => by
        rw [hW, Finset.mem_filter] at h
        exact (h.2.2.resolve_right (fun h' => h'.1 rfl)).2,
      fun h => by
        rw [hW, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hl0, Or.inl ⟨rfl, h⟩⟩⟩ hneW
  have hlP : Pl n ∈ (Pset (G1 n S γ) 0 W).filter (fun m => m.head? = some (Fin.last n)) := by
    rw [Finset.mem_filter, mem_Pset]
    exact ⟨⟨Pl_nodup n, Pl_chain n S γ, Pl_last n, fun w _ => Pl_mem n w⟩, Pl_head n⟩
  have hcard : 1 < ((Pset (G1 n S γ) 0 W).filter
      (fun m => m.head? = some (Fin.last n))).card := by
    have hpos := Finset.card_pos.mpr ⟨_, hlP⟩
    rcases hE with ⟨c, hc⟩
    omega
  obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne hcard (Pl n)
  rw [Finset.mem_filter, mem_Pset] at hl
  obtain ⟨⟨hnd, hch, hlast, hWl⟩, hhead⟩ := hl
  have hheadmem : Fin.last n ∈ l := by
    cases l with
    | nil => simp at hhead
    | cons x r =>
      simp at hhead
      simp [hhead]
  have hnothead : ∀ x : Fin (n + 1), x.val ≠ n → l.head? ≠ some x := by
    intro x hx h
    apply hx
    rw [hhead] at h
    rw [← Option.some.inj h]
    rfl
  have hnotlast : ∀ x : Fin (n + 1), x.val ≠ 0 → l.getLast? ≠ some x := by
    intro x hx h
    apply hx
    rw [hlast] at h
    rw [← Option.some.inj h]
    rfl
  -- outside the inner part the graph `G_1` is the path
  have hout : ∀ i x : Fin (n + 1), i ∉ S → ¬ IsEnd n S i → (G1 n S γ).Adj i x →
      (x.val + 1 = i.val ∨ i.val + 1 = x.val) := by
    intro i x hiS hiE hadj
    by_contra hnc
    rcases G1_green hadj (fun h => hnc h.symm) with ⟨h, _⟩ | ⟨hxE, hi⟩
    · exact hiE h
    · exact hiS (hi ▸ (hC.hγ x hxE).1)
  have hlo_out : ∀ i : Fin (n + 1), (∀ a ∈ S, i.val < a.val) → i ∉ S ∧ ¬ IsEnd n S i := by
    intro i h
    refine ⟨fun hi => lt_irrefl _ (h i hi), fun hE => ?_⟩
    obtain ⟨a, ha, hlt⟩ := hE.2.2.1
    have := h a ha
    omega
  have hhi_out : ∀ i : Fin (n + 1), (∀ a ∈ S, a.val < i.val) → i ∉ S ∧ ¬ IsEnd n S i := by
    intro i h
    refine ⟨fun hi => lt_irrefl _ (h i hi), fun hE => ?_⟩
    obtain ⟨b, hb, hlt⟩ := hE.2.2.2
    have := h b hb
    omega
  obtain ⟨v0, hv0E⟩ := hC.hin
  obtain ⟨a0, ha0S, ha0v⟩ := hv0E.2.2.1
  obtain ⟨b0, hb0S, hb0v⟩ := hv0E.2.2.2
  have hb0n := (hC.hS0 b0 hb0S).2
  have ha00 := (hC.hS0 a0 ha0S).1
  -- the lower outer piece
  have hCl : ∀ j, (∀ a ∈ S, j + 1 < a.val) → ¬ Cons2 l (vx n j) (vx n (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _ h
      exact Cons2.not_last hnd h (by rw [hlast, vx_zero])
    | succ j ih =>
      intro hj h
      have hjb := hj b0 hb0S
      have hj1 : (vx n (j + 1)).val = j + 1 := vx_val (by omega)
      obtain ⟨p, hp⟩ := Cons2.pred_exists h.mem.1 (hnothead _ (by rw [hj1]; omega))
      have ho := hlo_out (vx n (j + 1)) (fun a ha => by rw [hj1]; have := hj a ha; omega)
      rcases hout (vx n (j + 1)) p ho.1 ho.2 (Cons2.rel hch hp).symm with h1 | h1
      · have hpj : p = vx n j := (vx_eq' (by rw [hj1] at h1; omega)).symm
        rw [hpj] at hp
        exact ih (fun a ha => by have := hj a ha; omega) hp
      · exact Cons2.two_dir hnd hp h (vx_eq' (by rw [hj1] at h1; omega)).symm
  have hM : ∀ i, (∀ a ∈ S, i < a.val) → vx n i ∈ l := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [vx_zero]
      exact List.mem_of_getLast? hlast
    | succ i ih =>
      intro hi
      have hib := hi b0 hb0S
      have hin := ih (fun a ha => by have := hi a ha; omega)
      have hiv : (vx n i).val = i := vx_val (by omega)
      obtain ⟨p, hp⟩ := Cons2.pred_exists hin (hnothead _ (by rw [hiv]; omega))
      have ho := hlo_out (vx n i) (fun a ha => by rw [hiv]; have := hi a ha; omega)
      rcases hout (vx n i) p ho.1 ho.2 (Cons2.rel hch hp).symm with h1 | h1
      · rw [hiv] at h1
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨p.val, h1.symm⟩
        have hpk : p = vx n k := (vx_eq' (by omega)).symm
        rw [hpk] at hp
        exact absurd hp (hCl k (fun a ha => by have := hi a ha; omega))
      · rw [hiv] at h1
        rw [vx_eq' h1.symm]
        exact hp.mem.1
  -- the upper outer piece
  have hCh : ∀ d j, j + d = n → j < n → (∀ a ∈ S, a.val < j) →
      ¬ Cons2 l (vx n j) (vx n (j + 1)) := by
    intro d
    induction d with
    | zero =>
      intro j hjd hjn
      omega
    | succ d ih =>
      intro j hjd hjn hj h
      have hj1 : (vx n (j + 1)).val = j + 1 := vx_val (by omega)
      have hj0 : (vx n j).val = j := vx_val (by omega)
      by_cases hj1n : j + 1 = n
      · have hlast' : vx n (j + 1) = Fin.last n := vx_eq' (by rw [hj1n]; rfl)
        rw [hlast'] at h
        exact Cons2.not_head hnd h hhead
      · obtain ⟨q, hq⟩ := Cons2.succ_exists h.mem.2 (hnotlast _ (by rw [hj1]; omega))
        have ho := hhi_out (vx n (j + 1)) (fun a ha => by rw [hj1]; have := hj a ha; omega)
        rcases hout (vx n (j + 1)) q ho.1 ho.2 (Cons2.rel hch hq) with h1 | h1
        · exact Cons2.two_dir hnd h hq (vx_eq' (by rw [hj1] at h1; omega))
        · have hq2 : q = vx n (j + 1 + 1) := (vx_eq' (by rw [hj1] at h1; omega)).symm
          rw [hq2] at hq
          exact ih (j + 1) (by omega) (by omega) (fun a ha => by have := hj a ha; omega) hq
  have hMh : ∀ d i, i + d = n → (∀ a ∈ S, a.val < i) → vx n i ∈ l := by
    intro d
    induction d with
    | zero =>
      intro i hid _
      have : vx n i = Fin.last n := vx_eq' (by rw [← hid]; rfl)
      rw [this]
      exact hheadmem
    | succ d ih =>
      intro i hid hi
      have hin := ih (i + 1) (by omega) (fun a ha => by have := hi a ha; omega)
      have hi1 : (vx n (i + 1)).val = i + 1 := vx_val (by omega)
      obtain ⟨q, hq⟩ := Cons2.succ_exists hin (hnotlast _ (by rw [hi1]; omega))
      have ho := hhi_out (vx n (i + 1)) (fun a ha => by rw [hi1]; have := hi a ha; omega)
      rcases hout (vx n (i + 1)) q ho.1 ho.2 (Cons2.rel hch hq) with h1 | h1
      · rw [hi1] at h1
        rw [vx_eq' (z := q) (by omega)]
        exact hq.mem.2
      · rw [hi1] at h1
        have hq2 : q = vx n (i + 1 + 1) := (vx_eq' (by omega)).symm
        rw [hq2] at hq
        have hqn := q.isLt
        exact absurd hq (hCh d (i + 1) (by omega) (by omega)
          (fun a ha => by have := hi a ha; omega))
  have hf := forcing_fin S hC.hS0 hC.hSS _ (G1_noSS hC) (G1_P hC) l hnd hch hhead hlast
    (by
      intro z hzS hz
      by_cases hz0 : z.val = 0
      · have : z = 0 := Fin.ext hz0
        rw [this]
        exact List.mem_of_getLast? hlast
      by_cases hzn : z.val = n
      · have : z = Fin.last n := Fin.ext hzn
        rw [this]
        exact hheadmem
      obtain ⟨a, ha, hc⟩ : ∃ a ∈ S, a.val + 1 = z.val ∨ z.val + 1 = a.val := by
        rcases hz with h | h | h
        · exact absurd h hz0
        · exact absurd h hzn
        · exact h
      by_cases hlo : ∃ a' ∈ S, a'.val < z.val
      · by_cases hhi : ∃ b ∈ S, z.val < b.val
        · have hzE : IsEnd n S z := ⟨hzS, ⟨a, ha, hc⟩, hlo, hhi⟩
          apply hWl
          rw [hW, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun e => hz0 (by rw [e]; rfl),
            Or.inr ⟨fun e => hzn (by rw [e]; rfl), deg_end_odd hC hzE⟩⟩
        · have hall : ∀ b ∈ S, b.val < z.val := by
            intro b hb
            have h1 : ¬ z.val < b.val := fun h => hhi ⟨b, hb, h⟩
            have h2 : b.val ≠ z.val := fun h => hzS (by rw [← Fin.ext h]; exact hb)
            omega
          have := hMh (n - z.val) z.val (by have := z.isLt; omega) hall
          rwa [vx_eq] at this
      · have hall : ∀ b ∈ S, z.val < b.val := by
          intro b hb
          have h1 : ¬ b.val < z.val := fun h => hlo ⟨b, hb, h⟩
          have h2 : b.val ≠ z.val := fun h => hzS (by rw [← Fin.ext h]; exact hb)
          omega
        have := hM z.val hall
        rwa [vx_eq] at this)
  exact ⟨l, hne, ⟨hnd, hch, hhead, hlast, hf.1⟩⟩

/-- **Improvement step** (the extremal argument of Lemma 2.5 of Li and Liu): a path of `G_1`
different from `Pl` without the gain property can be replaced by one that uses more edges of the
original path. -/
theorem improve (hC : Cert n S γ) {l : List (Fin (n + 1))} (hl : Val n S γ l) (hne : l ≠ Pl n)
    (hng : ¬ Gain n S γ l) : ∃ l2, Val n S γ l2 ∧ l2 ≠ Pl n ∧ mu l < mu l2 := by
  classical
  have h2 := hC.two_le
  have hadjl : ∀ a b, E2 l a b → (G1 n S γ).Adj a b := by
    intro a b h
    rcases h with h | h
    · exact Cons2.rel hl.ch h
    · exact (Cons2.rel hl.ch h).symm
  have hwhole := whole hC hl
  set A' : Finset (Fin (n + 1)) := S.filter (fun u => ∃ v, IsEnd n S v ∧ γ v = u ∧ E2 l v u)
    with hA'
  have hA'S : ∀ u ∈ A', u ∈ S := fun u hu => (Finset.mem_filter.mp hu).1
  have hA'P : ∀ u ∈ A', ∀ w, E2 l w u → ¬ (w.val + 1 = u.val ∨ u.val + 1 = w.val) := by
    intro u hu w hw hc
    obtain ⟨v, hv, rfl, hev⟩ := (Finset.mem_filter.mp hu).2
    exact hng ⟨v, w, hv, hev, hw, hc⟩
  have hmid : ∀ z : Fin (n + 1), z.val ≠ 0 → z.val ≠ n →
      ∃ p q, p ≠ q ∧ E2 l p z ∧ E2 l q z := by
    intro z hz0 hzn
    obtain ⟨p, hp⟩ := Cons2.pred_exists (hl.all z)
      (by rw [hl.hd]; intro h; apply hzn; rw [← Option.some.inj h]; rfl)
    obtain ⟨q, hq⟩ := Cons2.succ_exists (hl.all z)
      (by rw [hl.lst]; intro h; apply hz0; rw [← Option.some.inj h]; rfl)
    exact ⟨p, q, Cons2.two_dir hl.nd hp hq, Or.inl hp, Or.inr hq⟩
  -- a vertex of `S` that misses one of its path edges has a green edge
  have hSA : ∀ w ∈ S, ∀ v : Fin (n + 1), (v.val + 1 = w.val ∨ w.val + 1 = v.val) →
      ¬ E2 l v w → w ∈ A' := by
    intro w hw v hvw hnot
    have hw0 := hC.hS0 w hw
    obtain ⟨p, q, hpq, hp, hq⟩ := hmid w (by omega) (by omega)
    have hgreen : ∀ x, E2 l x w → ¬ (x.val + 1 = w.val ∨ w.val + 1 = x.val) → w ∈ A' := by
      intro x hx hnc
      rcases G1_green (hadjl x w hx) hnc with ⟨hxE, hwx⟩ | ⟨hwE, _⟩
      · exact Finset.mem_filter.mpr ⟨hw, x, hxE, hwx.symm, hx⟩
      · exact absurd hw hwE.1
    by_contra hwA
    have hp' : p.val + 1 = w.val ∨ w.val + 1 = p.val := by
      by_contra h; exact hwA (hgreen p hp h)
    have hq' : q.val + 1 = w.val ∨ w.val + 1 = q.val := by
      by_contra h; exact hwA (hgreen q hq h)
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have : v.val = p.val ∨ v.val = q.val := by omega
    rcases this with h | h
    · exact hnot (by rw [Fin.ext h]; exact hp)
    · exact hnot (by rw [Fin.ext h]; exact hq)
  -- a segment end that uses its green edge is next to a vertex of `A'`
  have hL3 : ∀ v, IsEnd n S v → v.val ≠ n → E2 l v (γ v) →
      ∃ w ∈ A', (v.val + 1 = w.val ∨ w.val + 1 = v.val) := by
    intro v hv hvn hev
    obtain ⟨g1, g2, g3⟩ := hC.hγ v hv
    have hv0 := hv.ne0
    have hvlt : v.val < n := by have := v.isLt; omega
    by_contra hcon
    have hcon' : ∀ w ∈ A', ¬ (v.val + 1 = w.val ∨ w.val + 1 = v.val) :=
      fun w hw hc => hcon ⟨w, hw, hc⟩
    have hnbr : ∀ x : Fin (n + 1), (x.val + 1 = v.val ∨ v.val + 1 = x.val) → E2 l x v := by
      intro x hx
      by_cases hxS : x ∈ S
      · by_contra hnot
        exact hcon' x (hSA x hxS v hx.symm (fun h => hnot h.symm)) hx.symm
      · rcases hx with h | h
        · exact hwhole x v hxS hv.1 h
        · exact (hwhole v x hv.1 hxS h).symm
    have e1 : (vx n (v.val - 1)).val = v.val - 1 := vx_val (by omega)
    have e2 : (vx n (v.val + 1)).val = v.val + 1 := vx_val (by omega)
    have hm := hnbr (vx n (v.val - 1)) (Or.inl (by rw [e1]; omega))
    have hp := hnbr (vx n (v.val + 1)) (Or.inr (by rw [e2]))
    rcases E2.three hl.nd hm hp hev.symm with h | h | h
    · have := congrArg Fin.val h
      rw [e1, e2] at this
      omega
    · have := congrArg Fin.val h
      rw [e1] at this
      omega
    · have := congrArg Fin.val h
      rw [e2] at this
      omega
  -- a vertex next to a vertex of `A'` uses its green edge
  have hL4 : ∀ z a : Fin (n + 1), z ∉ S → z.val ≠ 0 → z.val ≠ n → a ∈ A' →
      (a.val + 1 = z.val ∨ z.val + 1 = a.val) → IsEnd n S z ∧ E2 l z (γ z) := by
    intro z a hzS hz0 hzn ha hc
    obtain ⟨p, q, hpq, hp, hq⟩ := hmid z hz0 hzn
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hzE : IsEnd n S z := by
      by_contra hnE
      have hcons : ∀ x, E2 l x z → (x.val + 1 = z.val ∨ z.val + 1 = x.val) := by
        intro x hx
        by_contra hnc
        rcases G1_green (hadjl x z hx) hnc with ⟨hxE, hzx⟩ | ⟨hE, _⟩
        · exact hzS (hzx ▸ (hC.hγ x hxE).1)
        · exact hnE hE
      have hp1 := hcons p hp
      have hq1 := hcons q hq
      have : a.val = p.val ∨ a.val = q.val := by omega
      rcases this with h | h
      · exact hA'P a ha z (by rw [Fin.ext h]; exact hp.symm) hc.symm
      · exact hA'P a ha z (by rw [Fin.ext h]; exact hq.symm) hc.symm
    refine ⟨hzE, ?_⟩
    have hza : ¬ E2 l z a := fun h => hA'P a ha z h hc.symm
    have hnb : ∀ x, E2 l x z → x = γ z ∨
        ((x.val + 1 = z.val ∨ z.val + 1 = x.val) ∧ x.val ≠ a.val) := by
      intro x hx
      have hxa : x.val ≠ a.val := fun h => hza (by rw [← Fin.ext h]; exact hx.symm)
      rcases (adj_end hC hzE x).mp (hadjl z x hx.symm) with h | h | h
      · exact Or.inr ⟨Or.inl h, hxa⟩
      · exact Or.inr ⟨Or.inr h, hxa⟩
      · exact Or.inl h
    by_contra hnot
    have hp' := (hnb p hp).resolve_left (fun h => hnot (by rw [← h]; exact hp.symm))
    have hq' := (hnb q hq).resolve_left (fun h => hnot (by rw [← h]; exact hq.symm))
    omega
  -- `A'` is not empty
  have hA'ne : A'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    apply no_green_eq_Pl hl
    intro a b hab
    by_contra hnc
    rcases G1_green (Cons2.rel hl.ch hab) hnc with ⟨haE, hb⟩ | ⟨hbE, ha⟩
    · have : b ∈ A' := Finset.mem_filter.mpr ⟨hb ▸ (hC.hγ a haE).1, a, haE, hb.symm, Or.inl hab⟩
      rw [hemp] at this
      simp at this
    · have : a ∈ A' := Finset.mem_filter.mpr ⟨ha ▸ (hC.hγ b hbE).1, b, hbE, ha.symm, Or.inr hab⟩
      rw [hemp] at this
      simp at this
  set u0 : Fin (n + 1) := A'.min' hA'ne with hu0def
  have hu0 : u0 ∈ A' := Finset.min'_mem A' hA'ne
  have hu0S : u0 ∈ S := hA'S u0 hu0
  have hu0b := hC.hS0 u0 hu0S
  have hmin : ∀ a ∈ A', u0.val ≤ a.val := fun a ha => Fin.le_def.mp (Finset.min'_le A' a ha)
  -- the graph `P ∪ l` without the path edge below `u0`
  set H2 : SimpleGraph (Fin (n + 1)) :=
    SimpleGraph.fromRel (fun a b => Cons2 l a b ∨ (a.val + 1 = b.val ∧ b ≠ u0)) with hH2def
  have hH2 : ∀ a b, H2.Adj a b ↔ a ≠ b ∧
      (E2 l a b ∨ (a.val + 1 = b.val ∧ b ≠ u0) ∨ (b.val + 1 = a.val ∧ a ≠ u0)) := by
    intro a b
    rw [hH2def, SimpleGraph.fromRel_adj]
    unfold E2
    tauto
  have hH2G : ∀ a b, H2.Adj a b → (G1 n S γ).Adj a b := by
    intro a b h
    rw [hH2] at h
    rcases h with ⟨_, h | h | h⟩
    · exact hadjl a b h
    · exact G1_of_consec h.1
    · exact (G1_of_consec h.1).symm
  have hH2l : l.IsChain H2.Adj := by
    refine chain_of_cons2 l (fun a b hab => ?_)
    rw [hH2]
    exact ⟨(Cons2.rel hl.ch hab).ne, Or.inl (Or.inl hab)⟩
  -- odd degree at the ends of the pieces (except the one below `u0`)
  have hodd : ∀ z a : Fin (n + 1), z ∉ S → z.val ≠ 0 → z.val ≠ n → a ∈ A' →
      (a.val + 1 = z.val ∨ z.val + 1 = a.val) → z.val + 1 ≠ u0.val → Odd (H2.degree z) := by
    intro z a hzS hz0 hzn ha hc hzu
    obtain ⟨hzE, hgz⟩ := hL4 z a hzS hz0 hzn ha hc
    obtain ⟨g1, g2, g3⟩ := hC.hγ z hzE
    have hzlt : z.val < n := by have := z.isLt; omega
    have e1 : (vx n (z.val - 1)).val = z.val - 1 := vx_val (by omega)
    have e2 : (vx n (z.val + 1)).val = z.val + 1 := vx_val (by omega)
    have hset : H2.neighborFinset z = {vx n (z.val - 1), vx n (z.val + 1), γ z} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hH2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h | h | h⟩
        · rcases (adj_end hC hzE x).mp (hadjl z x h) with h1 | h1 | h1
          · exact Or.inl (vx_eq' (by omega)).symm
          · exact Or.inr (Or.inl (vx_eq' h1.symm).symm)
          · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl (vx_eq' h.1.symm).symm)
        · exact Or.inl (vx_eq' (by omega)).symm
      · rintro (h | h | h)
        · have hxv : x.val = z.val - 1 := by rw [h, e1]
          refine ⟨fun e => by rw [← e] at hxv; omega, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
          exact fun e => hzS (e ▸ hu0S)
        · have hxv : x.val = z.val + 1 := by rw [h, e2]
          refine ⟨fun e => by rw [← e] at hxv; omega, Or.inr (Or.inl ⟨hxv.symm, ?_⟩)⟩
          exact fun e => hzu (by rw [← e, hxv])
        · refine ⟨fun e => hzS (by rw [e, h]; exact g1), Or.inl (by rw [h]; exact hgz)⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
    have : ({vx n (z.val - 1), vx n (z.val + 1), γ z} : Finset (Fin (n + 1))).card = 3 := by
      rw [Finset.card_eq_three]
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · intro h
        have := congrArg Fin.val h
        rw [e1, e2] at this
        omega
      · intro h
        have := congrArg Fin.val h
        rw [e1] at this
        omega
      · intro h
        have := congrArg Fin.val h
        rw [e2] at this
        omega
    rw [this]
    decide
  -- the parity lemma in `H2`
  set W2 : Finset (Fin (n + 1)) := Finset.univ.filter (fun v => v ≠ 0 ∧
    ((v = Fin.last n ∧ Even (H2.degree v)) ∨ (v ≠ Fin.last n ∧ Odd (H2.degree v)))) with hW
  have hl0 : Fin.last n ≠ (0 : Fin (n + 1)) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    omega
  have hneW : ∃ w ∈ W2, w ≠ 0 := by
    obtain ⟨p, q, hpq, hp, hq⟩ := hmid u0 (by omega) (by omega)
    have hgr : ∀ x, E2 l x u0 → IsEnd n S x ∧ γ x = u0 := by
      intro x hx
      rcases G1_green (hadjl x u0 hx) (hA'P u0 hu0 x hx) with ⟨hxE, h⟩ | ⟨hE, _⟩
      · exact ⟨hxE, h.symm⟩
      · exact absurd hu0S hE.1
    have : ∃ x, E2 l x u0 ∧ x.val ≠ n := by
      by_cases hpn : p.val = n
      · exact ⟨q, hq, fun hqn => hpq (Fin.ext (by omega))⟩
      · exact ⟨p, hp, hpn⟩
    obtain ⟨x, hx, hxn⟩ := this
    obtain ⟨hxE, hγx⟩ := hgr x hx
    obtain ⟨w, hw, hcw⟩ := hL3 x hxE hxn (by rw [hγx]; exact hx)
    have hγ' := hC.hγ x hxE
    rw [hγx] at hγ'
    have hoddx := hodd x w hxE.1 hxE.ne0 hxn hw hcw.symm hγ'.2.2
    have hx0 : x ≠ 0 := fun e => hxE.ne0 (by rw [e]; rfl)
    have hxl : x ≠ Fin.last n := fun e => hxn (by rw [e]; rfl)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, Or.inr ⟨hxl, hoddx⟩⟩, hx0⟩
  have hE := even_card_paths H2 0 W2 (Fin.last n)
    (fun v hv0 hvt => by
      rw [hW, Finset.mem_filter]
      exact ⟨fun h => (h.2.2.resolve_left (fun h' => hvt h'.1)).2,
        fun h => ⟨Finset.mem_univ _, hv0, Or.inr ⟨hvt, h⟩⟩⟩)
    ⟨fun h => by
        rw [hW, Finset.mem_filter] at h
        exact (h.2.2.resolve_right (fun h' => h'.1 rfl)).2,
      fun h => by
        rw [hW, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hl0, Or.inl ⟨rfl, h⟩⟩⟩ hneW
  have hlP : l ∈ (Pset H2 0 W2).filter (fun m => m.head? = some (Fin.last n)) := by
    rw [Finset.mem_filter, mem_Pset]
    exact ⟨⟨hl.nd, hH2l, hl.lst, fun w _ => hl.all w⟩, hl.hd⟩
  have hcard : 1 < ((Pset H2 0 W2).filter (fun m => m.head? = some (Fin.last n))).card := by
    have hpos := Finset.card_pos.mpr ⟨_, hlP⟩
    rcases hE with ⟨c, hc⟩
    omega
  obtain ⟨l2, hl2, hne2⟩ := Finset.exists_mem_ne hcard l
  rw [Finset.mem_filter, mem_Pset] at hl2
  obtain ⟨⟨hnd2, hch2, hlast2, hW2l⟩, hhead2⟩ := hl2
  have hnothead : ∀ x : Fin (n + 1), x.val ≠ n → l2.head? ≠ some x := by
    intro x hx h
    apply hx
    rw [hhead2] at h
    rw [← Option.some.inj h]
    rfl
  -- below `u0` the graph `H2` is the path
  have hlow : ∀ i x : Fin (n + 1), i.val + 1 < u0.val → H2.Adj i x →
      (x.val + 1 = i.val ∨ i.val + 1 = x.val) := by
    intro i x hi hadj
    rw [hH2] at hadj
    rcases hadj with ⟨_, h | h | h⟩
    · by_contra hnc
      rcases G1_green (hadjl i x h) (fun h' => hnc h'.symm) with ⟨hiE, hx⟩ | ⟨hxE, hi'⟩
      · obtain ⟨w, hw, hcw⟩ := hL3 i hiE (by omega) (by rw [← hx]; exact h)
        have := hmin w hw
        omega
      · have : i ∈ A' := Finset.mem_filter.mpr ⟨hi' ▸ (hC.hγ x hxE).1, x, hxE, hi'.symm, h.symm⟩
        have := hmin i this
        omega
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hCl : ∀ j, j + 2 < u0.val → ¬ Cons2 l2 (vx n j) (vx n (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _ h
      exact Cons2.not_last hnd2 h (by rw [hlast2, vx_zero])
    | succ j ih =>
      intro hj h
      have hj1 : (vx n (j + 1)).val = j + 1 := vx_val (by omega)
      obtain ⟨p, hp⟩ := Cons2.pred_exists h.mem.1 (hnothead _ (by rw [hj1]; omega))
      rcases hlow (vx n (j + 1)) p (by rw [hj1]; omega) (Cons2.rel hch2 hp).symm with h1 | h1
      · have hpj : p = vx n j := (vx_eq' (by rw [hj1] at h1; omega)).symm
        rw [hpj] at hp
        exact ih (by omega) hp
      · exact Cons2.two_dir hnd2 hp h (vx_eq' (by rw [hj1] at h1; omega)).symm
  have hM : ∀ i, i < u0.val → vx n i ∈ l2 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [vx_zero]
      exact List.mem_of_getLast? hlast2
    | succ i ih =>
      intro hi
      have hin := ih (by omega)
      have hiv : (vx n i).val = i := vx_val (by omega)
      obtain ⟨p, hp⟩ := Cons2.pred_exists hin (hnothead _ (by rw [hiv]; omega))
      rcases hlow (vx n i) p (by rw [hiv]; omega) (Cons2.rel hch2 hp).symm with h1 | h1
      · rw [hiv] at h1
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨p.val, h1.symm⟩
        have hpk : p = vx n k := (vx_eq' (by omega)).symm
        rw [hpk] at hp
        exact absurd hp (hCl k (by omega))
      · rw [hiv] at h1
        rw [vx_eq' h1.symm]
        exact hp.mem.1
  -- forcing for `l2`
  have hf := forcing_fin A' (fun a ha => hC.hS0 a (hA'S a ha))
    (fun a ha b hb => hC.hSS a (hA'S a ha) b (hA'S b hb)) H2.Adj
    (fun x y hadj hxy => G1_noSS hC x y (hH2G x y hadj) ⟨hA'S x hxy.1, hA'S y hxy.2⟩)
    (by
      intro x y hadj hx hy
      rw [hH2] at hadj
      rcases hadj with ⟨_, h | h | h⟩
      · by_contra hnc
        rcases G1_green (hadjl x y h) hnc with ⟨hxE, hyx⟩ | ⟨hyE, hxy⟩
        · exact hy (Finset.mem_filter.mpr ⟨hyx ▸ (hC.hγ x hxE).1, x, hxE, hyx.symm, h⟩)
        · exact hx (Finset.mem_filter.mpr ⟨hxy ▸ (hC.hγ y hyE).1, y, hyE, hxy.symm, h.symm⟩)
      · exact Or.inl h.1
      · exact Or.inr h.1)
    l2 hnd2 hch2 hhead2 hlast2
    (by
      intro z hzA hz
      by_cases hz0 : z.val = 0
      · have : z = 0 := Fin.ext hz0
        rw [this]
        exact List.mem_of_getLast? hlast2
      by_cases hzn : z.val = n
      · have : z = Fin.last n := Fin.ext hzn
        rw [this]
        cases l2 with
        | nil => simp at hhead2
        | cons x r =>
          simp at hhead2
          simp [hhead2]
      obtain ⟨a, ha, hc⟩ : ∃ a ∈ A', a.val + 1 = z.val ∨ z.val + 1 = a.val := by
        rcases hz with h | h | h
        · exact absurd h hz0
        · exact absurd h hzn
        · exact h
      by_cases hlt : z.val < u0.val
      · have := hM z.val hlt
        rwa [vx_eq] at this
      · have hzu : z.val ≠ u0.val := fun h => hzA (by rw [Fin.ext h]; exact hu0)
        have hzS : z ∉ S := by
          intro hzS
          rcases hc with h | h
          · exact hC.hSS a (hA'S a ha) z hzS h
          · exact hC.hSS z hzS a (hA'S a ha) h
        apply hW2l
        rw [hW, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun e => hz0 (by rw [e]; rfl),
          Or.inr ⟨fun e => hzn (by rw [e]; rfl), hodd z a hzS hz0 hzn ha hc (by omega)⟩⟩)
  obtain ⟨hall2, hwhole2⟩ := hf
  have hval2 : Val n S γ l2 := ⟨hnd2, hch2.imp (fun {a b} h => hH2G a b h), hhead2, hlast2, hall2⟩
  refine ⟨l2, hval2, ?_, ?_⟩
  · intro heq
    have ea : (vx n (u0.val - 1)).val = u0.val - 1 := vx_val (by omega)
    have hpl := consec_Pl n (vx n (u0.val - 1)) u0 (by rw [ea]; omega)
    rw [← heq] at hpl
    have hadj : H2.Adj (vx n (u0.val - 1)) u0 := by
      rcases hpl with h | h
      · exact Cons2.rel hch2 h
      · exact (Cons2.rel hch2 h).symm
    rw [hH2] at hadj
    rcases hadj with ⟨_, h | h | h⟩
    · exact hA'P u0 hu0 _ h (Or.inl (by rw [ea]; omega))
    · exact h.2 rfl
    · rw [ea] at h
      omega
  · have hex : ∃ a b, Cons2 l2 a b ∧ ¬ E2 l a b := by
      by_contra hno
      push Not at hno
      exact hne2 (path_unique_list l l2 hl.nd hnd2 (chain_of_cons2 l2 hno)
        (by rw [hhead2, hl.hd]) (by rw [hl.len, hval2.len]))
    obtain ⟨a, b, hab, hnab⟩ := hex
    have hadj := Cons2.rel hch2 hab
    rw [hH2] at hadj
    simp only [mu]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hin := Finset.mem_range.mp hi.1
      have hv1 : (vx n i).val = i := vx_val (by omega)
      have hv2 : (vx n (i + 1)).val = i + 1 := vx_val (by omega)
      refine hwhole2 _ _ ?_ ?_ (by rw [hv1, hv2])
      · intro hA
        exact hA'P _ hA _ hi.2.symm (Or.inr (by rw [hv1, hv2]))
      · intro hA
        exact hA'P _ hA _ hi.2 (Or.inl (by rw [hv1, hv2]))
    · rcases hadj with ⟨_, h | h | h⟩
      · exact absurd h hnab
      · intro hsub
        have hi : a.val ∈ (Finset.range n).filter
            (fun i => E2 l2 (vx n i) (vx n (i + 1))) := by
          rw [Finset.mem_filter, vx_eq, vx_eq' h.1.symm]
          exact ⟨Finset.mem_range.mpr (by have := b.isLt; omega), Or.inl hab⟩
        have := hsub hi
        rw [Finset.mem_filter, vx_eq, vx_eq' h.1.symm] at this
        exact hnab this.2
      · intro hsub
        have hi : b.val ∈ (Finset.range n).filter
            (fun i => E2 l2 (vx n i) (vx n (i + 1))) := by
          rw [Finset.mem_filter, vx_eq, vx_eq' h.1.symm]
          exact ⟨Finset.mem_range.mpr (by have := a.isLt; omega), Or.inr hab⟩
        have := hsub hi
        rw [Finset.mem_filter, vx_eq, vx_eq' h.1.symm] at this
        exact hnab this.2.symm

theorem mu_le (l : List (Fin (n + 1))) : mu l ≤ n := by
  classical
  simp only [mu]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **The path form of Lemma 2.5 of Li and Liu.** -/
theorem gainLemma : GainLemma := by
  intro n S γ hC
  obtain ⟨l, hne, hlval⟩ := second_path hC
  have key : ∀ k (l : List (Fin (n + 1))), Val n S γ l → l ≠ Pl n → n - mu l ≤ k →
      ∃ l', Val n S γ l' ∧ Gain n S γ l' := by
    intro k
    induction k with
    | zero =>
      intro l hl hne hk
      by_cases hg : Gain n S γ l
      · exact ⟨l, hl, hg⟩
      · obtain ⟨l2, _, _, hlt⟩ := improve hC hl hne hg
        have := mu_le l2
        omega
    | succ k ih =>
      intro l hl hne hk
      by_cases hg : Gain n S γ l
      · exact ⟨l, hl, hg⟩
      · obtain ⟨l2, hl2, hne2, hlt⟩ := improve hC hl hne hg
        exact ih l2 hl2 hne2 (by have := mu_le l2; omega)
  obtain ⟨l', hl', v, w, hv, h1, h2, h3⟩ := key (n - mu l) l hlval hne le_rfl
  exact ⟨l', hl'.nd, hl'.ch, hl'.hd, hl'.lst, hl'.all, v, w, hv, h1, h2, h3⟩

end Gain2

end OMA.T2

namespace OMA.T2

open OMA.Lollipop

section ListLemmas3

variable {α : Type}

theorem Cons2.cons_of {m : List α} {a b : α} (x : α) (h : Cons2 m a b) : Cons2 (x :: m) a b := by
  cases m with
  | nil => exact h.elim
  | cons y r => exact Or.inr h

theorem Cons2.append_right : ∀ {m : List α} {a b : α} (k : List α), Cons2 m a b →
    Cons2 (m ++ k) a b
  | [], _, _, _, h => h.elim
  | [_], _, _, _, h => h.elim
  | x :: y :: r, a, b, k, h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Cons2.append_right (m := y :: r) k h)

theorem Cons2.of_append_singleton : ∀ {m : List α} {y a b : α}, Cons2 (m ++ [y]) a b → b ≠ y →
    Cons2 m a b
  | [], _, _, _, h, _ => h.elim
  | [c], y, a, b, h, hb => by
    rcases h with ⟨_, h2⟩ | h
    · exact absurd h2.symm hb
    · exact h.elim
  | c :: d :: m', y, a, b, h, hb => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Cons2.of_append_singleton (m := d :: m') h hb)

theorem Cons2.of_cons {m : List α} {x a b : α} (h : Cons2 (x :: m) a b) (ha : a ≠ x) :
    Cons2 m a b := by
  cases m with
  | nil => exact h.elim
  | cons y r =>
    rcases h with ⟨h1, _⟩ | h
    · exact absurd h1.symm ha
    · exact h

end ListLemmas3

section TransU

variable {n : ℕ} (S : Finset (Fin (n + 1))) (γ : Fin (n + 1) → Fin (n + 1))
variable {V : Type} (G : SimpleGraph V) (f : Fin (n + 1) → V) (ω : Fin (n + 1) → V)

/-- As `TData`, but the positions `0` and `n` are dummies: nothing is asked of `f 0` and `f n`. -/
structure TDataU : Prop where
  finj : ∀ i j : Fin (n + 1), 0 < i.val → i.val < n → 0 < j.val → j.val < n → f i = f j → i = j
  fadj : ∀ i j : Fin (n + 1), i.val + 1 = j.val → 0 < i.val → j.val < n → G.Adj (f i) (f j)
  ωout : ∀ v, IsEnd n S v → ∀ i, f i ≠ ω v
  ωadj1 : ∀ v, IsEnd n S v → G.Adj (f v) (ω v)
  ωadj2 : ∀ v, IsEnd n S v → G.Adj (ω v) (f (γ v))
  ωrep : ∀ v v', IsEnd n S v → IsEnd n S v' → ω v = ω v' → γ v = γ v'

variable {S γ G f ω} {l : List (Fin (n + 1))}

theorem fT_ne_ωU (hD : TDataU S γ G f ω) {v : Fin (n + 1)} (hv : IsEnd n S v)
    (hnd : ¬ Dbl S γ ω l (γ v)) (x : Fin (n + 1)) : fT S γ f ω l x ≠ ω v := by
  by_cases h : Dbl S γ ω l x
  · rw [fT, dif_pos h]
    intro heq
    obtain ⟨v', _, _, _, h3, _, h5, _, _⟩ := Classical.choose_spec h
    have := hD.ωrep _ _ h3 hv heq
    rw [h5] at this
    exact hnd (this ▸ h)
  · rw [fT_of_not h]
    exact hD.ωout v hv x

theorem fT_injU (hD : TDataU S γ G f ω) {x y : Fin (n + 1)} (hx0 : 0 < x.val ∧ x.val < n)
    (hy0 : 0 < y.val ∧ y.val < n) (h : fT S γ f ω l x = fT S γ f ω l y) : x = y := by
  by_cases hx : Dbl S γ ω l x <;> by_cases hy : Dbl S γ ω l y
  · rw [fT, dif_pos hx, fT, dif_pos hy] at h
    obtain ⟨_, _, _, _, h3, _, h5, _, _⟩ := Classical.choose_spec hx
    obtain ⟨_, _, _, _, h3', _, h5', _, _⟩ := Classical.choose_spec hy
    have := hD.ωrep _ _ h3 h3' h
    rw [h5, h5'] at this
    exact this
  · rw [fT, dif_pos hx, fT_of_not hy] at h
    obtain ⟨_, _, _, _, h3, _, _, _, _⟩ := Classical.choose_spec hx
    exact absurd h.symm (hD.ωout _ h3 y)
  · rw [fT_of_not hx, fT, dif_pos hy] at h
    obtain ⟨_, _, _, _, h3, _, _, _, _⟩ := Classical.choose_spec hy
    exact absurd h (hD.ωout _ h3 x)
  · rw [fT_of_not hx, fT_of_not hy] at h
    exact hD.finj x y hx0.1 hx0.2 hy0.1 hy0.2 h

theorem link_greenU (hC : Cert n S γ) (hD : TDataU S γ G f ω) (hnd : l.Nodup)
    {a b : Fin (n + 1)} (hab : E2 l a b) (ha : IsEnd n S a) (hb : b = γ a) :
    fT S γ f ω l a = f a ∧
    ((Dbl S γ ω l b ∧ G.Adj (f a) (fT S γ f ω l b)) ∨
     (¬ Dbl S γ ω l b ∧ fT S γ f ω l b = f b ∧ G.Adj (f a) (ω a) ∧ G.Adj (ω a) (f b))) := by
  have hna : ¬ Dbl S γ ω l a := fun h => ha.1 (h.inS hC)
  refine ⟨fT_of_not hna, ?_⟩
  by_cases hdb : Dbl S γ ω l b
  · left
    refine ⟨hdb, ?_⟩
    rw [fT, dif_pos hdb, ← (hdb.nbr hnd hab).2.2]
    exact hD.ωadj1 a ha
  · right
    exact ⟨hdb, fT_of_not hdb, hD.ωadj1 a ha, hb ▸ hD.ωadj2 a ha⟩

theorem linkU (hC : Cert n S γ) (hD : TDataU S γ G f ω) (hnd : l.Nodup)
    {a b : Fin (n + 1)} (hab : Cons2 l a b) (hadj : (G1 n S γ).Adj a b)
    (ha0 : 0 < a.val ∧ a.val < n) (hb0 : 0 < b.val ∧ b.val < n) :
    (ins S γ ω l a b = [] ∧ G.Adj (fT S γ f ω l a) (fT S γ f ω l b)) ∨
    (∃ o, ins S γ ω l a b = [o] ∧ G.Adj (fT S γ f ω l a) o ∧ G.Adj o (fT S γ f ω l b)) := by
  rw [G1, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, hrel⟩ := hadj
  have hcons : (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
      (ins S γ ω l a b = [] ∧ G.Adj (fT S γ f ω l a) (fT S γ f ω l b)) := by
    intro hc
    have hna : ¬ Dbl S γ ω l a := by
      intro h
      have := h.nbr hnd (Or.inr hab : E2 l b a)
      have := hC.hγ b this.1
      rw [‹IsEnd n S b ∧ γ b = a ∧ _›.2.1] at this
      omega
    have hnb : ¬ Dbl S γ ω l b := by
      intro h
      have := h.nbr hnd (Or.inl hab : E2 l a b)
      have := hC.hγ a this.1
      rw [‹IsEnd n S a ∧ γ a = b ∧ _›.2.1] at this
      omega
    have h1 : ¬ (IsEnd n S a ∧ b = γ a ∧ ¬ Dbl S γ ω l b) := by
      rintro ⟨h, rfl, _⟩
      have := hC.hγ a h
      omega
    have h2 : ¬ (IsEnd n S b ∧ a = γ b ∧ ¬ Dbl S γ ω l a) := by
      rintro ⟨h, rfl, _⟩
      have := hC.hγ b h
      omega
    refine ⟨by rw [ins, if_neg h1, if_neg h2], ?_⟩
    rw [fT_of_not hna, fT_of_not hnb]
    rcases hc with hc | hc
    · exact hD.fadj a b hc ha0.1 hb0.2
    · exact (hD.fadj b a hc hb0.1 ha0.2).symm
  rcases hrel with (h | ⟨ha, hb⟩) | (h | ⟨hb, ha⟩)
  · exact Or.inl (hcons (Or.inl h))
  · obtain ⟨hfa, hcase⟩ := link_greenU hC hD hnd (Or.inl hab : E2 l a b) ha hb
    have hbE : ¬ IsEnd n S b := fun h => h.1 (hb ▸ (hC.hγ a ha).1)
    rcases hcase with ⟨hdb, hadj⟩ | ⟨hdb, hfb, h1, h2⟩
    · exact Or.inl ⟨ins_dbl1 hbE hdb, hfa ▸ hadj⟩
    · exact Or.inr ⟨ω a, ins_green1 ha hb hdb, hfa ▸ h1, hfb ▸ h2⟩
  · exact Or.inl (hcons (Or.inr h))
  · obtain ⟨hfb, hcase⟩ := link_greenU hC hD hnd (Or.inr hab : E2 l b a) hb ha
    have haE : ¬ IsEnd n S a := fun h => h.1 (ha ▸ (hC.hγ b hb).1)
    rcases hcase with ⟨hda, hadj⟩ | ⟨hda, hfa, h1, h2⟩
    · exact Or.inl ⟨ins_dbl2 haE hda, hfb ▸ hadj.symm⟩
    · exact Or.inr ⟨ω b, ins_green2 hC hb ha hda, hfa ▸ h2.symm, hfb ▸ h1.symm⟩

theorem T_chainU (hC : Cert n S γ) (hD : TDataU S γ G f ω) (hnd : l.Nodup) :
    ∀ m : List (Fin (n + 1)), m.IsChain (G1 n S γ).Adj → (∀ a b, Cons2 m a b → Cons2 l a b) →
      (∀ x ∈ m, 0 < x.val ∧ x.val < n) → (T S γ f ω l m).IsChain G.Adj
  | [], _, _, _ => List.IsChain.nil
  | [a], _, _, _ => List.IsChain.singleton _
  | a :: b :: r, hc, hsub, hm => by
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := T_chainU hC hD hnd (b :: r) hc' (fun x y h => hsub x y (Or.inr h))
      (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    obtain ⟨rest, hrest⟩ := T_head (S := S) (γ := γ) (f := f) (ω := ω) (l := l) b r
    have hT : T S γ f ω l (a :: b :: r)
        = fT S γ f ω l a :: (ins S γ ω l a b ++ T S γ f ω l (b :: r)) := rfl
    rw [hT]
    rw [hrest] at ih ⊢
    rcases linkU hC hD hnd (hsub a b (Or.inl ⟨rfl, rfl⟩)) hab (hm a List.mem_cons_self)
      (hm b (List.mem_cons_of_mem _ List.mem_cons_self)) with ⟨hi, hadj⟩ | ⟨o, hi, h1, h2⟩
    · rw [hi, List.nil_append]
      exact List.isChain_cons_cons.mpr ⟨hadj, ih⟩
    · rw [hi, List.singleton_append]
      exact List.isChain_cons_cons.mpr ⟨h1, List.isChain_cons_cons.mpr ⟨h2, ih⟩⟩

theorem T_nodupU (hC : Cert n S γ) (hD : TDataU S γ G f ω) :
    ∀ m : List (Fin (n + 1)), m.Nodup → (∀ a b, Cons2 m a b → Cons2 l a b) →
      (∀ x ∈ m, 0 < x.val ∧ x.val < n) → (T S γ f ω l m).Nodup
  | [], _, _, _ => List.nodup_nil
  | [a], _, _, _ => List.nodup_singleton _
  | a :: b :: r, hnd, hsub, hm => by
    have hnd' := (List.nodup_cons.mp hnd).2
    have ha : a ∉ b :: r := (List.nodup_cons.mp hnd).1
    have ih := T_nodupU hC hD (b :: r) hnd' (fun x y h => hsub x y (Or.inr h))
      (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    have hT : T S γ f ω l (a :: b :: r)
        = fT S γ f ω l a :: (ins S γ ω l a b ++ T S γ f ω l (b :: r)) := rfl
    rw [hT, List.nodup_cons, List.mem_append, List.nodup_append]
    have hab : Cons2 l a b := hsub a b (Or.inl ⟨rfl, rfl⟩)
    refine ⟨?_, ins_nodup a b, ih, ?_⟩
    · rintro (h | h)
      · obtain ⟨v, hv, hd, hyv, _⟩ := mem_ins h
        exact fT_ne_ωU hD hv hd a hyv
      · rcases T_mem hC (b :: r) _ h with ⟨x, hx, hyx⟩ | ⟨v, hv, hd, hyv, _⟩
        · exact ha (fT_injU hD (hm a List.mem_cons_self)
            (hm x (List.mem_cons_of_mem _ hx)) hyx ▸ hx)
        · exact fT_ne_ωU hD hv hd a hyv
    · intro y hy z hz hyz
      subst hyz
      obtain ⟨v0, hv0, hd0, hyv0, hcase⟩ := mem_ins hy
      rcases T_mem hC (b :: r) _ hz with ⟨x, hx, hyx⟩ | ⟨v, hv, hd, hyv, he⟩
      · exact fT_ne_ωU hD hv0 hd0 x (hyx.symm.trans hyv0)
      · have hγ : γ v0 = γ v := hD.ωrep _ _ hv0 hv (hyv0.symm.trans hyv)
        have hmem : v ∈ b :: r ∧ γ v ∈ b :: r := by
          rcases he with h | h
          · exact h.mem
          · exact h.mem.symm
        have hvne : v0 ≠ v := by
          rintro rfl
          rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha (h1 ▸ hmem.1)
          · exact ha (h2 ▸ hmem.2)
        have he0 : E2 l v0 (γ v0) := by
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2, h1]; exact Or.inl hab
          · rw [h2, h1]; exact Or.inr hab
        have he1 : E2 l v (γ v0) := by
          rw [hγ]
          exact he.imp (fun h => hsub _ _ (Or.inr h)) (fun h => hsub _ _ (Or.inr h))
        exact hd0 ⟨v0, v, hvne, he0, he1, hv0, hv, rfl, hγ.symm, hyv0.symm.trans hyv⟩

/-- **Translation with two dummy positions.** The positions `0` and `n` stand for nothing; the
positions `1 .. n-1` are the vertices of the path. -/
theorem translateU (hC : Cert n S γ) (hD : TDataU S γ G f ω) (hl : Val n S γ l)
    (hgain : ∃ v, IsEnd n S v ∧ E2 l v (γ v) ∧ ¬ Dbl S γ ω l (γ v)) :
    ∃ m : List V, m.Nodup ∧ m.IsChain G.Adj ∧ m.head? = some (f (vx n (n - 1))) ∧
      m.getLast? = some (f (vx n 1)) ∧ n ≤ m.length := by
  obtain ⟨v, hv, hev, hnd0⟩ := hgain
  have h2 := hC.two_le
  -- decompose `l`
  obtain ⟨x, r, hlr⟩ : ∃ x r, l = x :: r := by
    cases hl' : l with
    | nil => have := hl.hd; rw [hl'] at this; simp at this
    | cons x r => exact ⟨x, r, rfl⟩
  have hx : x = Fin.last n := by
    have := hl.hd
    rw [hlr] at this
    simpa using this
  have hl0 : Fin.last n ≠ (0 : Fin (n + 1)) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    omega
  have hrlast : r.getLast? = some 0 := by
    have := hl.lst
    rw [hlr] at this
    cases r with
    | nil =>
      simp at this
      exact absurd (hx ▸ this) hl0
    | cons y r' => rwa [List.getLast?_cons_cons] at this
  obtain ⟨mid, hmid⟩ : ∃ mid, r = mid ++ [0] := by
    rcases List.eq_nil_or_concat r with h | ⟨mid, z, h⟩
    · rw [h] at hrlast
      simp at hrlast
    · rw [h] at hrlast
      simp at hrlast
      exact ⟨mid, by rw [h, hrlast, List.concat_eq_append]⟩
  have hl' : l = Fin.last n :: (mid ++ [0]) := by rw [hlr, hx, hmid]
  have hndl := hl.nd
  rw [hl'] at hndl
  have hlastnot : Fin.last n ∉ mid ++ [0] := (List.nodup_cons.mp hndl).1
  have hmidnd : (mid ++ [0]).Nodup := (List.nodup_cons.mp hndl).2
  have hmidnd' : mid.Nodup := (List.nodup_append.mp hmidnd).1
  have h0not : (0 : Fin (n + 1)) ∉ mid := by
    intro h
    exact (List.nodup_append.mp hmidnd).2.2 0 h 0 (List.mem_singleton_self 0) rfl
  have hmidrange : ∀ z ∈ mid, 0 < z.val ∧ z.val < n := by
    intro z hz
    refine ⟨?_, ?_⟩
    · by_contra h
      have hz0 : z.val = 0 := by omega
      have : z = 0 := Fin.ext hz0
      exact h0not (this ▸ hz)
    · by_contra h
      have hzn : z.val = n := by have := z.isLt; omega
      have : z = Fin.last n := Fin.ext hzn
      exact hlastnot (List.mem_append_left _ (this ▸ hz))
  have hsub : ∀ a b, Cons2 mid a b → Cons2 l a b := by
    intro a b h
    rw [hl']
    exact Cons2.cons_of _ (Cons2.append_right _ h)
  have hmidch : mid.IsChain (G1 n S γ).Adj :=
    chain_of_cons2 mid (fun a b h => Cons2.rel hl.ch (hsub a b h))
  have hlen := hl.len
  rw [hl'] at hlen
  simp at hlen
  -- the dummies are joined to their path neighbours only
  have hdum : ∀ i x : Fin (n + 1), (i.val = 0 ∨ i.val = n) → (G1 n S γ).Adj i x →
      (x.val + 1 = i.val ∨ i.val + 1 = x.val) := by
    intro i x hi hadj
    by_contra hnc
    rcases G1_green hadj (fun h => hnc h.symm) with ⟨h, _⟩ | ⟨hxE, hi'⟩
    · rcases hi with h0 | h0
      · exact h.ne0 h0
      · exact h.nen h0
    · have := hC.hS0 i (hi' ▸ (hC.hγ x hxE).1)
      omega
  obtain ⟨a, mid', hmid'⟩ : ∃ a mid', mid = a :: mid' := by
    cases mid with
    | nil => simp at hlen; omega
    | cons a mid' => exact ⟨a, mid', rfl⟩
  have ha : a = vx n (n - 1) := by
    have hc : Cons2 l (Fin.last n) a := by rw [hl', hmid']; exact Or.inl ⟨rfl, rfl⟩
    have := hdum (Fin.last n) a (Or.inr rfl) (Cons2.rel hl.ch hc)
    simp only [Fin.val_last] at this
    exact (vx_eq' (by have := a.isLt; omega)).symm
  obtain ⟨z, hz⟩ : ∃ z, mid.getLast? = some z := by
    rw [hmid']
    exact ⟨_, List.getLast?_cons⟩
  have hzv : z = vx n 1 := by
    obtain ⟨pre, hpre⟩ : ∃ pre, mid = pre ++ [z] := by
      rcases List.eq_nil_or_concat mid with h | ⟨pre, w, h⟩
      · rw [h] at hz; simp at hz
      · rw [h] at hz
        simp at hz
        exact ⟨pre, by rw [h, hz, List.concat_eq_append]⟩
    have hc : Cons2 l z 0 := by
      rw [hl', hpre]
      apply Cons2.cons_of
      have : ∀ (pre : List (Fin (n + 1))), Cons2 ((pre ++ [z]) ++ [0]) z 0 := by
        intro pre
        induction pre with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons c pre ih =>
          cases pre with
          | nil => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          | cons d pre' => exact Or.inr ih
      exact this pre
    have := hdum 0 z (Or.inl rfl) (Cons2.rel hl.ch hc).symm
    simp only [Fin.val_zero] at this
    exact (vx_eq' (by omega)).symm
  -- the two ends are not of type `Dbl`
  have hnda : ¬ Dbl S γ ω l a := by
    intro h
    have hc : E2 l (Fin.last n) a := Or.inl (by rw [hl', hmid']; exact Or.inl ⟨rfl, rfl⟩)
    exact (h.nbr hl.nd hc).1.nen rfl
  have hndz : ¬ Dbl S γ ω l z := by
    intro h
    have hc : Cons2 l z 0 := by
      have hz0 : (0 : Fin (n + 1)) ∈ l := hl.all 0
      obtain ⟨q, hq⟩ := Cons2.succ_exists (hl.all z) (by
        rw [hl.lst]
        intro e
        have := (hmidrange z (List.mem_of_getLast? hz)).1
        rw [← Option.some.inj e] at this
        simp at this)
      have hqd : q = 0 := by
        by_contra hq0
        have hq1 : Cons2 (mid ++ [0]) z q := by
          rw [hl'] at hq
          exact Cons2.of_cons hq (fun e => hlastnot (List.mem_append_left _
            (e ▸ List.mem_of_getLast? hz)))
        have hq2 := Cons2.of_append_singleton hq1 hq0
        exact Cons2.not_last hmidnd' hq2 hz
      rw [← hqd]
      exact hq
    exact (h.nbr hl.nd (Or.inr hc : E2 l 0 z)).1.ne0 rfl
  refine ⟨T S γ f ω l mid, T_nodupU hC hD mid hmidnd' hsub hmidrange,
    T_chainU hC hD hl.nd mid hmidch hsub hmidrange, ?_, ?_, ?_⟩
  · obtain ⟨rest, hrest⟩ := T_head (S := S) (γ := γ) (f := f) (ω := ω) (l := l) a mid'
    rw [hmid', hrest, List.head?_cons, fT_of_not hnda, ha]
  · rw [T_last mid z hz, fT_of_not hndz, hzv]
  · -- the green pair of the gain lies in `mid`
    have hvr : 0 < v.val ∧ v.val < n := ⟨Nat.pos_of_ne_zero hv.ne0, by
      have := v.isLt; have := hv.nen; omega⟩
    have hgr := hC.hS0 _ (hC.hγ v hv).1
    have hpair : ∀ p q : Fin (n + 1), Cons2 l p q → 0 < p.val → p.val < n → 0 < q.val →
        q.val < n → Cons2 mid p q := by
      intro p q h hp0 hpn hq0 hqn
      rw [hl'] at h
      have h1 := Cons2.of_cons h (fun e => by rw [e] at hpn; simp at hpn)
      exact Cons2.of_append_singleton h1 (fun e => by rw [e] at hq0; simp at hq0)
    have hgl : mid.length + 1 ≤ (T S γ f ω l mid).length := by
      rcases hev with h | h
      · exact T_len_gain mid _ _ (hpair _ _ h hvr.1 hvr.2 hgr.1 hgr.2)
          (by rw [ins_green1 hv rfl hnd0]; simp)
      · exact T_len_gain mid _ _ (hpair _ _ h hgr.1 hgr.2 hvr.1 hvr.2)
          (by rw [ins_green2 hC hv rfl hnd0]; simp)
    omega

end TransU

end OMA.T2

namespace OMA.T2

open OMA.Lollipop

section FinalU

variable {V : Type} [DecidableEq V]

/-- **Bridge with two dummy positions**: position `p` (for `1 ≤ p ≤ P.length + 1`) is the vertex
`P.getVert (p - 1)`; the set `S` may now contain `s` and `t`. -/
theorem bridgeU [Fintype V] (G : SimpleGraph V)
    (s t : V) (P : G.Walk s t) (hP : P.IsPath)
    (S : Finset V) (hSP : ∀ u ∈ S, u ∈ P.support)
    (hSind : ∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S)
    (rep gr : V → V)
    (hin : ∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
      P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S))
    (hgr : ∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
      P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
      gr (P.getVert j) ∉ P.support ∧ G.Adj (P.getVert j) (gr (P.getVert j)) ∧
        G.Adj (gr (P.getVert j)) (rep (gr (P.getVert j))) ∧ rep (gr (P.getVert j)) ∈ S ∧
        s(P.getVert j, rep (gr (P.getVert j))) ∉ P.edges) :
    ∃ (S' : Finset (Fin (P.length + 2 + 1)))
      (γ : Fin (P.length + 2 + 1) → Fin (P.length + 2 + 1))
      (f ω : Fin (P.length + 2 + 1) → V), Cert (P.length + 2) S' γ ∧ TDataU S' γ G f ω ∧
      f (vx (P.length + 2) 1) = s ∧ f (vx (P.length + 2) (P.length + 2 - 1)) = t := by
  classical
  set N := P.length + 2 with hN
  let f : Fin (N + 1) → V := fun p => P.getVert (p.val - 1)
  have hfdef : ∀ p : Fin (N + 1), f p = P.getVert (p.val - 1) := fun _ => rfl
  have hfsupp : ∀ p, f p ∈ P.support := fun p => P.getVert_mem_support _
  have hfinj : ∀ i j : Fin (N + 1), 0 < i.val → i.val < N → 0 < j.val → j.val < N →
      f i = f j → i = j := by
    intro i j hi0 hin hj0 hjn hij
    have := hP.getVert_injOn (show i.val - 1 ∈ {i | i ≤ P.length} by simp; omega)
      (show j.val - 1 ∈ {i | i ≤ P.length} by simp; omega) hij
    exact Fin.ext (by omega)
  have hfsurj : ∀ x ∈ P.support, ∃ j : Fin (N + 1), 0 < j.val ∧ j.val < N ∧ f j = x := by
    intro x hx
    obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨⟨i + 1, by omega⟩, by simp, by simp; omega, by simpa [hfdef] using hi⟩
  have hfedge : ∀ i j : Fin (N + 1), i.val + 1 = j.val → 0 < i.val → j.val < N →
      s(f i, f j) ∈ P.edges := by
    intro i j hij hi0 hjn
    have := getVert_edge P (i.val - 1) (by omega)
    have e : i.val - 1 + 1 = j.val - 1 := by omega
    rw [e] at this
    exact this
  let S' : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun p => 0 < p.val ∧ p.val < N ∧ f p ∈ S)
  have hS' : ∀ p, p ∈ S' ↔ (0 < p.val ∧ p.val < N ∧ f p ∈ S) := fun p => by simp [S']
  let γ : Fin (N + 1) → Fin (N + 1) := fun v =>
    if h : ∃ j : Fin (N + 1), 0 < j.val ∧ j.val < N ∧ f j = rep (gr (f v))
    then Classical.choose h else 0
  let ω : Fin (N + 1) → V := fun v => gr (f v)
  have hend : ∀ v, IsEnd N S' v → (0 < v.val ∧ v.val < N) ∧ gr (f v) ∉ P.support ∧
      G.Adj (f v) (gr (f v)) ∧ G.Adj (gr (f v)) (f (γ v)) ∧ f (γ v) = rep (gr (f v)) ∧
      γ v ∈ S' ∧ s(f v, f (γ v)) ∉ P.edges := by
    intro v hv
    obtain ⟨hvS, ⟨u, hu, hcu⟩, ⟨a, ha, hav⟩, ⟨b, hb, hvb⟩⟩ := hv
    have ha' := (hS' a).mp ha
    have hb' := (hS' b).mp hb
    have hu' := (hS' u).mp hu
    have hv0 : 0 < v.val ∧ v.val < N := ⟨by omega, by omega⟩
    have h1 : P.getVert (v.val - 1) ∉ S := fun h => hvS ((hS' v).mpr ⟨hv0.1, hv0.2, h⟩)
    have hnb : P.getVert (v.val - 1 - 1) ∈ S ∨ P.getVert (v.val - 1 + 1) ∈ S := by
      rcases hcu with h | h
      · left
        have e : v.val - 1 - 1 = u.val - 1 := by omega
        rw [e]
        exact hu'.2.2
      · right
        have e : v.val - 1 + 1 = u.val - 1 := by omega
        rw [e]
        exact hu'.2.2
    obtain ⟨g1, g2, g3, g4, g5⟩ := hgr (a.val - 1) (v.val - 1) (b.val - 1) (by omega) (by omega)
      (by omega) ha'.2.2 hb'.2.2 h1 hnb
    have hex : ∃ j : Fin (N + 1), 0 < j.val ∧ j.val < N ∧ f j = rep (gr (f v)) :=
      hfsurj _ (hSP _ g4)
    have hγd : γ v = Classical.choose hex := by simp only [γ, dif_pos hex]
    obtain ⟨c1, c2, c3⟩ := Classical.choose_spec hex
    rw [← hγd] at c1 c2 c3
    refine ⟨hv0, g1, g2, ?_, c3, (hS' _).mpr ⟨c1, c2, ?_⟩, ?_⟩
    · rw [c3]; exact g3
    · rw [c3]; exact g4
    · rw [c3]; exact g5
  refine ⟨S', γ, f, ω, ⟨?_, ?_, ?_, ?_⟩, ⟨hfinj, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    have := (hS' u).mp hu
    exact ⟨this.1, this.2.1⟩
  · intro a ha b hb hab
    have ha' := (hS' a).mp ha
    have hb' := (hS' b).mp hb
    exact hSind (f a) ha'.2.2 (f b) (hfedge a b hab ha'.1 hb'.2.1) hb'.2.2
  · obtain ⟨i, j, k, hij, hjk, hk, hi, hk', hj, hnb⟩ := hin
    refine ⟨⟨j + 1, by omega⟩, ?_, ?_, ⟨⟨i + 1, by omega⟩, (hS' _).mpr ⟨by simp, by simp; omega, ?_⟩,
      by simp; omega⟩, ⟨⟨k + 1, by omega⟩, (hS' _).mpr ⟨by simp, by simp; omega, ?_⟩, by simp; omega⟩⟩
    · intro h
      have := ((hS' _).mp h).2.2
      simp only [hfdef, Nat.add_sub_cancel] at this
      exact hj this
    · rcases hnb with h | h
      · refine ⟨⟨j, by omega⟩, (hS' _).mpr ⟨by simp; omega, by simp; omega, ?_⟩, Or.inl rfl⟩
        simpa [hfdef] using h
      · refine ⟨⟨j + 2, by omega⟩, (hS' _).mpr ⟨by simp, by simp; omega, ?_⟩, Or.inr rfl⟩
        simpa [hfdef] using h
    · simpa [hfdef] using hi
    · simpa [hfdef] using hk'
  · intro v hv
    obtain ⟨hv0, _, _, _, _, g5, g6⟩ := hend v hv
    have hg := (hS' _).mp g5
    refine ⟨g5, ?_, ?_⟩
    · intro h
      exact g6 (Sym2.eq_swap ▸ hfedge _ _ h hg.1 hv0.2)
    · intro h
      exact g6 (hfedge _ _ h hv0.1 hg.2.1)
  · intro i j hij hi0 hjn
    have := P.adj_getVert_succ (i := i.val - 1) (by omega)
    have e : i.val - 1 + 1 = j.val - 1 := by omega
    rw [e] at this
    exact this
  · intro v hv i h
    have hi := hfsupp i
    rw [h] at hi
    exact (hend v hv).2.1 hi
  · intro v hv
    exact (hend v hv).2.2.1
  · intro v hv
    exact (hend v hv).2.2.2.1
  · intro v v' hv hv' h
    have h1 := hend v hv
    have h2 := hend v' hv'
    have g1 := (hS' _).mp h1.2.2.2.2.2.1
    have g2 := (hS' _).mp h2.2.2.2.2.2.1
    apply hfinj _ _ g1.1 g1.2.1 g2.1 g2.2.1
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
    exact congrArg rep h
  · have : (vx N 1).val = 1 := vx_val (by omega)
    rw [hfdef, this]
    exact P.getVert_zero
  · have : (vx N (N - 1)).val = N - 1 := vx_val (by omega)
    rw [hfdef, this]
    have e : N - 1 - 1 = P.length := by omega
    rw [e]
    exact P.getVert_length

/-- **The inner-certificate theorem, general form (certificate of type U).** `P` an `s`-`t` path
of a finite graph `G`, `S` a set of vertices of `P` (`s` and `t` allowed), no two consecutive on
`P`. An INNER END is a vertex `P.getVert j` outside `S` that has a neighbour on `P` in `S` and
vertices of `S` on both sides (`P.getVert i`, `P.getVert k` in `S` with `i < j < k`). If there
is an inner end and every inner end `v` has a vertex `gr v` outside `P` adjacent to `v` and to
a vertex `rep (gr v)` of `S` that is not a neighbour of `v` on `P`, then `G` has a longer
`s`-`t` path. -/
theorem longer_path_of_inner_certificate' {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hP : P.IsPath)
    (S : Finset V) (hSP : ∀ u ∈ S, u ∈ P.support)
    (hSind : ∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S)
    (rep gr : V → V)
    (hin : ∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
      P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S))
    (hgr : ∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
      P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
      gr (P.getVert j) ∉ P.support ∧ G.Adj (P.getVert j) (gr (P.getVert j)) ∧
        G.Adj (gr (P.getVert j)) (rep (gr (P.getVert j))) ∧ rep (gr (P.getVert j)) ∈ S ∧
        s(P.getVert j, rep (gr (P.getVert j))) ∉ P.edges) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨S', γ, f, ω, hC, hD, hfs, hft⟩ := bridgeU G s t P hP S hSP hSind rep gr hin hgr
  obtain ⟨l, hnd, hch, hhead, hlast, hall, v, w, hv, hev, hew, hw⟩ := gainLemma _ S' γ hC
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := translateU hC hD ⟨hnd, hch, hhead, hlast, hall⟩
    ⟨v, hv, hev, not_dbl_of_gain hC hnd hew hw⟩
  exact longer_of_list G s t P.length m h1 h2 (hft ▸ h3) (hfs ▸ h4) h5

end FinalU

end OMA.T2

namespace OMA.T2

section Clean

variable {V : Type}

/-- **Detour.** A vertex outside a path that is adjacent to two consecutive vertices of the path
gives a longer path with the same ends (all its vertices are on the old path or the new one). -/
theorem detour_aux {G : SimpleGraph V} : ∀ {s t : V} (P : G.Walk s t), P.IsPath →
    ∀ a b o, s(a, b) ∈ P.edges → o ∉ P.support → G.Adj a o → G.Adj o b →
      ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length ∧ ∀ x ∈ Q.support, x ∈ P.support ∨ x = o := by
  intro s t P
  induction P with
  | nil =>
    intro _ a b o hab
    simp at hab
  | @cons u v w h p ih =>
    intro hP a b o hab ho hao hob
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hab
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at ho
    rcases hab with hab | hab
    · have key : G.Adj u o ∧ G.Adj o v := by
        rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact ⟨hao, hob⟩
        · rw [← h1, ← h2]
          exact ⟨hob.symm, hao.symm⟩
      refine ⟨SimpleGraph.Walk.cons key.1 (SimpleGraph.Walk.cons key.2 p), ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨⟨hP.1, ho.2⟩, ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨fun e => ho.1 e.symm, hP.2⟩
      · simp
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_cons,
          List.mem_cons] at hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
    · obtain ⟨Q, hQ, hlen, hsupp⟩ := ih hP.1 a b o hab ho.2 hao hob
      refine ⟨SimpleGraph.Walk.cons h Q, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨hQ, fun hu => ?_⟩
        rcases hsupp u hu with h1 | h1
        · exact hP.2 h1
        · exact ho.1 h1.symm
      · simp only [SimpleGraph.Walk.length_cons]
        omega
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · rcases hsupp x hx with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1

theorem detour {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (a b o : V) (hab : s(a, b) ∈ P.edges) (ho : o ∉ P.support) (hao : G.Adj a o)
    (hob : G.Adj o b) : ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨Q, h1, h2, _⟩ := detour_aux P hP a b o hab ho hao hob
  exact ⟨Q, h1, h2⟩

/-- **The closed-set theorem** (type U without the functions `gr` and `rep`). `P` an `s`-`t`
path of a finite graph `G`, `S` a set of vertices of `P`, no two consecutive on `P`. If there is
an inner end, and every inner end has a neighbour outside `P` that has a neighbour in `S`, then
`G` has a longer `s`-`t` path. (Inner end: a vertex `P.getVert j` outside `S` with
`P.getVert (j-1)` or `P.getVert (j+1)` in `S` and with vertices `P.getVert i`, `P.getVert k` of
`S`, `i < j < k`.) -/
theorem longer_path_of_closed_set [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hP : P.IsPath)
    (S : Finset V) (hSP : ∀ u ∈ S, u ∈ P.support)
    (hSind : ∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S)
    (hin : ∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
      P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S))
    (hcl : ∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
      P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
      ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  by_cases hdet : ∃ a b o, s(a, b) ∈ P.edges ∧ o ∉ P.support ∧ G.Adj a o ∧ G.Adj o b
  · obtain ⟨a, b, o, h1, h2, h3, h4⟩ := hdet
    exact detour P hP a b o h1 h2 h3 h4
  · let gr : V → V := fun v =>
      if h : ∃ o, o ∉ P.support ∧ G.Adj v o ∧ ∃ u ∈ S, G.Adj o u then Classical.choose h else v
    let rep : V → V := fun o =>
      if h : ∃ u, u ∈ S ∧ G.Adj o u then Classical.choose h else o
    refine longer_path_of_inner_certificate' G s t P hP S hSP hSind rep gr hin ?_
    intro i j k hij hjk hk hi hk' hj hnb
    obtain ⟨o, ho1, ho2, u, hu, hou⟩ := hcl i j k hij hjk hk hi hk' hj hnb
    have hex : ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u :=
      ⟨o, ho1, ho2, u, hu, hou⟩
    have hgr : gr (P.getVert j) = Classical.choose hex := by simp only [gr, dif_pos hex]
    obtain ⟨c1, c2, u', hu', c3⟩ := Classical.choose_spec hex
    rw [← hgr] at c1 c2 c3
    have hex2 : ∃ u, u ∈ S ∧ G.Adj (gr (P.getVert j)) u := ⟨u', hu', c3⟩
    have hrep : rep (gr (P.getVert j)) = Classical.choose hex2 := by simp only [rep, dif_pos hex2]
    obtain ⟨d1, d2⟩ := Classical.choose_spec hex2
    rw [← hrep] at d1 d2
    exact ⟨c1, c2, d2, d1, fun hedge => hdet ⟨_, _, _, hedge, c1, c2, d2⟩⟩

end Clean

end OMA.T2

namespace OMA.R17C

/-- neighbours of outside vertices are on the path -/
theorem nbr_mem (V : Type) (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (o v : V) (ho : o ∉ P.support) (h : G.Adj o v) : v ∈ P.support := by
  by_contra hv
  exact ho ((hbip o v h (fun h => ho (P.fst_mem_support_of_mem_edges h))).mpr hv)

end OMA.R17C

namespace OMA.R17W

open OMA.Lollipop

variable {V : Type} [Fintype V] [DecidableEq V]

theorem nbr_set (G : SimpleGraph V) {s t : V} (p : G.Walk s t) (y : V) :
    ((Finset.univ.filter (fun z => s(y, z) ∈ p.edges) : Finset V) : Set V) =
      p.toSubgraph.neighborSet y := by
  ext z
  simp [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]

theorem nbr_card (G : SimpleGraph V) {s t : V} (p : G.Walk s t) (hp : p.IsPath) (hst : s ≠ t)
    (y : V) (hy : y ∈ p.support) :
    (Finset.univ.filter (fun z => s(y, z) ∈ p.edges)).card = if y = s ∨ y = t then 1 else 2 := by
  rw [← Set.ncard_coe_finset, nbr_set]
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hst
  by_cases hys : y = s
  · subst hys
    rw [hp.neighborSet_toSubgraph_startpoint hnp]; simp
  by_cases hyt : y = t
  · subst hyt
    rw [hp.neighborSet_toSubgraph_endpoint hnp]; simp
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
  have h0 : i ≠ 0 := by rintro rfl; exact hys (by rw [← hi, SimpleGraph.Walk.getVert_zero])
  have h1 : i < p.length := lt_of_le_of_ne hil (by
    rintro rfl; exact hyt (by rw [← hi, SimpleGraph.Walk.getVert_length]))
  rw [← hi, hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 h1]
  simp [hi, hys, hyt]

omit [Fintype V] in
theorem fib1 [Fintype V] (S : Finset (V × V)) (R : V → V → Prop) [DecidableRel R] (y : V)
    (h : ∀ p, p ∈ S ↔ R p.1 p.2) :
    (S.filter (fun p => p.1 = y)).card = (Finset.univ.filter (fun z => R y z)).card := by
  symm
  rw [← Finset.card_map ⟨Prod.mk y, Prod.mk_right_injective y⟩]
  refine congrArg Finset.card ?_
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Prod.mk.injEq, h]
  constructor
  · rintro ⟨z, h1, rfl, rfl⟩; exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩; exact ⟨b, h1, rfl, rfl⟩

theorem fib2 (S : Finset (V × V)) (R : V → V → Prop) [DecidableRel R] (y : V)
    (h : ∀ p, p ∈ S ↔ R p.1 p.2) :
    (S.filter (fun p => p.2 = y)).card = (Finset.univ.filter (fun z => R z y)).card := by
  symm
  rw [← Finset.card_map ⟨fun z => (z, y), Prod.mk_left_injective y⟩]
  refine congrArg Finset.card ?_
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Prod.mk.injEq, h]
  constructor
  · rintro ⟨z, h1, rfl, rfl⟩; exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩; exact ⟨a, h1, rfl, rfl⟩

/-- **Counting lemma (Lemma 1 of track W).** `P`, `Q` two `s`-`t` paths, every edge of `G` off
`P` joins `P` to the outside, and no edge of `P` has both ends off `Q`. Then `|P| ≤ |Q|`. -/
theorem len_le (G : SimpleGraph V) (s t : V) (hst : s ≠ t) (P Q : G.Walk s t)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hgap : ∀ u v, s(u, v) ∈ P.edges → u ∈ Q.support ∨ v ∈ Q.support) :
    P.length ≤ Q.length := by
  classical
  set SP := P.support.toFinset with hSP
  set SQ := Q.support.toFinset with hSQ
  set X' := SP.filter (fun v => ¬ v ∈ Q.support) with hX'
  set O := SQ.filter (fun v => v ∉ P.support) with hO
  set U := SP.filter (fun v => v ∈ Q.support) with hU
  set A := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : V × V => (p.1 ∈ P.support ∧ p.2 ∉ P.support) ∧ s(p.1, p.2) ∈ Q.edges) with hA
  set B := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : V × V => (p.1 ∈ Q.support ∧ p.2 ∉ Q.support) ∧ s(p.1, p.2) ∈ P.edges) with hB
  have mA : ∀ p : V × V, p ∈ A ↔ (p.1 ∈ P.support ∧ p.2 ∉ P.support) ∧ s(p.1, p.2) ∈ Q.edges := by
    intro p; simp [hA]
  have mB : ∀ p : V × V, p ∈ B ↔ (p.1 ∈ Q.support ∧ p.2 ∉ Q.support) ∧ s(p.1, p.2) ∈ P.edges := by
    intro p; simp [hB]
  have mSP : ∀ v, v ∈ SP ↔ v ∈ P.support := fun v => by rw [hSP, List.mem_toFinset]
  have mSQ : ∀ v, v ∈ SQ ↔ v ∈ Q.support := fun v => by rw [hSQ, List.mem_toFinset]
  have sQ : s ∈ Q.support := Q.start_mem_support
  have tQ : t ∈ Q.support := Q.end_mem_support
  -- |A| ≤ 2 |O|
  have hAO : A.card ≤ 2 * O.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := O)]
    · rw [mul_comm]
      refine Finset.sum_le_card_nsmul _ _ _ (fun o ho => ?_)
      rw [hO, Finset.mem_filter, mSQ] at ho
      rw [fib2 A (fun a b => (a ∈ P.support ∧ b ∉ P.support) ∧ s(a, b) ∈ Q.edges) o mA]
      have := nbr_card G Q hQ hst o ho.1
      have hos : ¬ (o = s ∨ o = t) := by
        rintro (h | h)
        · exact ho.2 (h ▸ P.start_mem_support)
        · exact ho.2 (h ▸ P.end_mem_support)
      rw [if_neg hos] at this
      rw [← this]
      refine Finset.card_le_card (fun z hz => ?_)
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by rw [Sym2.eq_swap]; exact hz.2.2⟩
    · intro p hp
      have h := (mA p).mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, hO, Finset.mem_filter, mSQ]
      exact ⟨Q.snd_mem_support_of_mem_edges h.2, h.1.2⟩
  -- |B| = 2 |X'|
  have hBX : 2 * X'.card ≤ B.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := X') (s := B)]
    · rw [mul_comm, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ (fun x hx => ?_)
      rw [hX', Finset.mem_filter, mSP] at hx
      have := nbr_card G P hP hst x hx.1
      have hxs : ¬ (x = s ∨ x = t) := by
        rintro (h | h)
        · exact hx.2 (h ▸ sQ)
        · exact hx.2 (h ▸ tQ)
      rw [if_neg hxs] at this
      rw [← this, fib2 B (fun a b => (a ∈ Q.support ∧ b ∉ Q.support) ∧ s(a, b) ∈ P.edges) x mB]
      refine le_of_eq (congrArg Finset.card (Finset.filter_congr (fun z _ => ?_)))
      constructor
      · intro h
        have h' : s(z, x) ∈ P.edges := by rw [Sym2.eq_swap]; exact h
        refine ⟨⟨?_, hx.2⟩, h'⟩
        rcases hgap z x h' with h1 | h1
        · exact h1
        · exact absurd h1 hx.2
      · intro h; rw [Sym2.eq_swap]; exact h.2
    · intro p hp
      have h := (mB p).mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, hX', Finset.mem_filter, mSP]
      exact ⟨P.snd_mem_support_of_mem_edges h.2, h.1.2⟩
  -- |B| ≤ |A|, fibrewise over the first coordinate
  have hBA : B.card ≤ A.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) (s := B),
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) (s := A)]
    · refine Finset.sum_le_sum (fun y hy => ?_)
      rw [hU, Finset.mem_filter, mSP] at hy
      rw [fib1 B (fun a b => (a ∈ Q.support ∧ b ∉ Q.support) ∧ s(a, b) ∈ P.edges) y mB, fib1 A (fun a b => (a ∈ P.support ∧ b ∉ P.support) ∧ s(a, b) ∈ Q.edges) y mA]
      beta_reduce
      set NP := Finset.univ.filter (fun z => s(y, z) ∈ P.edges)
      set NQ := Finset.univ.filter (fun z => s(y, z) ∈ Q.edges)
      have e1 : Finset.univ.filter (fun z => (y ∈ Q.support ∧ z ∉ Q.support) ∧ s(y, z) ∈ P.edges)
          = NP.filter (fun z => ¬ z ∈ Q.support) := by
        ext z; simp [NP, hy.2, and_comm]
      have e2 : Finset.univ.filter (fun z => (y ∈ P.support ∧ z ∉ P.support) ∧ s(y, z) ∈ Q.edges)
          = NQ.filter (fun z => z ∉ P.support) := by
        ext z; simp [NQ, hy.1, and_comm]
      rw [e1, e2]
      have c1 : NP.card = if y = s ∨ y = t then 1 else 2 := nbr_card G P hP hst y hy.1
      have c2 : NQ.card = if y = s ∨ y = t then 1 else 2 := nbr_card G Q hQ hst y hy.2
      have c3 : (NP.filter (fun z => z ∈ Q.support)).card + (NP.filter (fun z => ¬ z ∈ Q.support)).card
          = NP.card := Finset.card_filter_add_card_filter_not _
      have c4 : NQ ⊆ NP.filter (fun z => z ∈ Q.support) ∪ NQ.filter (fun z => z ∉ P.support) := by
        intro z hz
        have hz' : s(y, z) ∈ Q.edges := (Finset.mem_filter.mp hz).2
        by_cases hPz : s(y, z) ∈ P.edges
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hPz⟩, Q.snd_mem_support_of_mem_edges hz'⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨hz, (hbip y z (Q.adj_of_mem_edges hz') hPz).mp hy.1⟩))
      have c5 := (Finset.card_le_card c4).trans (Finset.card_union_le _ _)
      rw [c2, ← c1] at c5
      omega
    · intro p hp
      have h := (mA p).mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, hU, Finset.mem_filter, mSP]
      exact ⟨h.1.1, Q.fst_mem_support_of_mem_edges h.2⟩
    · intro p hp
      have h := (mB p).mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, hU, Finset.mem_filter, mSP]
      exact ⟨P.fst_mem_support_of_mem_edges h.2, h.1.1⟩
  -- final count
  have d1 : U.card + X'.card = SP.card := Finset.card_filter_add_card_filter_not _
  have d2 : U ∪ O ⊆ SQ := by
    intro v hv
    rw [Finset.mem_union, hU, hO, Finset.mem_filter, Finset.mem_filter] at hv
    rcases hv with h | h
    · exact (mSQ v).mpr h.2
    · exact h.1
  have d3 : Disjoint U O := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [hU, Finset.mem_filter, mSP] at h1
    exact (Finset.mem_filter.mp h2).2 h1.1
  have d4 := Finset.card_le_card d2
  rw [Finset.card_union_of_disjoint d3] at d4
  have eP : SP.card = P.length + 1 := by
    rw [hSP, List.toFinset_card_of_nodup hP.support_nodup, SimpleGraph.Walk.length_support]
  have eQ : SQ.card = Q.length + 1 := by
    rw [hSQ, List.toFinset_card_of_nodup hQ.support_nodup, SimpleGraph.Walk.length_support]
  omega

/-- **Dichotomy (track W).** `P`, `Q` two different `s`-`t` paths, every edge of `G` off `P`
joins `P` to the outside, and no edge of `P` has both ends off `Q`. Then `G` has an `s`-`t` path
longer than `P`, or `|Q| ≥ |P|` and `Q` passes through a vertex `o` outside `P` all of whose
neighbours lie on `Q`. -/
theorem dichotomy (G : SimpleGraph V) (s t : V) (hst : s ≠ t) (P Q : G.Walk s t)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hgap : ∀ u v, s(u, v) ∈ P.edges → u ∈ Q.support ∨ v ∈ Q.support)
    (hne : Q.support ≠ P.support) :
    (∃ R : G.Walk s t, R.IsPath ∧ P.length < R.length) ∨
    (P.length ≤ Q.length ∧ ∃ o ∈ Q.support, o ∉ P.support ∧ ∀ w, G.Adj o w → w ∈ Q.support) := by
  classical
  by_cases hB : ∃ o ∈ Q.support, o ∉ P.support ∧ ∀ w, G.Adj o w → w ∈ Q.support
  · exact Or.inr ⟨len_le G s t hst P Q hP hQ hbip hgap, hB⟩
  left
  push_neg at hB
  set S := P.support.toFinset.filter (fun v => v ∉ Q.support) with hS
  have mS : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∉ Q.support := fun v => by
    rw [hS, Finset.mem_filter, List.mem_toFinset]
  -- the list of `Q`, from `t` to `s`
  have hl1 : Q.support.reverse.Nodup := List.nodup_reverse.mpr hQ.support_nodup
  have hl2 : Q.support.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]; exact Q.isChain_adj_support.imp (fun a b h => h.symm)
  have hl3 : Q.support.reverse.head? = some t := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp), Q.getLast_support]
  have hl4 : Q.support.reverse.getLast? = some s := by
    rw [List.getLast?_reverse, SimpleGraph.Walk.support_eq_cons]; rfl
  -- a vertex of `Q` next (on `P`) to a missing vertex sees an outside vertex of `Q` that has a
  -- neighbour in `S`
  have key : ∀ x y, s(y, x) ∈ P.edges → y ∈ Q.support → x ∉ Q.support →
      ∃ o w, o ∉ P.support ∧ G.Adj y o ∧ G.Adj o w ∧ w ∈ S := by
    intro x y hxy hy hx
    obtain ⟨o, ho1, ho2, ho3⟩ := outside_nbr G s t P hP hst hbip G le_rfl Q.support.reverse hl1 hl2
      hl3 hl4 x y hxy (List.mem_reverse.mpr hy) (fun h => hx (List.mem_reverse.mp h))
    obtain ⟨w, hw1, hw2⟩ := hB o (List.mem_reverse.mp ho1) ho2
    exact ⟨o, w, ho2, ho3.symm, hw1, (mS w).mpr
      ⟨OMA.R17C.nbr_mem V G s t P hbip o w ho2 hw1, hw2⟩⟩
  have sQ : s ∈ Q.support := Q.start_mem_support
  have tQ : t ∈ Q.support := Q.end_mem_support
  by_cases hSe : ∃ x, x ∈ S
  swap
  · -- no vertex of `P` is missing: `Q` contains `P`, so it is longer
    push_neg at hSe
    have hall : ∀ v ∈ P.support, v ∈ Q.support := by
      intro v hv; by_contra h; exact hSe v ((mS v).mpr ⟨hv, h⟩)
    by_contra hnot
    push_neg at hnot
    have hlen := (hnot Q hQ)
    have hsp : List.Subperm P.support Q.support := List.subperm_of_subset hP.support_nodup hall
    have hle : Q.support.length ≤ P.support.length := by
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support]; omega
    have hperm : P.support.Perm Q.support := hsp.perm_of_length_le hle
    have hmem : ∀ a ∈ Q.support, a ∈ P.support := fun a ha => hperm.mem_iff.mpr ha
    have hch : Q.support.IsChain (fun a b => s(a, b) ∈ P.edges) := by
      refine chain_imp_mem Q.support Q.isChain_adj_support (fun a ha b hb hab => ?_)
      by_contra hnotin
      exact ((hbip a b hab hnotin).mp (hmem a ha)) (hmem b hb)
    exact hne (path_unique P hP Q.support hQ.support_nodup hch
      (by rw [SimpleGraph.Walk.support_eq_cons]; rfl) hperm.symm)
  obtain ⟨x, hx⟩ := hSe
  obtain ⟨hxP, hxQ⟩ := (mS x).mp hx
  have hxs : x ≠ s := fun h => hxQ (h ▸ sQ)
  have hxt : x ≠ t := fun h => hxQ (h ▸ tQ)
  obtain ⟨y, _, _, hyx, _⟩ := path_two_nbrs P hP x hxP hxs hxt
  have hyQ : y ∈ Q.support := by
    rcases hgap y x hyx with h | h
    · exact h
    · exact absurd h hxQ
  by_cases htwo : ∃ x2 ∈ S, x2 ≠ x
  · -- two missing vertices: `S` is a closed set
    obtain ⟨x2, hx2, hx2x⟩ := htwo
    have hSind : ∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S := by
      intro u hu v huv hv
      rcases hgap u v huv with h | h
      · exact ((mS u).mp hu).2 h
      · exact ((mS v).mp hv).2 h
    obtain ⟨i1, hi1, hi1l⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxP
    obtain ⟨i2, hi2, hi2l⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ((mS x2).mp hx2).1
    have hne12 : i1 ≠ i2 := by rintro rfl; exact hx2x (hi2.symm.trans hi1)
    have hgx : P.getVert i1 ∈ S := hi1 ▸ hx
    have hgx2 : P.getVert i2 ∈ S := hi2 ▸ hx2
    -- the smaller and the larger index
    obtain ⟨lo, hi, hlohi, hhi, hglo, hghi⟩ : ∃ lo hi, lo < hi ∧ hi ≤ P.length ∧
        P.getVert lo ∈ S ∧ P.getVert hi ∈ S := by
      rcases Nat.lt_or_gt_of_ne hne12 with h | h
      · exact ⟨i1, i2, h, hi2l, hgx, hgx2⟩
      · exact ⟨i2, i1, h, hi1l, hgx2, hgx⟩
    have he := OMA.T2.getVert_edge P lo (by omega)
    have hlo1 : P.getVert (lo + 1) ∉ S := hSind _ hglo _ he
    have hlo2 : lo + 1 < hi := by
      rcases Nat.lt_or_ge (lo + 1) hi with h | h
      · exact h
      · exact absurd (show lo + 1 = hi by omega ▸ hghi) hlo1
    refine OMA.T2.longer_path_of_closed_set G s t P hP S (fun u hu => ((mS u).mp hu).1) hSind
      ⟨lo, lo + 1, hi, by omega, hlo2, hhi, hglo, hghi, hlo1, Or.inl (by simpa using hglo)⟩ ?_
    intro i j k hij hjk hk hi' hk' hj hnb
    have hjP : P.getVert j ∈ P.support := P.getVert_mem_support j
    have hjQ : P.getVert j ∈ Q.support := by
      by_contra h; exact hj ((mS _).mpr ⟨hjP, h⟩)
    rcases hnb with h | h
    · have e := OMA.T2.getVert_edge P (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at e
      obtain ⟨o, w, h1, h2, h3, h4⟩ := key _ _ (by rw [Sym2.eq_swap]; exact e) hjQ
        ((mS _).mp h).2
      exact ⟨o, h1, h2, w, h4, h3⟩
    · have e := OMA.T2.getVert_edge P j (by omega)
      obtain ⟨o, w, h1, h2, h3, h4⟩ := key _ _ e hjQ ((mS _).mp h).2
      exact ⟨o, h1, h2, w, h4, h3⟩
  · -- one missing vertex: a detour
    push_neg at htwo
    obtain ⟨o, w, h1, h2, h3, h4⟩ := key x y hyx hyQ hxQ
    have hwx : w = x := htwo w h4
    subst hwx
    exact OMA.T2.detour P hP y w o hyx h1 h2 h3

/-- The parity lemma gives a second `s`-`t` path through `W` (first half of
`OMA.Lollipop.longer_path_of_certificate'`). -/
theorem other_of_cert (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hP : P.IsPath)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hPH : ∀ e ∈ P.edges, e ∈ H.edgeSet)
    (W : Finset V) (hWP : ∀ w ∈ W, w ∈ P.support)
    (h1 : ∀ v, v ≠ s → v ≠ t → (v ∈ W ↔ Odd (H.degree v)))
    (ht : t ∈ W ↔ Even (H.degree t)) (hne : ∃ w ∈ W, w ≠ s) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ Q.support ≠ P.support ∧ ∀ w ∈ W, w ∈ Q.support := by
  classical
  have hE := even_card_paths H s W t h1 ht hne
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
  obtain ⟨l, hl, hne'⟩ := Finset.exists_mem_ne hcard P.support.reverse
  rw [Finset.mem_filter, mem_Pset] at hl
  obtain ⟨⟨hnd, hch, hlast, hWl⟩, hhead⟩ := hl
  have hmchain : l.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact hch.imp (fun a b h => (hHG h).symm)
  obtain ⟨Q, hQ⟩ := exists_walk G l.reverse s t hmchain
    (by rw [List.head?_reverse]; exact hlast) (by rw [List.getLast?_reverse]; exact hhead)
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hQ]
    exact List.nodup_reverse.mpr hnd
  · intro h
    apply hne'
    rw [← List.reverse_reverse l, ← hQ, h]
  · intro w hw
    rw [hQ]
    exact List.mem_reverse.mpr (hWl w hw)

open Classical in
/-- **Parity gives a second path.** Hypotheses of `OMA.Lollipop.longer_path_of_defects'` without
the conditions on the defects: if every component of `G - E(P)` avoiding `s` and `t` has an even
number of vertices of `P` outside `X`, there is an `s`-`t` path `Q ≠ P` through all of
`V(P) - X`. -/
theorem exists_other (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hst : s ≠ t) (hP : P.IsPath)
    (X : Finset V) (hXt : t ∉ X)
    (hint : ∃ v ∈ P.support, v ≠ s ∧ v ≠ t ∧ v ∉ X)
    (hpar : ∀ y, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable y s →
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable y t →
      Even ((((P.support.toFinset.erase s).erase t) \ X).filter
        (fun z => (G.deleteEdges {e | e ∈ P.edges}).Reachable y z)).card) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ Q.support ≠ P.support ∧
      ∀ v ∈ P.support, v ∉ X → v ∈ Q.support := by
  obtain ⟨H0, h1, h2, h3⟩ := trail_graph G P hP.isTrail
  have key := flip_set2 G (G.deleteEdges {e | e ∈ P.edges})
    (SimpleGraph.deleteEdges_le _) {e | e ∈ P.edges}
    (fun x y hxy => ((SimpleGraph.deleteEdges_adj).mp hxy).2) s t
    (((P.support.toFinset.erase s).erase t) \ X).card
    (((P.support.toFinset.erase s).erase t) \ X) rfl
  obtain ⟨H, h4, h5, h6⟩ := key (by
    intro y hy hy'
    convert hpar y hy hy') H0 h1 (fun e he => (h2 e).mpr he)
  have hdeg : ∀ v, v ≠ s → v ≠ t → ((v ∈ P.support ∧ v ∉ X) ↔ Odd (H.degree v)) := by
    intro v hvs hvt
    have := h6 v hvs hvt
    rw [h3 v, if_neg hvs, if_neg hvt] at this
    by_cases hv : v ∈ P.support ∧ v ∉ X
    · rw [if_pos (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvt, Finset.mem_erase.mpr
        ⟨hvs, List.mem_toFinset.mpr hv.1⟩⟩, hv.2⟩)] at this
      refine iff_of_true hv ?_
      rw [← ZMod.natCast_eq_one_iff_odd, this]
      simp
    · rw [if_neg (fun h => hv ⟨List.mem_toFinset.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1)), (Finset.mem_sdiff.mp h).2⟩)] at this
      refine iff_of_false hv ?_
      rw [Nat.not_odd_iff_even, ← ZMod.natCast_eq_zero_iff_even, this]
      simp
  obtain ⟨v0, hv0, hv0s, hv0t, hv0X⟩ := hint
  by_cases htev : Even (H.degree t)
  · obtain ⟨Q, hQ, hne, hW⟩ := other_of_cert G s t P hP H h4 (fun e he => h5 e he)
      (P.support.toFinset \ X) (fun w hw => List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1)
      (by
        intro v hvs hvt
        rw [Finset.mem_sdiff, List.mem_toFinset]
        exact hdeg v hvs hvt)
      (iff_of_true (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr P.end_mem_support, hXt⟩) htev)
      ⟨v0, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv0, hv0X⟩, hv0s⟩
    exact ⟨Q, hQ, hne, fun v hv hvX =>
      hW v (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv, hvX⟩)⟩
  · obtain ⟨Q, hQ, hne, hW⟩ := other_of_cert G s t P hP H h4 (fun e he => h5 e he)
      ((P.support.toFinset \ X).erase t)
      (fun w hw => List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw)).1)
      (by
        intro v hvs hvt
        rw [Finset.mem_erase, Finset.mem_sdiff, List.mem_toFinset]
        constructor
        · exact fun h => (hdeg v hvs hvt).mp h.2
        · exact fun h => ⟨hvt, (hdeg v hvs hvt).mpr h⟩)
      (iff_of_false (Finset.notMem_erase t _) htev)
      ⟨v0, Finset.mem_erase.mpr ⟨hv0t, Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr hv0, hv0X⟩⟩, hv0s⟩
    refine ⟨Q, hQ, hne, fun v hv hvX => ?_⟩
    by_cases hvt : v = t
    · rw [hvt]; exact Q.end_mem_support
    · exact hW v (Finset.mem_erase.mpr ⟨hvt, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv, hvX⟩⟩)

end OMA.R17W

namespace OMA.R17I

section Splice

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- Every vertex of a walk of positive length has a neighbour. -/
theorem exists_adj_of_mem_support {G : SimpleGraph V} : ∀ {u v : V} (Q : G.Walk u v),
    0 < Q.length → ∀ x ∈ Q.support, ∃ w, G.Adj x w := by
  intro u v Q
  induction Q with
  | nil => intro h; simp at h
  | @cons a b c h q ih =>
    intro _ x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b, h⟩
    · cases q with
      | nil =>
        simp at hx
        exact ⟨a, hx ▸ h.symm⟩
      | cons h' q' => exact ih (by simp) x hx

omit [DecidableEq V] in
/-- **Splicing.** Replacing the middle part `M` of a path `A ++ M ++ C` by a longer path `Q`
with the same ends that meets `A` and `C` only in those ends gives a longer path. -/
theorem splice {G : SimpleGraph V} {s a b t : V} (A : G.Walk s a) (M : G.Walk a b)
    (C : G.Walk b t) (hP : (A.append (M.append C)).IsPath) (Q : G.Walk a b) (hQ : Q.IsPath)
    (hA : ∀ v ∈ Q.support, v ∈ A.support → v = a) (hC : ∀ v ∈ Q.support, v ∈ C.support → v = b)
    (hlen : M.length < Q.length) :
    ∃ R : G.Walk s t, R.IsPath ∧ (A.append (M.append C)).length < R.length := by
  refine ⟨A.append (Q.append C), ?_, ?_⟩
  · have hnd := hP.support_nodup
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
      ← SimpleGraph.Walk.cons_tail_support M, List.cons_append, List.tail_cons] at hnd
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_append, ← SimpleGraph.Walk.cons_tail_support Q, List.cons_append,
      List.tail_cons]
    have hQnd := hQ.support_nodup
    rw [← SimpleGraph.Walk.cons_tail_support Q, List.nodup_cons] at hQnd
    obtain ⟨hAnd, hMC, hdis⟩ := List.nodup_append.mp hnd
    obtain ⟨_, hCnd, hMCd⟩ := List.nodup_append.mp hMC
    have hbC : b ∉ C.support.tail := by
      intro hb
      have hbM : b ∈ a :: M.support.tail := by
        rw [SimpleGraph.Walk.cons_tail_support]; exact M.end_mem_support
      rcases List.mem_cons.mp hbM with h | h
      · exact hdis a A.end_mem_support b (List.mem_append_right _ hb) h.symm
      · exact hMCd b h b hb rfl
    have hQC : ∀ v ∈ Q.support.tail, v ∈ C.support.tail → False := by
      intro v hv hvC
      have hvQ : v ∈ Q.support := by
        rw [← SimpleGraph.Walk.cons_tail_support]; exact List.mem_cons_of_mem _ hv
      have := hC v hvQ (by rw [← SimpleGraph.Walk.cons_tail_support]; exact List.mem_cons_of_mem _ hvC)
      exact hbC (this ▸ hvC)
    refine List.nodup_append.mpr ⟨hAnd, List.nodup_append.mpr ⟨hQnd.2, hCnd, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      exact hQC x hx (hxy ▸ hy)
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_append.mp hy with h | h
      · have hxQ : x ∈ Q.support := by
          rw [← SimpleGraph.Walk.cons_tail_support]; exact List.mem_cons_of_mem _ h
        have := hA x hxQ hx
        exact hQnd.1 (this ▸ h)
      · exact hdis x hx x (List.mem_append_right _ h) rfl
  · simp only [SimpleGraph.Walk.length_append]
    omega

/-- **Local certificates.** If a subgraph `G'` of `G` has no edge at the vertices of `A` and `C`
other than `a` and `b`, and `G'` has an `a`-`b` path longer than `M`, then `G` has an `s`-`t`
path longer than `A ++ M ++ C`. -/
theorem longer_of_local {G G' : SimpleGraph V} (hG' : G' ≤ G) {s a b t : V} (A : G.Walk s a)
    (M : G.Walk a b) (C : G.Walk b t) (hP : (A.append (M.append C)).IsPath)
    (hAiso : ∀ v ∈ A.support, v ≠ a → ∀ w, ¬ G'.Adj v w)
    (hCiso : ∀ v ∈ C.support, v ≠ b → ∀ w, ¬ G'.Adj v w)
    (hQ : ∃ Q : G'.Walk a b, Q.IsPath ∧ M.length < Q.length) :
    ∃ R : G.Walk s t, R.IsPath ∧ (A.append (M.append C)).length < R.length := by
  obtain ⟨Q, hQp, hQl⟩ := hQ
  have hpos : 0 < Q.length := by omega
  refine splice A M C hP (Q.mapLe hG') (hQp.mapLe hG') ?_ ?_ (by simpa using hQl)
  · intro v hv hvA
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
    by_contra hva
    obtain ⟨w, hw⟩ := exists_adj_of_mem_support Q hpos v hv
    exact hAiso v hvA hva w hw
  · intro v hv hvC
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
    by_contra hvb
    obtain ⟨w, hw⟩ := exists_adj_of_mem_support Q hpos v hv
    exact hCiso v hvC hvb w hw

end Splice

section Sub

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A subpath of a path meets the part before it only in its first vertex and the part after it
only in its last vertex. -/
theorem parts_meet {G : SimpleGraph V} {s a b t : V} (A : G.Walk s a) (M : G.Walk a b)
    (C : G.Walk b t) (hP : (A.append (M.append C)).IsPath) :
    (∀ v ∈ M.support, v ∈ A.support → v = a) ∧ (∀ v ∈ M.support, v ∈ C.support → v = b) := by
  constructor
  · intro v hv hvA
    have hnd := hP.support_nodup
    rw [SimpleGraph.Walk.support_append] at hnd
    by_contra hne
    refine (List.nodup_append.mp hnd).2.2 v hvA v ?_ rfl
    have h : v ∈ (M.append C).support := by
      rw [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hv
    rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at h
    exact h.resolve_left hne
  · intro v hv hvC
    have hnd := hP.of_append_right.support_nodup
    rw [SimpleGraph.Walk.support_append] at hnd
    by_contra hne
    refine (List.nodup_append.mp hnd).2.2 v hv v ?_ rfl
    rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at hvC
    exact hvC.resolve_left hne

/-- **Second paths on subpaths.** `M` is a subpath of the `s`-`t` path `P`, `B` a subgraph of `G`
that contains `M` and has no edge at the other vertices of `P`, and `X` a set of vertices of `M`
with the parity property in `B`. Then `G` has a longer `s`-`t` path, or `B` has a second path `Q`
between the ends of `M`, as long as `M`, through all vertices of `M` outside `X`, and through a
vertex outside `M` all of whose neighbours in `B` lie on `Q`. -/
theorem tight_or_longer (G : SimpleGraph V) (s t : V) (P : G.Walk s t) (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (a b : V) (M : G.Walk a b) (hM : M.IsSubwalk P) (B : SimpleGraph V) (X : Finset V)
    (hB : B ≤ G) (hE : ∀ e ∈ M.edges, e ∈ B.edgeSet)
    (hiso : ∀ v ∈ P.support, v ∉ M.support → ∀ w, ¬ B.Adj v w) (hbX : b ∉ X)
    (hind : ∀ u v, s(u, v) ∈ M.edges → u ∈ X → v ∉ X)
    (hint : ∃ v ∈ M.support, v ≠ a ∧ v ≠ b ∧ v ∉ X)
    (hpar : ∀ y, ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y a →
      ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y b →
      Even {z | z ∈ M.support ∧ z ∉ X ∧
        (B.deleteEdges {e | e ∈ M.edges}).Reachable y z}.ncard) :
    (∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length) ∨
    ∃ Q : B.Walk a b, Q.IsPath ∧ Q.support ≠ M.support ∧ Q.length = M.length ∧
      (∀ v ∈ M.support, v ∉ X → v ∈ Q.support) ∧
      ∃ o ∈ Q.support, o ∉ M.support ∧ ∀ w, B.Adj o w → w ∈ Q.support := by
  classical
  obtain ⟨A, C, hAC⟩ := hM
  rw [← SimpleGraph.Walk.append_assoc] at hAC
  subst hAC
  have hMP : M.IsPath := hP.of_append_right.of_append_left
  obtain ⟨hmA, hmC⟩ := parts_meet A M C hP
  have hsub : ∀ v ∈ M.support, v ∈ (A.append (M.append C)).support := fun v hv => by
    simp only [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr (Or.inl hv)
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨v, hv, h1, -⟩ := hint
    rw [SimpleGraph.Walk.isPath_iff_eq_nil.mp hMP] at hv
    exact h1 (by simpa using hv)
  have hs := SimpleGraph.Walk.support_transfer M hE
  have he := SimpleGraph.Walk.edges_transfer M hE
  have hln := SimpleGraph.Walk.length_transfer M hE
  have hM' : (M.transfer B hE).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hs]; exact hMP.support_nodup
  have inM : ∀ u v, B.Adj u v → (u ∈ (A.append (M.append C)).support ↔ u ∈ M.support) :=
    fun u v h => ⟨fun hu => by by_contra hn; exact hiso u hu hn v h, hsub u⟩
  have hb' : ∀ u v, B.Adj u v → s(u, v) ∉ (M.transfer B hE).edges →
      (u ∈ (M.transfer B hE).support ↔ v ∉ (M.transfer B hE).support) := by
    intro u v h hn
    rw [he] at hn
    rw [hs, ← inM u v h, ← inM v u h.symm]
    refine hbip u v (hB h) fun hin => ?_
    have hu := (inM u v h).mp (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hin)
    have hv := (inM v u h.symm).mp (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hin)
    simp only [SimpleGraph.Walk.edges_append, List.mem_append] at hin
    rcases hin with h1 | h1 | h1
    · exact h.ne ((hmA u hu (A.fst_mem_support_of_mem_edges h1)).trans
        (hmA v hv (A.snd_mem_support_of_mem_edges h1)).symm)
    · exact hn h1
    · exact h.ne ((hmC u hu (C.fst_mem_support_of_mem_edges h1)).trans
        (hmC v hv (C.snd_mem_support_of_mem_edges h1)).symm)
  have local' : (∃ Q : B.Walk a b, Q.IsPath ∧ M.length < Q.length) →
      ∃ Q : G.Walk s t, Q.IsPath ∧ (A.append (M.append C)).length < Q.length := by
    refine longer_of_local hB A M C hP (fun v hv hva => hiso v ?_ fun h => hva (hmA v h hv))
      (fun v hv hvb => hiso v ?_ fun h => hvb (hmC v h hv))
    · simp only [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hv
    · simp only [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr (Or.inr hv)
  obtain ⟨Q, h1, h2, h3⟩ := OMA.R17W.exists_other B a b (M.transfer B hE) hab hM' X hbX
    (by rw [hs]; exact hint) (by
      intro y; rw [he, hs]; intro ha hb
      have h := hpar y ha hb
      rw [← Set.ncard_coe_finset]
      convert h using 2
      ext z
      simp only [Finset.coe_filter, Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨⟨_, _, h1⟩, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨⟨?_, ?_, h1⟩, h2⟩, h3⟩
        · rintro rfl; exact hb h3
        · rintro rfl; exact ha h3)
  rw [hs] at h2 h3
  have hgap : ∀ u v, s(u, v) ∈ (M.transfer B hE).edges → u ∈ Q.support ∨ v ∈ Q.support := by
    intro u v huv
    rw [he] at huv
    by_cases hu : u ∈ X
    · exact Or.inr (h3 v (M.snd_mem_support_of_mem_edges huv) (hind u v huv hu))
    · exact Or.inl (h3 u (M.fst_mem_support_of_mem_edges huv) hu)
  rcases OMA.R17W.dichotomy B a b hab (M.transfer B hE) Q hM' h1 hb' hgap (by rw [hs]; exact h2)
    with ⟨R, hR, hlt⟩ | ⟨hle, o, ho1, ho2, ho3⟩
  · exact Or.inl (local' ⟨R, hR, by omega⟩)
  · by_cases hlt : M.length < Q.length
    · exact Or.inl (local' ⟨Q, h1, hlt⟩)
    · rw [hs] at ho2
      exact Or.inr ⟨Q, h1, h2, by omega, h3, o, ho1, ho2, ho3⟩

end Sub

end OMA.R17I

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G s t P hP hb hT
  by_contra hno
  exact hT fun a b M B X hM hB hE hiso _ hbX hind hint hpar =>
    (OMA.R17I.tight_or_longer G s t P hP hb a b M hM B X hB hE hiso hbX hind hint
      hpar).resolve_left hno
