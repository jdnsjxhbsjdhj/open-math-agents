import FormalConjectures.ErdosProblems.«595»

-- Credit: Toktatop, ChatGPT and Codex (shift labels and diagonal selection for Erdos 595).
-- Source: https://github.com/Toktatop/erdos-595/blob/349a97792b26a78e7a50122398dea03cb79250ec/Paper/Erdos595-toktatop.md
-- Credit: Epoch AI and GPT-6.2 Astra (earlier solution of Erdos 595, including a fiber construction).
-- Source: https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595/Submission
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/295710
/-
# A graph with no countable cover by triangle-free graphs

SPDX-License-Identifier: Apache-2.0
A shorter proof developed with OpenAI Codex. The triangle theorem was previously
proved. This implementation places the decoding maps for earlier layers directly
in a vertex. Reading one intermediate block from the last vertex suffices to
exclude a fourth vertex. A scan proves the index partition relation. -/

namespace AlternatingRows

/-- Successively test earlier positions against a fixed column. -/
noncomputable def keep {I : Type} [LinearOrder I] [WellFoundedLT I]
    (f : I → I → ℕ) (x : I) : I → Prop :=
  wellFounded_lt.fix fun i p => ∀ j, ∀ h : j < i, p j h → f j i = f j x

theorem keep_iff {I : Type} [LinearOrder I] [WellFoundedLT I]
    (f : I → I → ℕ) (x i : I) :
    keep f x i ↔ ∀ j, j < i → keep f x j → f j i = f j x := by
  unfold keep
  rw [WellFounded.fix_eq]

/-- The signature of the scan records each accepted color together with
the set of colors already accepted. -/
abbrev Sig := Set (Set ℕ × ℕ)

theorem index_triangle {I : Type} [LinearOrder I] [WellFoundedLT I]
    (large : ∀ g : I → Sig, ¬Function.Injective g) (f : I → I → ℕ) :
    ∃ i j k, i < j ∧ j < k ∧ f i j = f i k ∧ f i j = f j k := by
  by_contra missing
  let pre (x i : I) : Set ℕ := {m | ∃ j < i, keep f x j ∧ f j x = m}
  let sig (x : I) : Sig := {q | ∃ i < x, keep f x i ∧ (pre x i, f i x) = q}
  have fresh {x i : I} (h : i < x) (a : keep f x i) : f i x ∉ pre x i := by
    rintro ⟨j, hj, b, e⟩
    have s := (keep_iff f x i).1 a j hj b
    exact missing ⟨j, i, x, hj, h, s, s.trans e⟩
  have one {x i j : I} (hi : i < x) (hj : j < x)
      (a : keep f x i) (b : keep f x j) (eq : pre x i = pre x j) :
      i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (fresh hi a (eq.symm ▸ (show f i x ∈ pre x j from ⟨i,h,a,rfl⟩))).elim
    · exact h
    · exact (fresh hj b (eq ▸ (show f j x ∈ pre x i from ⟨j,h,b,rfl⟩))).elim
  have sep : ∀ x y, x < y → sig x ≠ sig y := by
    intro x y hxy he
    have scan (i : I) (hi : i ≤ x) :
        (keep f x i ↔ keep f y i) ∧ pre x i = pre y i ∧
        (i < x → keep f x i → f i x = f i y) := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have step {j : I} (hj : j < i) := ih j hj (hj.le.trans hi)
        have same {j : I} (hj : j < i) :=
          (step hj).2.2 (hj.trans_le hi)
        have hk : keep f x i ↔ keep f y i := by
          rw [keep_iff, keep_iff]
          constructor
          · intro ht j hj a
            have b := (step hj).1.mpr a
            exact (ht j hj b).trans (same hj b)
          · intro ht j hj a
            exact (ht j hj ((step hj).1.mp a)).trans (same hj a).symm
        have hp : pre x i = pre y i := by
          ext m
          constructor
          · rintro ⟨j,hj,a,rfl⟩
            exact ⟨j,hj,(step hj).1.mp a,(same hj a).symm⟩
          · rintro ⟨j,hj,a,rfl⟩
            have b := (step hj).1.mpr a
            exact ⟨j,hj,b,same hj b⟩
        refine ⟨hk,hp,?_⟩
        intro h a
        have mem : (pre x i, f i x) ∈ sig y := he ▸
          (show (pre x i, f i x) ∈ sig x from ⟨i,h,a,rfl⟩)
        obtain ⟨k,hk',b,hb⟩ := mem
        obtain ⟨ht,hm⟩ := Prod.mk.inj hb
        have := one hk' (h.trans hxy) b (hk.mp a) (ht.trans hp)
        subst k
        exact hm.symm
    obtain ⟨a,b,_⟩ := scan x le_rfl
    have kx : keep f y x := a.mp ((keep_iff f x x).2 fun _ _ _ => rfl)
    have mem : (pre y x, f x y) ∈ sig x := he.symm ▸
      (show (pre y x, f x y) ∈ sig y from ⟨x,hxy,kx,rfl⟩)
    obtain ⟨i, hi, ki, hn⟩ := mem
    have hp := (Prod.mk.inj hn).1.trans b.symm
    exact fresh hi ki (hp.symm ▸ (show f i x ∈ pre x x from ⟨i,hi,ki,rfl⟩))
  apply large sig
  intro i j h
  exact le_antisymm (le_of_not_gt fun a => sep j i a h.symm) (le_of_not_gt fun a => sep i j a h)

theorem row_repeat {X C : Type} (big : ∀ g : X → Set C, ¬Function.Injective g)
    (f : {p : X × X // p.1 ≠ p.2} → C) :
    ∃ s t, s.val.2 = t.val.1 ∧ f s = f t := by
  by_contra h
  let atHead (x : X) : Set C := {d | ∃ t, t.val.1 = x ∧ f t = d}
  apply big atHead
  intro x y eq
  by_contra hn
  let u : {p : X × X // p.1 ≠ p.2} := ⟨(x,y),hn⟩
  have mem : f u ∈ atHead y := eq ▸ (show f u ∈ atHead x from ⟨u,rfl,rfl⟩)
  obtain ⟨t,ht,e⟩ := mem
  exact h ⟨u,t,ht.symm,e.symm⟩

/-- Diagonal selection with an explicit decoder for the chosen elements. -/
theorem choose_row {C D : Type} (f : (C → D) → C) :
    ∃ key : C, ∃ r : D → C → D, ∀ y, f (r y) = key ∧ r y key = y := by
  classical
  suffices p : ∃ key : C, ∀ y : D, ∃ z : C → D, f z = key ∧ z key = y by
    obtain ⟨c,hc⟩ := p
    choose r hr using hc
    exact ⟨c,r,hr⟩
  by_contra! bad
  choose g hg using bad
  exact hg (f g) g rfl rfl


end AlternatingRows

namespace AlternatingRows
open SimpleGraph

variable (I X : Type)

/-- A block is read using a palette, and a ticket is read using a table. -/
abbrev Palette := I → X → X → Set ℕ
abbrev Block := Palette I X → X
abbrev Ticket := X × (I → Block I X)
abbrev Table := I → Block I X → Ticket I X → ℕ

structure Decoder where
  tag : Palette I X
  key : Block I X → Table I X

structure Pt where
  layer : I
  box : Block I X
  card : Table I X → Ticket I X
  past : I → Decoder I X

variable {I X}

def start (u v : Pt I X) : X := u.box (v.past u.layer).tag
def readAt (u v : Pt I X) : Ticket I X := u.card ((v.past u.layer).key u.box)

variable [LinearOrder I]

/-- An edge uses only the data at its two ends. Decoders to the left have
to agree. The ticket specifies the target block and predicts the labels
at every strictly intermediate level. -/
structure Forward (u v : Pt I X) : Prop where
  lt : u.layer < v.layer
  compat : ∀ i, i < u.layer → u.past i = v.past i
  ne : start u v ≠ (readAt u v).1
  hit : (readAt u v).2 v.layer = v.box
  track : ∀ j, u.layer < j → j < v.layer →
    (readAt u v).2 j (v.past j).tag = (readAt u v).1

variable (I X) in
def network : SimpleGraph (Pt I X) where
  Adj u v := Forward u v ∨ Forward v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => (lt_irrefl _ e.lt)) (fun e => (lt_irrefl _ e.lt))⟩

theorem relay {a b w : Pt I X} (e : Forward a b) (u : Forward a w) (v : Forward b w) :
    (readAt a w).1 = start b w := by
  have h : readAt a w = readAt a b := by
    unfold readAt
    rw [v.compat a.layer e.lt]
  rw [← u.track _ e.lt v.lt,h,e.hit]
  rfl

theorem remove_top {n : ℕ} {S : Finset (Pt I X)} [DecidableEq (Pt I X)]
    (hs : (network I X).IsNClique (n+1) S) :
    ∃ v ∈ S, (network I X).IsNClique n (S.erase v) ∧ ∀ u ∈ S.erase v, Forward u v := by
  obtain ⟨v,hv,hmax⟩ := S.exists_max_image Pt.layer
    (Finset.card_pos.mp (hs.card_eq ▸ Nat.succ_pos n))
  refine ⟨v,hv,hs.erase_of_mem hv,?_⟩
  intro u hu
  obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hu
  exact (hs.isClique hS hv hne).resolve_right fun e => (hmax _ hS).not_gt e.lt

theorem network_free : (network I X).CliqueFree 4 := by
  classical
  intro S h
  obtain ⟨d,_,s,above⟩ := remove_top (n := 3) h
  obtain ⟨c,hc,t,up⟩ := remove_top (n := 2) s
  obtain ⟨b,hb,u,prev⟩ := remove_top (n := 1) t
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < _ from u.card_eq.symm ▸ Nat.one_pos)
  have ba := Finset.mem_of_mem_erase ha
  have ca := Finset.mem_of_mem_erase ba
  have cb := Finset.mem_of_mem_erase hb
  have ad := above a ca
  have bd := above b cb
  have cd := above c hc
  exact bd.ne ((relay (prev a ha) ad bd).symm.trans
    ((relay (up a ba) ad cd).trans (relay (up b hb) bd cd).symm))

end AlternatingRows

namespace AlternatingRows

structure Stage (I X : Type) where
  code : Decoder I X
  ticket : Block I X → Ticket I X → Table I X → Ticket I X
  name : X → Block I X

variable {I X : Type} [LinearOrder I] [Inhabited X]

instance : Inhabited (Stage I X) :=
  ⟨⟨⟨default,default⟩,default,default⟩⟩

def earlier (d : I → Stage I X) (i j : I) : Stage I X :=
  if j < i then d j else default

def pt (d : I → Stage I X) (i : I) (b : Block I X) (t : Ticket I X) : Pt I X :=
  ⟨i,b,(d i).ticket b t, fun j => (earlier d i j).code⟩

def rawColors (c : Pt I X → Pt I X → ℕ) (i : I) (p : I → Stage I X) (b : Block I X)
    (r : Table I X → Ticket I X) : Table I X :=
  fun j a t => c (pt p j a t) ⟨i,b,r,fun k => (p k).code⟩

def paletteOf (i : I) (p : I → Stage I X) (key : Block I X → Table I X) (b : Block I X) :
    Palette I X :=
  fun j x y => {n | ∃ z : I → Block I X, z i = b ∧
    (∀ k, j < k → k < i → z k (p k).code.tag = y) ∧
    key b j ((p j).name x) (y,z) = n}

structure Ready (c : Pt I X → Pt I X → ℕ) (i : I) (p : I → Stage I X)
    (s : Stage I X) : Prop where
  incoming : ∀ b t, rawColors c i p b (s.ticket b t) = s.code.key b
  ticket_ok : ∀ b t, s.ticket b t (s.code.key b) = t
  palette_ok : ∀ x, paletteOf i p s.code.key (s.name x) = s.code.tag
  name_ok : ∀ x, s.name x s.code.tag = x

/-- Two diagonal choices. The first gives freely selectable tickets with
identical incoming colors. The second equalizes palettes over the blocks. -/
theorem ready_exists (c : Pt I X → Pt I X → ℕ) (i : I) (p : I → Stage I X) :
    ∃ s : Stage I X, Ready c i p s := by
  choose key put h using fun b => choose_row (rawColors c i p b)
  obtain ⟨tag,name,g⟩ := choose_row (paletteOf i p key)
  exact ⟨⟨⟨tag,key⟩,put,name⟩,fun b t => (h b t).1,fun b t => (h b t).2,
    fun x => (g x).1,fun x => (g x).2⟩

theorem build [WellFoundedLT I] (c : Pt I X → Pt I X → ℕ) :
    ∃ d : I → Stage I X, ∀ i, Ready c i (earlier d i) (d i) := by
  classical
  let step (i : I) (e : ∀ j, j < i → Stage I X) :=
    (ready_exists c i (fun j => if h : j < i then e j h else default)).choose
  let d : I → Stage I X := wellFounded_lt.fix step
  refine ⟨d,fun i => ?_⟩
  have hd : d i = (ready_exists c i (earlier d i)).choose := by
    have eq : d i = step i (fun j _ => d j) := wellFounded_lt.fix_eq step i
    rw [eq]
    have e : (fun j => if _ : j < i then d j else default) = earlier d i := by
      funext j
      by_cases hj : j < i <;> simp [hj,earlier]
    unfold step
    simp only [e]
  rw [hd]
  exact (ready_exists c i (earlier d i)).choose_spec

theorem truncate (d : I → Stage I X) {i j : I} (h : j < i) (b : Block I X) (t : Ticket I X) :
    pt (earlier d i) j b t = pt d j b t := by
  have hh : earlier (earlier d i) j = earlier d j := by
    funext k
    by_cases e : k < j
    · simp only [earlier,if_pos e,if_pos (e.trans h)]
    · simp only [earlier,if_neg e]
  unfold pt
  rw [hh,show earlier d i j = d j from if_pos h]

variable {c : Pt I X → Pt I X → ℕ} {d : I → Stage I X}
  (ok : ∀ i, Ready c i (earlier d i) (d i))

include ok in
theorem deliver {i j : I} (h : i < j) {x y : X} (hne : x ≠ y)
    (z : I → Block I X) (a : Block I X) (t : Ticket I X)
    (hit : z j = a) (live : ∀ k, i < k → k < j → z k (d k).code.tag = y) :
    Forward (pt d i ((d i).name x) (y,z)) (pt d j a t) ∧
    c (pt d i ((d i).name x) (y,z)) (pt d j a t) =
      (d j).code.key a i ((d i).name x) (y,z) := by
  have hr : readAt (pt d i ((d i).name x) (y,z)) (pt d j a t) = (y,z) := by
    simpa only [readAt,pt,earlier,if_pos h] using
      (ok i).ticket_ok ((d i).name x) (y,z)
  refine ⟨⟨h,?_,?_,?_,?_⟩,?_⟩
  · intro k hk
    change k < i at hk
    simp only [pt,earlier,if_pos hk,if_pos (hk.trans h)]
  · rw [hr]
    simpa only [start,pt,earlier,if_pos h,(ok i).name_ok] using hne
  · rw [hr]
    exact hit
  · intro k hk hj
    change k < j at hj
    rw [hr]
    simpa only [pt,earlier,if_pos hj] using live k hk hj
  · have eq := congrFun (congrFun (congrFun ((ok j).incoming a t) i) ((d i).name x)) (y,z)
    unfold rawColors at eq
    rw [truncate d h] at eq
    exact eq

end AlternatingRows

namespace AlternatingRows

variable {I X : Type} [LinearOrder I] [WellFoundedLT I] [Inhabited X]

theorem arrows (large : ∀ g : I → Sig, ¬Function.Injective g)
    (big : ∀ g : X → Set (I → I → ℕ), ¬Function.Injective g)
    (c : Pt I X → Pt I X → ℕ) :
    ∃ u v w, Forward u v ∧ Forward u w ∧ Forward v w ∧
      c u v = c u w ∧ c u v = c v w := by
  obtain ⟨d,ok⟩ := build c
  let word (y : X) := fun i => (d i).name y
  let F (s : {p : X × X // p.1 ≠ p.2}) (i j : I) :=
    (d j).code.key (word s.val.2 j) i (word s.val.1 i) (s.val.2,word s.val.2)
  have target {s : {p : X × X // p.1 ≠ p.2}} {i j : I} (hi : i < j) :
      F s i j ∈ (d j).code.tag i s.val.1 s.val.2 := by
    rw [← (ok j).palette_ok s.val.2]
    refine ⟨word s.val.2,rfl,?_,?_⟩
    · intro k _ hk
      rw [show earlier d j k = d k from if_pos hk]
      exact (ok k).name_ok _
    · rw [show earlier d j i = d i from if_pos hi]
  obtain ⟨s,t,st,eq⟩ := row_repeat big F
  obtain ⟨i,j,k,hi,hj,e,f⟩ := index_triangle large (F s)
  let b := word s.val.2 k
  have mem := target (s := t) hj
  rw [← (ok k).palette_ok s.val.2] at mem
  obtain ⟨z,hz,hl,hc⟩ := mem
  rw [show earlier d k j = d j from if_pos hj] at hc
  have live : ∀ l, j < l → l < k → z l (d l).code.tag = t.val.2 := by
    intro l h₁ h₂
    simpa only [earlier,if_pos h₂] using hl l h₁ h₂
  let u := pt d i (word s.val.1 i) (s.val.2,word s.val.2)
  let v := pt d j (word t.val.1 j) (t.val.2,z)
  let w := pt d k b (t.val.2,z)
  have uv : Forward u v ∧ c u v = F s i j := by
    have hv : v = pt d j (word s.val.2 j) (t.val.2,z) := by rw [st]
    rw [hv]
    exact deliver ok hi s.property (word s.val.2) (word s.val.2 j) (t.val.2,z)
      rfl (fun l _ _ => (ok l).name_ok _)
  have uw := deliver ok (hi.trans hj) s.property (word s.val.2) b (t.val.2,z)
    rfl (fun l _ _ => (ok l).name_ok _)
  have vw := deliver ok hj t.property z b (t.val.2,z) hz live
  exact ⟨u,v,w,uv.1,uw.1,vw.1,uv.2.trans (e.trans uw.2.symm),
    uv.2.trans (f.trans ((congrFun (congrFun eq j) k).trans (vw.2.trans hc).symm))⟩

end AlternatingRows

namespace AlternatingRows

theorem exists_network :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → ℕ, ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
        c u v = c u w ∧ c u v = c v w := by
  let I := Set Sig
  let X := Set (Set (I → I → ℕ))
  obtain ⟨lin,wf⟩ := exists_wellFoundedLT I
  have large : ∀ g : I → Sig, ¬Function.Injective g := fun g => Function.cantor_injective g
  have big : ∀ g : X → Set (I → I → ℕ), ¬Function.Injective g := fun g =>
    Function.cantor_injective g
  refine ⟨Pt I X,network I X,network_free,fun c => ?_⟩
  obtain ⟨u,v,w,uv,uw,vw,a,b⟩ := arrows large big c
  exact ⟨u,v,w,Or.inl uv,Or.inl uw,Or.inl vw,a,b⟩

end AlternatingRows

open SimpleGraph AlternatingRows

universe u

theorem AlternatingRows.cover :
    ∃ (W : Type u) (_ : Infinite W) (H : SimpleGraph W),
      H.CliqueFree 4 ∧ ¬Erdos595.IsCountableUnionOfTriangleFree H := by
  classical
  obtain ⟨V,G,h,a⟩ := exists_network
  let p : ULift.{u} V ↪ V := ⟨ULift.down,ULift.down_injective⟩
  let H := G.comap p
  refine ⟨ULift.{u} V,?_,H,h.comap ⟨(SimpleGraph.Embedding.comap p G).toCopy⟩,?_⟩
  · refine ⟨fun hfin => ?_⟩
    let _ : Finite (ULift.{u} V) := hfin
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ULift.{u} V)
    obtain ⟨x,y,_,xy,_,_,_,e⟩ := a (fun x _ => f ⟨x⟩)
    exact xy.ne (congrArg ULift.down (hf e))
  · rintro ⟨F,free,eq⟩
    let P (x y : V) (n : ℕ) := (F n).Adj ⟨x⟩ ⟨y⟩
    let c (x y : V) := if e : ∃ n, P x y n then e.choose else 0
    have hits {x y : V} (e : G.Adj x y) : P x y (c x y) := by
      have adj : H.Adj ⟨x⟩ ⟨y⟩ := e
      rw [eq] at adj
      have found : ∃ n, P x y n := iSup_adj.mp adj
      simpa only [c,dif_pos found] using found.choose_spec
    obtain ⟨x,y,z,xy,xz,yz,e,f⟩ := a c
    have b := hits xz
    have d := hits yz
    rw [← e] at b
    rw [← f] at d
    exact free (c x y) {⟨x⟩,⟨y⟩,⟨z⟩} (is3Clique_triple_iff.mpr ⟨hits xy,b,d⟩)

theorem OMA.solution : type_of% @Erdos595.erdos_595 := by
  exact AlternatingRows.cover
