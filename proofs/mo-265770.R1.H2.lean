import OMAReductions.R_mo_265770_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Proof of `mo-265770.R1.H2`: Simultaneous `st`-ordering of nested cut-vertex-free finite graphs

Implements Lemmas 5.1 and 5.2 of Bartholdi, Ionin, Kuzminskiy, and Mikhailov
(*On the Whitehead asphericity conjecture*, `arXiv:2612.22493`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265770_R1_H2

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every pair of vertices in `W` is joined by a walk staying inside `W`. -/
private def ConnectedSet (H : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ x (hx : x ∈ W) y (hy : y ∈ W), (H.induce (W : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

/-- Connected component of `r` in `H`, as a `Finset`. -/
private noncomputable def compSet (H : SimpleGraph V) (r : V) : Finset V :=
  by classical exact Finset.univ.filter (H.Reachable r)

private lemma mem_compSet {H : SimpleGraph V} {r x : V} :
    x ∈ compSet H r ↔ H.Reachable r x := by
  classical simp [compSet]

private lemma compSet_eq_of_reachable {H : SimpleGraph V} {r₁ r₂ : V} (h : H.Reachable r₁ r₂) :
    compSet H r₁ = compSet H r₂ := by
  ext x
  simp only [mem_compSet]
  exact ⟨fun h1 => h.symm.trans h1, fun h2 => h.trans h2⟩

private lemma compSet_mono {H₁ H₂ : SimpleGraph V} (hle : H₂ ≤ H₁) (r : V) :
    compSet H₂ r ⊆ compSet H₁ r := by
  intro x hx
  rw [mem_compSet] at hx ⊢
  exact hx.mono hle

/-- Along any walk from a vertex with `¬ P a` to a vertex with `P b`, there is a first
transition across an edge from `¬ P` to `P`, reachable from `a` inside `{z | ¬ P z}`. -/
private lemma walk_first_entry {α : Type*} {H : SimpleGraph α} (P : α → Prop) [DecidablePred P]
    {a b : α} (p : H.Walk a b) (ha : ¬ P a) (hb : P b) :
    ∃ x y : α, ∃ (hx : ¬ P x), P y ∧ H.Adj x y ∧
      (H.induce {z : α | ¬ P z}).Reachable ⟨a, ha⟩ ⟨x, hx⟩ := by
  induction p with
  | nil => exact absurd hb ha
  | @cons u v w hadj q ih =>
    by_cases hv : P v
    · exact ⟨u, v, ha, hv, hadj, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨x, y, hx, hy, hxy, hreach⟩ := ih hv hb
      have hstep : (H.induce {z : α | ¬ P z}).Adj ⟨u, ha⟩ ⟨v, hv⟩ := hadj
      exact ⟨x, y, hx, hy, hxy, hstep.reachable.trans hreach⟩

/-- Transport reachability along an inclusion of subsets. -/
private lemma induce_reachable_mono {H : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {a b : S} (h : (H.induce S).Reachable a b) :
    (H.induce T).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj q ih =>
    have hstep : (H.induce T).Adj ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ := hadj
    exact hstep.reachable.trans ih

/-- A nonempty subset `U ⊆ W` is pendant in `(H, W)` if at most one vertex of `W \ U`
has an `H`-neighbor in `U`. -/
private def Pendant (H : SimpleGraph V) (W U : Finset V) : Prop :=
  U.Nonempty ∧ U ⊆ W ∧
    ∀ x₁ ∈ W \ U, ∀ x₂ ∈ W \ U,
      (∃ y₁ ∈ U, H.Adj x₁ y₁) → (∃ y₂ ∈ U, H.Adj x₂ y₂) → x₁ = x₂

/-- Lemma 5.1 (preliminary): If `W` is connected and `U ⊆ W` is pendant, then `W \ U` is connected. -/
private lemma pendant_diff_connected {H : SimpleGraph V} {W U : Finset V}
    (hW : ConnectedSet H W) (hU : Pendant H W U) :
    ConnectedSet H (W \ U) := by
  classical
  obtain ⟨⟨z₀, hz₀⟩, hUW, huniq⟩ := hU
  have hreach_bdry : ∀ a (ha : a ∈ W \ U),
      ∃ x, ∃ (hx : x ∈ W \ U), (∃ y ∈ U, H.Adj x y) ∧
        (H.induce ((W \ U : Finset V) : Set V)).Reachable ⟨a, ha⟩ ⟨x, hx⟩ := by
    intro a ha
    have haW : a ∈ W := (Finset.mem_sdiff.mp ha).1
    have haU : a ∉ U := (Finset.mem_sdiff.mp ha).2
    obtain ⟨p⟩ := hW a haW z₀ (hUW hz₀)
    obtain ⟨x, y, hxU, hyU, hxy, hreach⟩ :=
      walk_first_entry (fun v : (W : Set V) => v.1 ∈ U) p haU hz₀
    have hxWU : x.1 ∈ W \ U := Finset.mem_sdiff.mpr ⟨x.2, hxU⟩
    refine ⟨x.1, hxWU, ⟨y.1, hyU, hxy⟩, ?_⟩
    obtain ⟨q⟩ := hreach
    have hmap : ∀ {c d : {v : (W : Set V) | v.1 ∉ U}}
        (r : ((H.induce (W : Set V)).induce {v : (W : Set V) | v.1 ∉ U}).Walk c d),
        (H.induce ((W \ U : Finset V) : Set V)).Reachable
          ⟨c.1.1, Finset.mem_sdiff.mpr ⟨c.1.2, c.2⟩⟩
          ⟨d.1.1, Finset.mem_sdiff.mpr ⟨d.1.2, d.2⟩⟩ := by
      intro c d r
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w hadj t ih =>
        have hstep : (H.induce ((W \ U : Finset V) : Set V)).Adj
            ⟨u.1.1, Finset.mem_sdiff.mpr ⟨u.1.2, u.2⟩⟩
            ⟨v.1.1, Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩⟩ := hadj
        exact hstep.reachable.trans ih
    exact hmap q
  intro a ha b hb
  obtain ⟨x₁, hx₁, hnb₁, hr₁⟩ := hreach_bdry a ha
  obtain ⟨x₂, hx₂, hnb₂, hr₂⟩ := hreach_bdry b hb
  have hxeq : x₁ = x₂ := huniq x₁ hx₁ x₂ hx₂ hnb₁ hnb₂
  subst hxeq
  exact hr₁.trans hr₂.symm

/-- Lemma 5.1(a): For a minimal pendant set `U` in `(H, W)` and every `u ∈ U`, `W.erase u`
is connected. -/
private lemma pendant_erase_connected {H : SimpleGraph V} {W U : Finset V}
    (hW : ConnectedSet H W) (hU : Pendant H W U)
    (hmin : ∀ K : Finset V, Pendant H W K → K ⊆ U → U.card ≤ K.card)
    {u : V} (hu : u ∈ U) :
    ConnectedSet H (W.erase u) := by
  classical
  by_contra hnot
  unfold ConnectedSet at hnot
  push Not at hnot
  obtain ⟨a, ha, b, hb, hnab⟩ := hnot
  let compOf : ∀ v, v ∈ W.erase u → Finset V := fun v hv =>
    (W.erase u).filter fun z =>
      if hz : z ∈ W.erase u then
        (H.induce ((W.erase u : Finset V) : Set V)).Reachable ⟨v, hv⟩ ⟨z, hz⟩
      else False
  have hcomp_mem : ∀ v (hv : v ∈ W.erase u) z, z ∈ compOf v hv ↔
      ∃ hz : z ∈ W.erase u, (H.induce ((W.erase u : Finset V) : Set V)).Reachable ⟨v, hv⟩ ⟨z, hz⟩ := by
    intro v hv z
    simp only [compOf, Finset.mem_filter]
    constructor
    · rintro ⟨hz, h⟩
      rw [dif_pos hz] at h
      exact ⟨hz, h⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, by rw [dif_pos hz]; exact h⟩
  have hcomp_self : ∀ v (hv : v ∈ W.erase u), v ∈ compOf v hv := fun v hv =>
    (hcomp_mem v hv v).mpr ⟨hv, SimpleGraph.Reachable.refl _⟩
  have hcomp_sub : ∀ v (hv : v ∈ W.erase u), compOf v hv ⊆ W.erase u := fun v hv =>
    Finset.filter_subset _ _
  have hcomp_pendant : ∀ v (hv : v ∈ W.erase u), Pendant H W (compOf v hv) := by
    intro v hv
    refine ⟨⟨v, hcomp_self v hv⟩, (hcomp_sub v hv).trans (Finset.erase_subset u W), ?_⟩
    intro x₁ hx₁ x₂ hx₂ ⟨y₁, hy₁, hadj₁⟩ ⟨y₂, hy₂, hadj₂⟩
    have hx_eq_u : ∀ x ∈ W \ compOf v hv, ∀ y ∈ compOf v hv, H.Adj x y → x = u := by
      intro x hx y hy hadj
      by_contra hxu
      have hxW : x ∈ W.erase u := Finset.mem_erase.mpr ⟨hxu, (Finset.mem_sdiff.mp hx).1⟩
      obtain ⟨hyW, hry⟩ := (hcomp_mem v hv y).mp hy
      have hstep : (H.induce ((W.erase u : Finset V) : Set V)).Adj ⟨y, hyW⟩ ⟨x, hxW⟩ := hadj.symm
      have hxK : x ∈ compOf v hv := (hcomp_mem v hv x).mpr ⟨hxW, hry.trans hstep.reachable⟩
      exact (Finset.mem_sdiff.mp hx).2 hxK
    rw [hx_eq_u x₁ hx₁ y₁ hy₁ hadj₁, hx_eq_u x₂ hx₂ y₂ hy₂ hadj₂]
  have hdiff_conn : ConnectedSet H (W \ U) := pendant_diff_connected hW hU
  have hdiff_sub : W \ U ⊆ W.erase u := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_sdiff.mp hz).1⟩
    rintro rfl
    exact (Finset.mem_sdiff.mp hz).2 hu
  have hdisj_or : Disjoint (compOf a ha) (W \ U) ∨ Disjoint (compOf b hb) (W \ U) := by
    by_contra hboth
    rw [not_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at hboth
    obtain ⟨⟨w₁, hw₁a, hw₁d⟩, ⟨w₂, hw₂b, hw₂d⟩⟩ := hboth
    obtain ⟨hw₁e, hra⟩ := (hcomp_mem a ha w₁).mp hw₁a
    obtain ⟨hw₂e, hrb⟩ := (hcomp_mem b hb w₂).mp hw₂b
    have h12 : (H.induce ((W.erase u : Finset V) : Set V)).Reachable ⟨w₁, hw₁e⟩ ⟨w₂, hw₂e⟩ :=
      induce_reachable_mono (by exact_mod_cast hdiff_sub) (hdiff_conn w₁ hw₁d w₂ hw₂d)
    exact hnab (hra.trans (h12.trans hrb.symm))
  have hcontra : ∀ v (hv : v ∈ W.erase u), Disjoint (compOf v hv) (W \ U) → False := by
    intro v hv hdisj
    have hK_sub : compOf v hv ⊆ U := by
      intro z hz
      have hzW : z ∈ W := Finset.mem_of_mem_erase (hcomp_sub v hv hz)
      by_contra hzU
      exact Finset.disjoint_left.mp hdisj hz (Finset.mem_sdiff.mpr ⟨hzW, hzU⟩)
    have hu_notK : u ∉ compOf v hv := fun h => (Finset.mem_erase.mp (hcomp_sub v hv h)).1 rfl
    have hlt : (compOf v hv).card < U.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub, fun heq => hu_notK (heq ▸ hu)⟩)
    exact Nat.not_le_of_lt hlt (hmin (compOf v hv) (hcomp_pendant v hv) hK_sub)
  rcases hdisj_or with hda | hdb
  · exact hcontra a ha hda
  · exact hcontra b hb hdb

/-- Lemma 5.1(b): If `H` has no cut vertex and `W` is a proper connected subset of a
component `D = compSet H r`, then any pendant set `U ⊆ W` has a vertex with a neighbor
in `D \ W`. -/
private lemma pendant_has_external_neighbor {H : SimpleGraph V}
    (hcut : ∀ u v w : V, H.Reachable u v → H.Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        (H.induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩)
    {r : V} {W U : Finset V}
    (hWD : W ⊆ compSet H r) (hprop : ∃ b ∈ compSet H r, b ∉ W)
    (hU : Pendant H W U) :
    ∃ u ∈ U, ∃ b ∈ compSet H r \ W, H.Adj u b := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨y₀, hy₀⟩, hUW, huniq⟩ := hU
  obtain ⟨b₀, hb₀D, hb₀W⟩ := hprop
  have hnb_in_W : ∀ u ∈ U, ∀ z : V, H.Adj u z → z ∈ W := by
    intro u hu z hadj
    have huD : u ∈ compSet H r := hWD (hUW hu)
    have hzD : z ∈ compSet H r := mem_compSet.mpr ((mem_compSet.mp huD).trans hadj.reachable)
    by_contra hzW
    exact hno u hu z (Finset.mem_sdiff.mpr ⟨hzD, hzW⟩) hadj
  have hy₀D : y₀ ∈ compSet H r := hWD (hUW hy₀)
  obtain ⟨p⟩ := (mem_compSet.mp hy₀D).symm.trans (mem_compSet.mp hb₀D)
  have hy₀_not : ¬ (y₀ ∉ U) := not_not.mpr hy₀
  have hb₀_out : b₀ ∉ U := fun h => hb₀W (hUW h)
  obtain ⟨u₁, x, hu₁', hx_out, hadj₁, _⟩ := walk_first_entry (fun z : V => z ∉ U) p hy₀_not hb₀_out
  have hu₁ : u₁ ∈ U := not_not.mp hu₁'
  have hxW : x ∈ W := hnb_in_W u₁ hu₁ x hadj₁
  have hxWU : x ∈ W \ U := Finset.mem_sdiff.mpr ⟨hxW, hx_out⟩
  have hy₀_ne : y₀ ≠ x := fun h => hx_out (h ▸ hy₀)
  have hb₀_ne : b₀ ≠ x := fun h => hb₀W (h ▸ hxW)
  have hxD : x ∈ compSet H r := hWD hxW
  have hreach_avoid : (H.induce {z : V | z ≠ x}).Reachable ⟨y₀, hy₀_ne⟩ ⟨b₀, hb₀_ne⟩ :=
    hcut x y₀ b₀ ((mem_compSet.mp hxD).symm.trans (mem_compSet.mp hy₀D))
      ((mem_compSet.mp hxD).symm.trans (mem_compSet.mp hb₀D)) hy₀_ne hb₀_ne
  obtain ⟨q⟩ := hreach_avoid
  obtain ⟨u₂, x', hu₂', hx'_out, hadj₂, _⟩ :=
    walk_first_entry (fun z : {z : V | z ≠ x} => z.1 ∉ U) q hy₀_not hb₀_out
  have hu₂ : u₂.1 ∈ U := not_not.mp hu₂'
  have hadj₂' : H.Adj u₂.1 x'.1 := hadj₂
  have hx'W : x'.1 ∈ W := hnb_in_W u₂.1 hu₂ x'.1 hadj₂'
  have hx'WU : x'.1 ∈ W \ U := Finset.mem_sdiff.mpr ⟨hx'W, hx'_out⟩
  have heq : x'.1 = x := huniq x'.1 hx'WU x hxWU ⟨u₂.1, hu₂, hadj₂'.symm⟩ ⟨u₁, hu₁, hadj₁.symm⟩
  exact x'.2 heq

/-- Existence of a minimal-cardinality pendant subset contained in a given pendant set `U₀`. -/
private lemma exists_minimal_pendant {H : SimpleGraph V} {W U₀ : Finset V}
    (hU₀ : Pendant H W U₀) :
    ∃ U : Finset V, Pendant H W U ∧ U ⊆ U₀ ∧
      ∀ K : Finset V, Pendant H W K → K ⊆ U → U.card ≤ K.card := by
  classical
  let S : Finset (Finset V) := U₀.powerset.filter (fun K => Pendant H W K)
  have hS_ne : S.Nonempty := ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U₀, hU₀⟩⟩
  obtain ⟨U, hUS, hUmin⟩ := Finset.exists_min_image S Finset.card hS_ne
  have hUp : Pendant H W U := (Finset.mem_filter.mp hUS).2
  have hUsub : U ⊆ U₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hUS).1
  refine ⟨U, hUp, hUsub, fun K hKp hKU => ?_⟩
  exact hUmin K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hKU.trans hUsub), hKp⟩)

/-- Removing a single vertex from a cut-vertex-free component leaves it connected. -/
private lemma compSet_erase_connected {H : SimpleGraph V}
    (hcut : ∀ u v w : V, H.Reachable u v → H.Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        (H.induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩)
    (u : V) :
    ConnectedSet H ((compSet H u).erase u) := by
  intro x hx y hy
  have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
  have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
  have hxD : H.Reachable u x := mem_compSet.mp (Finset.mem_erase.mp hx).2
  have hyD : H.Reachable u y := mem_compSet.mp (Finset.mem_erase.mp hy).2
  obtain ⟨p⟩ := hcut u x y hxD hyD hxu hyu
  have hmap : ∀ {c d : {z : V | z ≠ u}}
      (q : (H.induce {z : V | z ≠ u}).Walk c d)
      (hc : H.Reachable u c.1) (hd : H.Reachable u d.1),
        (H.induce (((compSet H u).erase u : Finset V) : Set V)).Reachable
          ⟨c.1, Finset.mem_erase.mpr ⟨c.2, mem_compSet.mpr hc⟩⟩
          ⟨d.1, Finset.mem_erase.mpr ⟨d.2, mem_compSet.mpr hd⟩⟩ := by
    intro c d q hc hd
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b e hadj r ih =>
      have hadjH : H.Adj a.1 b.1 := hadj
      have hb : H.Reachable u b.1 := hc.trans hadjH.reachable
      have hstep : (H.induce (((compSet H u).erase u : Finset V) : Set V)).Adj
          ⟨a.1, Finset.mem_erase.mpr ⟨a.2, mem_compSet.mpr hc⟩⟩
          ⟨b.1, Finset.mem_erase.mpr ⟨b.2, mem_compSet.mpr hb⟩⟩ := hadjH
      exact hstep.reachable.trans (ih hb hd)
  exact hmap p hxD hyD

/-- Key step of Lemma 5.2: given black set `B ⊂ univ` preserving white-connectivity in every
component of every `G d`, find a white vertex `u ∉ B` whose coloring preserves white-connectivity
and gives a black neighbor in every component containing `u` that already has a black vertex. -/
private lemma choose_next_white {n : ℕ} (G : Fin n → SimpleGraph V)
    (hmono : ∀ (i j : Fin n), i ≤ j → G j ≤ G i)
    (hcut : ∀ (d : Fin n) (u v w : V),
      (G d).Reachable u v → (G d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((G d).induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩)
    (B : Finset V) (hwhite_ne : (Finset.univ \ B).Nonempty)
    (hinv : ∀ (d : Fin n) (r : V), ConnectedSet (G d) (compSet (G d) r \ B)) :
    ∃ u : V, u ∉ B ∧
      (∀ (d : Fin n) (r : V), ConnectedSet (G d) (compSet (G d) r \ insert u B)) ∧
      (∀ (d : Fin n), (∃ b ∈ B, (G d).Reachable u b) → ∃ b ∈ B, (G d).Adj u b) := by
  classical
  have hstep_chain : ∀ k : ℕ, k ≤ n →
      (∃ u : V, u ∉ B ∧
        (∀ (d : Fin n), ConnectedSet (G d) ((compSet (G d) u \ B).erase u)) ∧
        (∀ (d : Fin n), (∃ b ∈ B, (G d).Reachable u b) → ∃ b ∈ B, (G d).Adj u b)) ∨
      (∃ (uk : V) (Uk : Finset V),
        uk ∈ Uk ∧ Uk ⊆ Finset.univ \ B ∧
        (k = 0 → Uk = Finset.univ \ B) ∧
        (∀ (d : Fin n), d.1 < k →
          Uk ⊆ compSet (G d) uk \ B ∧
          (∀ (x : V), x ∈ Uk → ConnectedSet (G d) ((compSet (G d) uk \ B).erase x))) ∧
        (∀ (hk : 0 < k) (hk' : k - 1 < n),
          Pendant (G ⟨k - 1, hk'⟩) (compSet (G ⟨k - 1, hk'⟩) uk \ B) Uk ∧
          ∃ b ∈ B, (G ⟨k - 1, hk'⟩).Adj uk b)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨u₀, hu₀⟩ := hwhite_ne
      right
      refine ⟨u₀, Finset.univ \ B, hu₀, Finset.Subset.refl _, fun _ => rfl, ?_, ?_⟩
      · intro d hd
        exact absurd hd (Nat.not_lt_zero d.1)
      · intro hk
        exact absurd hk (Nat.not_lt_zero 0)
    | succ k ih =>
      intro hkn
      rcases ih (Nat.le_of_succ_le hkn) with hstop | ⟨uk, Uk, huk_mem, hUk_white, hUk_zero, hUk_prev, hUk_top⟩
      · exact Or.inl hstop
      · let dk : Fin n := ⟨k, hkn⟩
        let Dk := compSet (G dk) uk
        let Wk := Dk \ B
        by_cases hhas_blk : ∃ b ∈ Dk, b ∈ B
        · have huk_Wk : uk ∈ Wk := Finset.mem_sdiff.mpr
            ⟨mem_compSet.mpr (SimpleGraph.Reachable.refl _), (Finset.mem_sdiff.mp (hUk_white huk_mem)).2⟩
          have hUkWk_pend : Pendant (G dk) Wk (Uk ∩ Wk) := by
            refine ⟨⟨uk, Finset.mem_inter.mpr ⟨huk_mem, huk_Wk⟩⟩, Finset.inter_subset_right, ?_⟩
            cases k with
            | zero =>
              intro x₁ hx₁
              exfalso
              have hx₁W : x₁ ∈ Wk := (Finset.mem_sdiff.mp hx₁).1
              have hx₁Uk : x₁ ∈ Uk := by
                rw [hUk_zero rfl]
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁, (Finset.mem_sdiff.mp hx₁W).2⟩
              exact (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mpr ⟨hx₁Uk, hx₁W⟩)
            | succ k' =>
              intro x₁ hx₁ x₂ hx₂ ⟨y₁, hy₁, hadj₁⟩ ⟨y₂, hy₂, hadj₂⟩
              have hk'n : k' < n := Nat.lt_trans (Nat.lt_succ_self k') hkn
              let dp : Fin n := ⟨k', hk'n⟩
              have hle : G dk ≤ G dp := hmono dp dk (Nat.le_succ k')
              have hUk_pend : Pendant (G dp) (compSet (G dp) uk \ B) Uk :=
                (hUk_top (Nat.succ_pos k') hk'n).1
              have hWk_sub : Wk ⊆ compSet (G dp) uk \ B :=
                Finset.sdiff_subset_sdiff (compSet_mono hle uk) (Finset.Subset.refl B)
              have hx₁' : x₁ ∈ (compSet (G dp) uk \ B) \ Uk := by
                refine Finset.mem_sdiff.mpr ⟨hWk_sub (Finset.mem_sdiff.mp hx₁).1, ?_⟩
                intro h
                exact (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hx₁).1⟩)
              have hx₂' : x₂ ∈ (compSet (G dp) uk \ B) \ Uk := by
                refine Finset.mem_sdiff.mpr ⟨hWk_sub (Finset.mem_sdiff.mp hx₂).1, ?_⟩
                intro h
                exact (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hx₂).1⟩)
              exact hUk_pend.2.2 x₁ hx₁' x₂ hx₂'
                ⟨y₁, (Finset.mem_inter.mp hy₁).1, hle hadj₁⟩
                ⟨y₂, (Finset.mem_inter.mp hy₂).1, hle hadj₂⟩
          obtain ⟨U', hU'_pend, hU'_sub, hU'_min⟩ := exists_minimal_pendant hUkWk_pend
          have hprop : ∃ b ∈ Dk, b ∉ Wk := by
            obtain ⟨b, hbD, hbB⟩ := hhas_blk
            exact ⟨b, hbD, fun h => (Finset.mem_sdiff.mp h).2 hbB⟩
          obtain ⟨u', hu'_mem, b', hb', hadj'⟩ :=
            pendant_has_external_neighbor (hcut dk) Finset.sdiff_subset hprop hU'_pend
          have hb'_B : b' ∈ B := by
            have hb'D := (Finset.mem_sdiff.mp hb').1
            have hb'W := (Finset.mem_sdiff.mp hb').2
            by_contra hb'nB
            exact hb'W (Finset.mem_sdiff.mpr ⟨hb'D, hb'nB⟩)
          have hU'_Uk : U' ⊆ Uk := hU'_sub.trans Finset.inter_subset_left
          have hU'_Wk : U' ⊆ Wk := hU'_sub.trans Finset.inter_subset_right
          have hdk_eq : compSet (G dk) u' = Dk :=
            compSet_eq_of_reachable (mem_compSet.mp (Finset.mem_sdiff.mp (hU'_Wk hu'_mem)).1).symm
          right
          refine ⟨u', U', hu'_mem, hU'_Uk.trans hUk_white, fun h => absurd h (Nat.succ_ne_zero k), ?_, ?_⟩
          · intro d hd
            by_cases hlt : d.1 < k
            · obtain ⟨hprev_sub, hprev_er⟩ := hUk_prev d hlt
              have hcomp_eq : compSet (G d) u' = compSet (G d) uk :=
                compSet_eq_of_reachable (mem_compSet.mp (Finset.mem_sdiff.mp (hprev_sub (hU'_Uk hu'_mem))).1).symm
              rw [hcomp_eq]
              exact ⟨hU'_Uk.trans hprev_sub, fun x hx => hprev_er x (hU'_Uk hx)⟩
            · have hdeq : d = dk := Fin.ext (show d.1 = k by omega)
              subst hdeq
              rw [hdk_eq]
              exact ⟨hU'_Wk, fun x hx => pendant_erase_connected (hinv dk uk) hU'_pend hU'_min hx⟩
          · intro _ _
            change Pendant (G dk) (compSet (G dk) u' \ B) U' ∧ ∃ b ∈ B, (G dk).Adj u' b
            rw [hdk_eq]
            exact ⟨hU'_pend, ⟨b', hb'_B, hadj'⟩⟩
        · left
          have huk_nB : uk ∉ B := (Finset.mem_sdiff.mp (hUk_white huk_mem)).2
          refine ⟨uk, huk_nB, ?_, ?_⟩
          · intro d
            by_cases hlt : d.1 < k
            · exact (hUk_prev d hlt).2 uk huk_mem
            · have hle : G d ≤ G dk := hmono dk d (Nat.le_of_not_lt hlt)
              have hno_blk_d : compSet (G d) uk \ B = compSet (G d) uk := by
                ext z
                simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
                intro hz hzB
                exact hhas_blk ⟨z, compSet_mono hle uk hz, hzB⟩
              rw [hno_blk_d]
              exact compSet_erase_connected (hcut d) uk
          · intro d ⟨b, hbB, hreach⟩
            by_cases hlt : d.1 < k
            · have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
              have hk1 : k - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkn
              obtain ⟨b', hb'B, hadj'⟩ := (hUk_top hk_pos hk1).2
              have hle : G ⟨k - 1, hk1⟩ ≤ G d := hmono d ⟨k - 1, hk1⟩ (Fin.le_def.mpr (by dsimp; omega))
              exact ⟨b', hb'B, hle hadj'⟩
            · exfalso
              have hle : G d ≤ G dk := hmono dk d (Nat.le_of_not_lt hlt)
              exact hhas_blk ⟨b, compSet_mono hle uk (mem_compSet.mpr hreach), hbB⟩
  -- Extract `u` from `hstep_chain n (le_refl n)`
  have hu_ex : ∃ u : V, u ∉ B ∧
      (∀ (d : Fin n), ConnectedSet (G d) ((compSet (G d) u \ B).erase u)) ∧
      (∀ (d : Fin n), (∃ b ∈ B, (G d).Reachable u b) → ∃ b ∈ B, (G d).Adj u b) := by
    rcases hstep_chain n (le_refl n) with hstop | ⟨un, Un, hun_mem, hUn_white, _, hUn_prev, hUn_top⟩
    · exact hstop
    · refine ⟨un, (Finset.mem_sdiff.mp (hUn_white hun_mem)).2, ?_, ?_⟩
      · intro d
        exact (hUn_prev d d.2).2 un hun_mem
      · intro d _
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
        have hn1 : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
        obtain ⟨b', hb'B, hadj'⟩ := (hUn_top hn_pos hn1).2
        have hle : G ⟨n - 1, hn1⟩ ≤ G d := hmono d ⟨n - 1, hn1⟩ (Fin.le_def.mpr (by dsimp; omega))
        exact ⟨b', hb'B, hle hadj'⟩
  obtain ⟨u, huB, hu_conn, hu_blk⟩ := hu_ex
  refine ⟨u, huB, ?_, hu_blk⟩
  intro d r
  by_cases hur : u ∈ compSet (G d) r
  · have hcomp : compSet (G d) r = compSet (G d) u :=
      compSet_eq_of_reachable (mem_compSet.mp hur)
    rw [hcomp]
    have hsdiff : compSet (G d) u \ insert u B = (compSet (G d) u \ B).erase u := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    rw [hsdiff]
    exact hu_conn d
  · have hsdiff : compSet (G d) r \ insert u B = compSet (G d) r \ B := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hz, _, hzB⟩; exact ⟨hz, hzB⟩
      · rintro ⟨hz, hzB⟩
        exact ⟨hz, fun hzu => hur (hzu ▸ hz), hzB⟩
    rw [hsdiff]
    exact hinv d r

/-- Main theorem (Lemma 5.2): Simultaneous `st`-ordering of a nested chain of cut-vertex-free
finite simple graphs. -/
theorem simultaneous_st_order {n : ℕ} (G : Fin n → SimpleGraph V)
    (hmono : ∀ (i j : Fin n), i ≤ j → G j ≤ G i)
    (hcut : ∀ (d : Fin n) (u v w : V),
      (G d).Reachable u v → (G d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((G d).induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ (d : Fin n) (u : V),
        ((∃ v : V, (G d).Reachable u v ∧ ord v < ord u) →
          ∃ v : V, (G d).Adj u v ∧ ord v < ord u) ∧
        ((∃ v : V, (G d).Reachable u v ∧ ord u < ord v) →
          ∃ v : V, (G d).Adj u v ∧ ord u < ord v) := by
  classical
  -- Build by induction on `k ≤ Fintype.card V` a nodup list `L` of length `k`
  have hbuild : ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ L : List V, L.length = k ∧ L.Nodup ∧
        (∀ (d : Fin n) (r : V), ConnectedSet (G d) (compSet (G d) r \ L.toFinset)) ∧
        (∀ (d : Fin n) (i : Fin L.length),
          ((∃ j : Fin L.length, j < i ∧ (G d).Reachable (L.get i) (L.get j)) →
            ∃ j : Fin L.length, j < i ∧ (G d).Adj (L.get i) (L.get j)) ∧
          ((∃ w : V, (G d).Reachable (L.get i) w ∧ ∀ j : Fin L.length, j ≤ i → L.get j ≠ w) →
            ∃ w : V, (G d).Adj (L.get i) w ∧ ∀ j : Fin L.length, j ≤ i → L.get j ≠ w)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], rfl, List.nodup_nil, ?_, fun d i => Fin.elim0 i⟩
      intro d r
      rw [List.toFinset_nil, Finset.sdiff_empty]
      intro x hx y hy
      obtain ⟨p⟩ := (mem_compSet.mp hx).symm.trans (mem_compSet.mp hy)
      have hmap : ∀ {a b : V} (q : (G d).Walk a b)
          (ha : (G d).Reachable r a) (hb : (G d).Reachable r b),
          ((G d).induce (compSet (G d) r : Set V)).Reachable
            ⟨a, mem_compSet.mpr ha⟩ ⟨b, mem_compSet.mpr hb⟩ := by
        intro a b q ha hb
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ x₃ hadj t ih =>
          have hx₂ : (G d).Reachable r x₂ := ha.trans hadj.reachable
          have hstep : ((G d).induce (compSet (G d) r : Set V)).Adj
              ⟨x₁, mem_compSet.mpr ha⟩ ⟨x₂, mem_compSet.mpr hx₂⟩ := hadj
          exact hstep.reachable.trans (ih hx₂ hb)
      exact hmap p (mem_compSet.mp hx) (mem_compSet.mp hy)
    | succ k ih =>
      intro hk
      obtain ⟨L, hlen, hnodup, hinv, hprops⟩ := ih (Nat.le_of_succ_le hk)
      have hcard_lt : L.toFinset.card < Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
        exact hk
      have hwhite_ne : (Finset.univ \ L.toFinset).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle : Fintype.card V ≤ L.toFinset.card := by
          simpa using Finset.card_le_card hempty
        omega
      obtain ⟨u, hu_notB, hinv', hu_blk⟩ := choose_next_white G hmono hcut L.toFinset hwhite_ne hinv
      have hu_notL : u ∉ L := fun h => hu_notB (List.mem_toFinset.mpr h)
      let L' := L ++ [u]
      have hlen' : L'.length = k + 1 := by simp [L', hlen]
      have hnodup' : L'.Nodup := List.nodup_append.mpr
        ⟨hnodup, List.nodup_singleton u, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hu_notL (h ▸ ha)⟩
      have htoFinset' : L'.toFinset = insert u L.toFinset := by
        ext x
        simp [L', or_comm]
      refine ⟨L', hlen', hnodup', by rw [htoFinset']; exact hinv', ?_⟩
      intro d i
      have hget_lt : ∀ (j : Fin L'.length) (hj : j.1 < L.length), L'.get j = L.get ⟨j.1, hj⟩ := by
        intro j hj
        simp only [L', List.get_eq_getElem]
        exact List.getElem_append_left hj
      have hget_last : ∀ (j : Fin L'.length), j.1 = L.length → L'.get j = u := by
        intro j hj
        simp only [L', List.get_eq_getElem]
        rw [List.getElem_append_right (Nat.le_of_eq hj.symm)]
        simp [hj]
      by_cases hi : i.1 < L.length
      · -- Old vertex `i < L.length`
        let i₀ : Fin L.length := ⟨i.1, hi⟩
        have hgi : L'.get i = L.get i₀ := hget_lt i hi
        rw [hgi]
        constructor
        · rintro ⟨j, hji, hreach⟩
          have hj : j.1 < L.length := Nat.lt_trans hji hi
          rw [hget_lt j hj] at hreach
          obtain ⟨j₀, hj₀lt, hadj⟩ := (hprops d i₀).1 ⟨⟨j.1, hj⟩, hji, hreach⟩
          refine ⟨⟨j₀.1, by rw [List.length_append, List.length_singleton]; omega⟩, hj₀lt, ?_⟩
          rw [hget_lt ⟨j₀.1, by rw [List.length_append, List.length_singleton]; omega⟩ j₀.2]
          exact hadj
        · rintro ⟨w, hreach, hnot_le⟩
          have hnot_le₀ : ∀ j : Fin L.length, j ≤ i₀ → L.get j ≠ w := by
            intro j hji
            let j' : Fin L'.length := ⟨j.1, by rw [List.length_append, List.length_singleton]; omega⟩
            have := hnot_le j' hji
            rwa [hget_lt j' j.2] at this
          obtain ⟨w', hadj, hw'_not_le₀⟩ := (hprops d i₀).2 ⟨w, hreach, hnot_le₀⟩
          refine ⟨w', hadj, fun j hji => ?_⟩
          have hj : j.1 < L.length := Nat.lt_of_le_of_lt hji hi
          rw [hget_lt j hj]
          exact hw'_not_le₀ ⟨j.1, hj⟩ hji
      · -- New vertex `i = L.length`, `L'.get i = u`
        have hi_eq : i.1 = L.length := by
          have := i.2
          simp [L'] at this
          omega
        rw [hget_last i hi_eq]
        constructor
        · rintro ⟨j, hji, hreach⟩
          have hj : j.1 < L.length := by omega
          rw [hget_lt j hj] at hreach
          have hmemB : L.get ⟨j.1, hj⟩ ∈ L.toFinset := List.mem_toFinset.mpr (List.get_mem L _)
          obtain ⟨b, hbB, hadj⟩ := hu_blk d ⟨L.get ⟨j.1, hj⟩, hmemB, hreach⟩
          obtain ⟨j₀, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hbB)
          refine ⟨⟨j₀.1, by rw [List.length_append, List.length_singleton]; omega⟩, by change j₀.1 < i.1; omega, ?_⟩
          rw [hget_lt ⟨j₀.1, by rw [List.length_append, List.length_singleton]; omega⟩ j₀.2]
          exact hadj
        · rintro ⟨w, hreach, hnot_le⟩
          have hw_notB : w ∉ L.toFinset := by
            intro hwB
            obtain ⟨j₀, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hwB)
            let j' : Fin L'.length := ⟨j₀.1, by rw [List.length_append, List.length_singleton]; omega⟩
            have hle : j' ≤ i := by change j₀.1 ≤ i.1; omega
            have hne := hnot_le j' hle
            rw [hget_lt j' j₀.2] at hne
            exact hne rfl
          have hwu : w ≠ u := by
            intro h
            exact hnot_le i (le_refl i) (hget_last i hi_eq ▸ h.symm)
          -- Both `u` and `w` are in `compSet (G d) u \ L.toFinset`, which is connected by `hinv`!
          have huW : u ∈ compSet (G d) u \ L.toFinset :=
            Finset.mem_sdiff.mpr ⟨mem_compSet.mpr (SimpleGraph.Reachable.refl _), hu_notB⟩
          have hwW : w ∈ compSet (G d) u \ L.toFinset :=
            Finset.mem_sdiff.mpr ⟨mem_compSet.mpr hreach, hw_notB⟩
          obtain ⟨p⟩ := hinv d u u huW w hwW
          cases p with
          | nil => exact absurd rfl hwu
          | @cons _ v _ hadj _ =>
            refine ⟨v.1, hadj, fun j hji => ?_⟩
            by_cases hj : j.1 < L.length
            · rw [hget_lt j hj]
              intro heq
              exact (Finset.mem_sdiff.mp v.2).2 (heq ▸ List.mem_toFinset.mpr (List.get_mem L _))
            · have hjeq : j.1 = L.length := by
                have := j.2
                simp [L'] at this
                omega
              rw [hget_last j hjeq]
              exact fun h => hadj.ne (Subtype.ext h)
  obtain ⟨L, hlen, hnodup, _, hprops⟩ := hbuild (Fintype.card V) (le_refl _)
  have hget_inj : Function.Injective L.get := List.nodup_iff_injective_get.mp hnodup
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) => L.get (i.cast hlen.symm)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro i j h
    have := hget_inj h
    exact Fin.ext (congrArg (fun x : Fin L.length => x.1) this)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ hbij
  let ord : V ≃ Fin (Fintype.card V) := e.symm
  refine ⟨ord, fun d u => ?_⟩
  let i : Fin L.length := (ord u).cast hlen.symm
  have hgi : L.get i = u := by
    change e (ord u) = u
    exact e.apply_symm_apply u
  have hord_get : ∀ j : Fin L.length, ord (L.get j) = j.cast hlen := by
    intro j
    apply e.injective
    rw [e.apply_symm_apply]
    change L.get ((j.cast hlen).cast hlen.symm) = L.get j
    simp
  constructor
  · rintro ⟨v, hreach, hvlt⟩
    let j : Fin L.length := (ord v).cast hlen.symm
    have hgj : L.get j = v := e.apply_symm_apply v
    have hji : j < i := hvlt
    rw [← hgi, ← hgj] at hreach
    obtain ⟨j', hj'lt, hadj⟩ := (hprops d i).1 ⟨j, hji, hreach⟩
    rw [hgi] at hadj
    refine ⟨L.get j', hadj, ?_⟩
    rw [hord_get j']
    exact hj'lt
  · rintro ⟨v, hreach, hvgt⟩
    rw [← hgi] at hreach
    have hnot_le : ∀ j : Fin L.length, j ≤ i → L.get j ≠ v := by
      intro j hji heq
      have hord_eq : ord v = j.cast hlen := by rw [← heq, hord_get j]
      have h1 : ord v ≤ ord u := by
        rw [hord_eq]
        exact hji
      exact not_lt_of_ge h1 hvgt
    obtain ⟨w, hadj, hw_not_le⟩ := (hprops d i).2 ⟨v, hreach, hnot_le⟩
    rw [hgi] at hadj
    refine ⟨w, hadj, ?_⟩
    by_contra hnotlt
    have hle : (ord w).cast hlen.symm ≤ i := not_lt.mp hnotlt
    exact hw_not_le ((ord w).cast hlen.symm) hle (e.apply_symm_apply w)

end GraphHelpers

end OMA.P_mo_265770_R1_H2

theorem OMA.solution : OMA.R_mo_265770_R1.H2 := by
  intro V _ _ n G hmono hcut
  exact OMA.P_mo_265770_R1_H2.simultaneous_st_order G hmono hcut
