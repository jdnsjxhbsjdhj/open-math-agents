import OMAStatements.S_fewest_connected_induced_subgraphs_cut_vertices
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace CutGraph
open SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} (G : SimpleGraph V)
set_option maxHeartbeats 1000000 in
theorem ZnL {u v : V} (p : G.Walk u v) (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y:=by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab q ih =>
    by_cases h : b ∈ S
    · exact ih h hv
    · exact ⟨a,hu,b,h,hab⟩
theorem Zcq (h : G.Connected) (S : Set V)
    (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y:=by
  obtain ⟨u,hu⟩:=hs
  obtain ⟨v,hv⟩:=ht
  obtain ⟨p⟩:=h.preconnected u v
  exact ZnL G p S hu hv
theorem Zmf (v : V) : (G.induce ({v}:Set V)).Connected:=by
  constructor
  · exact Preconnected.of_subsingleton
variable [Fintype V] [DecidableEq V]
def Zcj (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun T => T.Nonempty ∧ (G.induce (T : Set V)).Connected
def Zlx (S : Finset V) (v : V) : Finset (Finset V) :=
  (Zcj G S).filter fun T => v ∈ T
theorem Zhn {S T : Finset V} :
    T ∈ Zcj G S ↔ T ⊆ S ∧ T.Nonempty ∧ (G.induce (T:Set V)).Connected:=by
  simp [Zcj]
theorem Zhx {S T : Finset V} {v : V} :
    T ∈ Zlx G S v ↔ (T ⊆ S ∧ T.Nonempty ∧ (G.induce (T:Set V)).Connected) ∧ v ∈ T:=by
  simp [Zlx,Zhn]
theorem Zcm {S T : Finset V} (h : S ⊆ T) :
    Zcj G S ⊆ Zcj G T:=by
  intro U hU
  rw [Zhn] at hU ⊢
  exact ⟨hU.1.trans h,hU.2⟩
theorem Zcr {S : Finset V} {v w : V} (hS : (G.induce (S:Set V)).Connected)
    (hw : w ∈ S) (ha : G.Adj w v) :
    (G.induce ((insert v S : Finset V):Set V)).Connected:=by
  have h:=G.connected_induce_union hS.preconnected (Zmf G v).preconnected
    (show w ∈ (S:Set V) by exact hw) (show v ∈ ({v}:Set V) by simp) ha
  rw [Finset.coe_insert,← Set.union_singleton]
  exact h
set_option maxHeartbeats 1000000 in
theorem Zdw {S T : Finset V} (hT : (G.induce (T:Set V)).Connected)
    (hS : (G.induce (S:Set V)).Connected) (hs : S.Nonempty) (hST : S ⊆ T)
    (hlt : S.card< T.card) :
    ∃ v ∈ T, v ∉ S ∧ (G.induce ((insert v S:Finset V):Set V)).Connected:=by
  classical
  let P : Set (T:Set V):={x|x.val ∈ S}
  have hP : P.Nonempty:=by
    obtain ⟨x,hx⟩:=hs
    exact ⟨⟨x,hST hx⟩,hx⟩
  have hPc : Pᶜ.Nonempty:=by
    have hn : ¬ T ⊆ S:=fun h => (not_le_of_gt hlt) (Finset.card_le_card h)
    obtain ⟨y,hy,hys⟩:=Finset.not_subset.mp hn
    exact ⟨⟨y,hy⟩,hys⟩
  obtain ⟨x,hx,y,hy,hadj⟩:=Zcq (G.induce (T:Set V)) hT P hP hPc
  exact ⟨y.val,y.property,hy,Zcr G hS hx hadj⟩
set_option maxHeartbeats 1000000 in
theorem Zdk {T : Finset V} (hT : (G.induce (T:Set V)).Connected)
    {v : V} (hv : v ∈ T) (k : ℕ) (hk : 1≤ k) (hkT : k≤ T.card) :
    ∃ S : Finset V, S⊆T ∧ v∈S ∧ S.card=k ∧ (G.induce (S:Set V)).Connected:=by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k=0
    · subst k
      refine ⟨{v},?_,by simp,by simp,?_⟩
      · exact Finset.singleton_subset_iff.mpr hv
      · rw [Finset.coe_singleton]
        exact Zmf G v
    · obtain ⟨S,hST,hvS,hSk,hS⟩:=ih (by omega) (by omega)
      obtain ⟨w,hw,hws,hnew⟩:=Zdw G hT hS ⟨v,hvS⟩ hST (by omega)
      exact ⟨insert w S,Finset.insert_subset_iff.mpr ⟨hw,hST⟩,Finset.mem_insert_of_mem hvS,by simp [Finset.card_insert_of_notMem hws,hSk],hnew⟩
set_option maxHeartbeats 1000000 in
theorem ZlE {T : Finset V} (hT : (G.induce (T:Set V)).Connected)
    {v : V} (hv : v∈T) : T.card ≤ (Zlx G T v).card:=by
  classical
  have hsub : Finset.Icc 1 T.card ⊆ (Zlx G T v).image Finset.card:=by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨S,hST,hvS,hSk,hS⟩:=Zdk G hT hv k hk.1 hk.2
    exact Finset.mem_image.mpr ⟨S,(Zhx G).mpr ⟨⟨hST,⟨v,hvS⟩,hS⟩,hvS⟩,hSk⟩
  have hc:=Finset.card_le_card hsub
  have hI : (Finset.Icc 1 T.card).card=T.card:=by simp
  rw [hI] at hc
  exact hc.trans Finset.card_image_le
set_option maxHeartbeats 1000000 in
theorem Zcn (T : Finset V) (hT : (G.induce (T:Set V)).Connected) :
    T.card*(T.card+1) ≤ 2*(Zcj G T).card:=by
  classical
  generalize hn : T.card=n
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n=0
    · have hne : T.Nonempty:=Finset.card_pos.mp (by omega)
      obtain ⟨v,hv⟩:=hne
      have h:=ZlE G hT hv
      have hs : Zlx G T v ⊆ Zcj G T:=Finset.filter_subset _ _
      have hh:=h.trans (Finset.card_le_card hs)
      subst n
      norm_num at hn ⊢
      exact Finset.card_pos.mp (by omega)
    · obtain ⟨r,hr⟩:=Finset.card_pos.mp (show 0< T.card by omega)
      obtain ⟨S,hST,hrS,hSn,hS⟩:=Zdk G hT hr n (by omega) (by omega)
      have hind:=ih S hS hSn
      have hnsub : ¬ T⊆S:=fun h => (not_le_of_gt (show S.card< T.card by omega)) (Finset.card_le_card h)
      obtain ⟨v,hv,hvs⟩:=Finset.not_subset.mp hnsub
      have hvroot:=ZlE G hT hv
      have hd : Disjoint (Zcj G S) (Zlx G T v):=by
        rw [Finset.disjoint_left]
        intro U hU hV
        exact hvs (((Zhn G).mp hU).1 ((Zhx G).mp hV).2)
      have hsub : Zcj G S ∪ Zlx G T v ⊆ Zcj G T :=
        Finset.union_subset (Zcm G hST) (Finset.filter_subset _ _)
      have hcard:=Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hcard
      rw [hn] at hvroot
      nlinarith
end
end CutGraph
namespace CutGraph
open SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} (G : SimpleGraph V)
theorem ZjY {W : Type*} (K : SimpleGraph W) (f : V → W)
    (hf : ∀ x y, G.Adj x y → K.Reachable (f x) (f y)) {x y : V}
    (hr : G.Reachable x y) : K.Reachable (f x) (f y):=by
  obtain ⟨p⟩:=hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih => exact (hf a b hab).trans ih
variable [Fintype V] [DecidableEq V]
structure Split (A B : Finset V) (v : V) : Prop where
  cover : A ∪ B = Finset.univ
  inter : A ∩ B = {v}
  nocross : ∀ x ∈ A, ∀ y ∈ B, x ≠ v → y ≠ v → ¬G.Adj x y
theorem Split.ZlL {A B : Finset V} {v : V} (h : Split G A B v) : v ∈ A:=by
  have hv : v ∈ A ∩ B:=by simp [h.inter]
  exact (Finset.mem_inter.mp hv).1
theorem Split.ZlT {A B : Finset V} {v : V} (h : Split G A B v) : v ∈ B:=by
  have hv : v ∈ A ∩ B:=by simp [h.inter]
  exact (Finset.mem_inter.mp hv).2
theorem Split.mem_or {A B : Finset V} {v : V} (h : Split G A B v) (x : V) : x∈A ∨ x∈B:=by
  have hx : x ∈ A ∪ B:=by simp [h.cover]
  exact Finset.mem_union.mp hx
theorem Split.Zdi {A B : Finset V} {v : V} (h : Split G A B v) {x : V}
    (ha : x∈A) (hb : x∈B) : x=v:=by
  have hx : x∈A∩B:=Finset.mem_inter.mpr ⟨ha,hb⟩
  simpa [h.inter] using hx
theorem Split.symm {A B : Finset V} {v : V} (h : Split G A B v) : Split G B A v:=by
  constructor
  · simpa [Finset.union_comm] using h.cover
  · simpa [Finset.inter_comm] using h.inter
  · intro x hx y hy hxv hyv ha
    exact h.nocross y hy x hx hyv hxv ha.symm
set_option maxHeartbeats 1000000 in
theorem Split.Zcs {A B S : Finset V} {v : V}
    (h : Split G A B v) (hv : v∈S) (hc : (G.induce (S:Set V)).Connected) :
    (G.induce ((S∩A:Finset V):Set V)).Connected:=by
  classical
  let K:=G.induce ((S∩A:Finset V):Set V)
  let f : ↥(S:Set V) → ↥((S∩A:Finset V):Set V):=fun x =>
    if hx : x.val∈A then ⟨x.val,Finset.mem_inter.mpr ⟨x.property,hx⟩⟩
    else ⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩
  have hfix (x : ↥((S∩A:Finset V):Set V)) :
      f ⟨x.val,(Finset.mem_inter.mp x.property).1⟩ = x:=by
    dsimp [f]; split_ifs with hx
    · rfl
    · exact (hx (Finset.mem_inter.mp x.property).2).elim
  have hf : ∀ (x y : ↥(S:Set V)), (G.induce (S:Set V)).Adj x y → K.Reachable (f x) (f y):=by
    intro x y ha
    change G.Adj x.val y.val at ha
    dsimp [f]
    split_ifs with hx hy hy
    · exact SimpleGraph.Adj.reachable ha
    · have hyB : y.val∈B:=(h.mem_or G y.val).resolve_left hy
      have hyv : y.val≠v:=fun he => hy (he ▸ h.ZlL G)
      have hxv : x.val=v:=by
        by_contra hne
        exact h.nocross x.val hx y.val hyB hne hyv ha
      have he : (⟨x.val,Finset.mem_inter.mpr ⟨x.property,hx⟩⟩ : ↥((S∩A:Finset V):Set V)) = ⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩:=Subtype.ext hxv
      rw [he]
    · have hxB : x.val∈B:=(h.mem_or G x.val).resolve_left hx
      have hxv : x.val≠v:=fun he => hx (he ▸ h.ZlL G)
      have hyv : y.val=v:=by
        by_contra hne
        exact h.nocross y.val hy x.val hxB hne hxv ha.symm
      have he : (⟨y.val,Finset.mem_inter.mpr ⟨y.property,hy⟩⟩ : ↥((S∩A:Finset V):Set V)) = ⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩:=Subtype.ext hyv
      rw [he]
    · exact SimpleGraph.Reachable.refl _
  letI : Nonempty ↥((S∩A:Finset V):Set V):=⟨⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩⟩
  constructor
  intro x y
  have hh:=ZjY (G.induce (S:Set V)) K f hf
      (hc.preconnected ⟨x.val,(Finset.mem_inter.mp x.property).1⟩ ⟨y.val,(Finset.mem_inter.mp y.property).1⟩)
  simpa only [hfix] using hh
theorem Split.Zct {A B S : Finset V} {v : V}
    (h : Split G A B v) (hv : v∈S) (hc : (G.induce (S:Set V)).Connected) :
    (G.induce ((S∩B:Finset V):Set V)).Connected :=
  h.symm.Zcs G hv hc
set_option maxHeartbeats 1000000 in
theorem Split.Zbf {A B S : Finset V} {v : V}
    (h : Split G A B v) (hv : v∉S) (hc : (G.induce (S:Set V)).Connected) :
    S⊆A ∨ S⊆B:=by
  by_contra! hh
  obtain ⟨x,hx,hxa⟩:=Finset.not_subset.mp hh.1
  obtain ⟨y,hy,hyb⟩:=Finset.not_subset.mp hh.2
  let P : Set (S:Set V):={z | z.val∈A}
  have hPa : P.Nonempty:=⟨⟨y,hy⟩,(h.mem_or G y).resolve_right hyb⟩
  have hPb : Pᶜ.Nonempty:=⟨⟨x,hx⟩,hxa⟩
  obtain ⟨p,hp,q,hq,ha⟩:=Zcq (G.induce (S:Set V)) hc P hPa hPb
  have hqB : q.val∈B:=(h.mem_or G q.val).resolve_left hq
  exact h.nocross p.val hp q.val hqB (fun he => hv (he ▸ p.property))
    (fun he => hv (he ▸ q.property)) ha
def ZaY (A : Finset V) (v : V) : Finset (Finset V) :=
  (Zcj G A).filter fun S => v∉S
set_option maxHeartbeats 1000000 in
theorem ZbN (A : Finset V) (v : V) :
    (Zcj G A).card=(ZaY G A v).card+(Zlx G A v).card:=by
  unfold ZaY Zlx
  have hd : Disjoint ((Zcj G A).filter fun S => v∉S) ((Zcj G A).filter fun S => v∈S):=by
    rw [Finset.disjoint_left]
    intro S hs ht
    exact (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext S
  simp
  tauto
set_option maxHeartbeats 1000000 in
theorem Split.Zbc {A B : Finset V} {v : V} (h : Split G A B v) :
    ZaY G Finset.univ v=ZaY G A v ∪ ZaY G B v:=by
  ext S
  simp only [ZaY,Finset.mem_filter,Finset.mem_union,Zhn,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨⟨hne,hc⟩,hv⟩
    rcases h.Zbf G hv hc with hs|hs
    · exact Or.inl ⟨⟨hs,hne,hc⟩,hv⟩
    · exact Or.inr ⟨⟨hs,hne,hc⟩,hv⟩
  · rintro (⟨⟨_,hne,hc⟩,hv⟩|⟨⟨_,hne,hc⟩,hv⟩) <;> exact ⟨⟨hne,hc⟩,hv⟩
theorem Split.Zbd {A B : Finset V} {v : V} (h : Split G A B v) :
    Disjoint (ZaY G A v) (ZaY G B v):=by
  rw [Finset.disjoint_left]
  intro S hs ht
  simp only [ZaY,Finset.mem_filter,Zhn] at hs ht
  obtain ⟨x,hx⟩:=hs.1.2.1
  exact hs.2 ((h.Zdi G (hs.1.1 hx) (ht.1.1 hx)) ▸ hx)
set_option maxHeartbeats 1000000 in
theorem Split.ZlJ {A B : Finset V} {v : V} (h : Split G A B v) :
    Zlx G Finset.univ v =
      ((Zlx G A v) ×ˢ (Zlx G B v)).image (fun p => p.1∪p.2):=by
  ext S
  rw [Finset.mem_image,Zhx]
  constructor
  · rintro ⟨⟨_,hne,hc⟩,hv⟩
    refine ⟨(S∩A,S∩B),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact (Zhx G).mpr ⟨⟨Finset.inter_subset_right,⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩,h.Zcs G hv hc⟩,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩
    · exact (Zhx G).mpr ⟨⟨Finset.inter_subset_right,⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlT G⟩⟩,h.Zct G hv hc⟩,Finset.mem_inter.mpr ⟨hv,h.ZlT G⟩⟩
    · change S∩A∪S∩B=S
      rw [← Finset.inter_union_distrib_left,h.cover,Finset.inter_univ]
  · rintro ⟨⟨P,Q⟩,hpq,rfl⟩
    rw [Finset.mem_product,Zhx,Zhx] at hpq
    rcases hpq with ⟨⟨⟨hPA,hPne,hP⟩,hvP⟩,⟨⟨hQB,hQne,hQ⟩,hvQ⟩⟩
    refine ⟨⟨Finset.subset_univ _,⟨v,Finset.mem_union_left _ hvP⟩,?_⟩,Finset.mem_union_left _ hvP⟩
    rw [Finset.coe_union]
    exact G.induce_union_connected hP.preconnected hQ.preconnected ⟨v,hvP,hvQ⟩
set_option maxHeartbeats 1000000 in
theorem Split.ZnC {A B P Q : Finset V} {v : V} (h : Split G A B v)
    (hPA : P⊆A) (hQB : Q⊆B) (hvP : v∈P) : (P∪Q)∩A=P:=by
  ext x
  simp only [Finset.mem_inter,Finset.mem_union]
  constructor
  · rintro ⟨hp|hq,ha⟩
    · exact hp
    · rw [h.Zdi G ha (hQB hq)]
      exact hvP
  · intro hp
    exact ⟨Or.inl hp,hPA hp⟩
set_option maxHeartbeats 1000000 in
theorem Split.ZlD {A B : Finset V} {v : V} (h : Split G A B v) :
    (Zlx G Finset.univ v).card=(Zlx G A v).card*(Zlx G B v).card:=by
  rw [h.ZlJ G,Finset.card_image_of_injOn]
  · exact Finset.card_product _ _
  · intro x hx y hy he
    rcases x with ⟨P,Q⟩
    rcases y with ⟨R,S⟩
    change (P,Q) ∈ (Zlx G A v ×ˢ Zlx G B v : Finset (Finset V × Finset V)) at hx
    change (R,S) ∈ (Zlx G A v ×ˢ Zlx G B v : Finset (Finset V × Finset V)) at hy
    rw [Finset.mem_product,Zhx,Zhx] at hx hy
    rcases hx with ⟨⟨hP,hvP⟩,⟨hQ,hvQ⟩⟩
    rcases hy with ⟨⟨hR,hvR⟩,⟨hS,hvS⟩⟩
    change P∪Q=R∪S at he
    have hp : P=R:=by
      have hh:=congrArg (fun T : Finset V => T∩A) he
      rw [h.ZnC G hP.1 hQ.1 hvP,h.ZnC G hR.1 hS.1 hvR] at hh
      exact hh
    have hq : Q=S:=by
      have hh:=congrArg (fun T : Finset V => T∩B) (show Q∪P=S∪R by simpa [Finset.union_comm] using he)
      rw [h.symm.ZnC G hQ.1 hP.1 hvQ,h.symm.ZnC G hS.1 hR.1 hvS] at hh
      exact hh
    exact Prod.ext hp hq
theorem Split.ZaZ {A B : Finset V} {v : V} (h : Split G A B v) :
    (ZaY G Finset.univ v).card=(ZaY G A v).card+(ZaY G B v).card:=by
  rw [h.Zbc G,Finset.card_union_of_disjoint (h.Zbd G)]
theorem Split.ZcQ {A B : Finset V} {v : V} (h : Split G A B v) :
    (Zcj G Finset.univ).card =
      (ZaY G A v).card+(ZaY G B v).card+
      (Zlx G A v).card*(Zlx G B v).card:=by
  rw [ZbN G _ v,h.ZlD G,h.ZaZ G]
set_option maxHeartbeats 1000000 in
theorem Zdo (v : V) (hG : G.Connected)
    (hcut : ¬(G.induce ({v}ᶜ:Set V)).Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ A B : Finset V, Split G A B v ∧
      (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < Fintype.card V ∧ B.card < Fintype.card V:=by
  classical
  let W : Set V:={v}ᶜ
  let K:=G.induce W
  have hother : ∃ x : V, x≠v:=by
    by_contra! hh
    have hs : Subsingleton V:=⟨fun x y => (hh x).trans (hh y).symm⟩
    have hp:=Fintype.card_le_one_iff_subsingleton.mpr hs
    omega
  letI : Nonempty W:=⟨⟨hother.choose,by simpa [W] using hother.choose_spec⟩⟩
  have hnp : ¬K.Preconnected:=by
    intro hp
    exact hcut ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp
  push Not at hnp
  obtain ⟨u,w,huw⟩:=hnp
  let P : V → Prop:=fun x => ∃ hx : x ∈ W, K.Reachable u ⟨x,hx⟩
  let A : Finset V:=insert v (Finset.univ.filter P)
  let B : Finset V:=insert v (Finset.univ.filter (fun x=>x≠v ∧ ¬P x))
  have huP : P u.val:=⟨u.property,Reachable.refl _⟩
  have hwP : ¬P w.val:=by
    rintro ⟨hw,hwR⟩
    exact huw hwR
  have huv : u.val≠v:=by
    have hh : u.val ∈ ({v}ᶜ:Set V):=u.property
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hh
  have hwv : w.val≠v:=by
    have hh : w.val ∈ ({v}ᶜ:Set V):=w.property
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hh
  have hsplit : Split G A B v:=by
    constructor
    · ext x; simp [A,B]; tauto
    · ext x; simp [A,B]; tauto
    · intro x hx y hy hxv hyv hadj
      have hxp : P x:=by simpa [A,hxv] using hx
      have hyn : ¬P y:=by simpa [B,hyv] using hy
      obtain ⟨hxw,hxu⟩:=hxp
      have hyw : y∈W:=by simpa [W] using hyv
      exact hyn ⟨hyw,hxu.trans (SimpleGraph.Adj.reachable (show K.Adj ⟨x,hxw⟩ ⟨y,hyw⟩ from hadj))⟩
  have hall : (G.induce ((Finset.univ : Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  have hA : (G.induce (A:Set V)).Connected:=by
    have h:=hsplit.Zcs G (S:=Finset.univ) (Finset.mem_univ v) hall
    rw [Finset.univ_inter] at h
    exact h
  have hB : (G.induce (B:Set V)).Connected:=by
    have h:=hsplit.Zct G (S:=Finset.univ) (Finset.mem_univ v) hall
    rw [Finset.univ_inter] at h
    exact h
  have huA : u.val∈A:=by simp [A,huP]
  have hwB : w.val∈B:=by simp [B,hwv,hwP]
  have hwA : w.val∉A:=by simp [A,hwv,hwP]
  have huB : u.val∉B:=by simp [B,huv,huP]
  have h2A : 2 ≤ A.card:=by
    have hh : {v,u.val}⊆A:=Finset.insert_subset_iff.mpr ⟨hsplit.ZlL G,Finset.singleton_subset_iff.mpr huA⟩
    have hk:=Finset.card_le_card hh
    simpa [Ne.symm huv] using hk
  have h2B : 2 ≤ B.card:=by
    have hh : {v,w.val}⊆B:=Finset.insert_subset_iff.mpr ⟨hsplit.ZlT G,Finset.singleton_subset_iff.mpr hwB⟩
    have hk:=Finset.card_le_card hh
    simpa [Ne.symm hwv] using hk
  have hltA : A.card < Fintype.card V:=by
    have hh : A ⊂ (Finset.univ : Finset V):=Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun he => hwA (he ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card hh
  have hltB : B.card < Fintype.card V:=by
    have hh : B ⊂ (Finset.univ : Finset V):=Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun he => huB (he ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card hh
  exact ⟨A,B,hsplit,hA,hB,h2A,h2B,hltA,hltB⟩
def ZcR (S : Finset V) : Finset V :=
  S.filter fun x => ¬(G.induce ((S.erase x : Finset V):Set V)).Connected
set_option maxHeartbeats 1000000 in
theorem Split.Zco {A B : Finset V} {v x : V} (h : Split G A B v)
    (hx : x∈A) (hxv : x≠v) (hB : (G.induce (B:Set V)).Connected) :
    (G.induce ((Finset.univ.erase x:Finset V):Set V)).Connected ↔
      (G.induce ((A.erase x:Finset V):Set V)).Connected:=by
  have hxB : x∉B:=fun hb => hxv (h.Zdi G hx hb)
  have hv : v∈Finset.univ.erase x:=by simp [Ne.symm hxv]
  have hvA : v∈A.erase x:=Finset.mem_erase.mpr ⟨Ne.symm hxv,h.ZlL G⟩
  have hvB:=h.ZlT G
  have hI : Finset.univ.erase x ∩ A = A.erase x:=by
    ext y; simp
  have hU : A.erase x ∪ B = Finset.univ.erase x:=by
    ext y
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro (⟨hne,_⟩|hy)
      · exact hne
      · exact fun he => hxB (he ▸ hy)
    · intro hne
      rcases h.mem_or G y with ha|hb
      · exact Or.inl ⟨hne,ha⟩
      · exact Or.inr hb
  constructor
  · intro hc
    have hh:=h.Zcs G hv hc
    rw [hI] at hh
    exact hh
  · intro hc
    have hh:=G.induce_union_connected hc.preconnected hB.preconnected
      ⟨v,hvA,hvB⟩
    rw [← hU,Finset.coe_union]
    exact hh
theorem Split.Zcp {A B : Finset V} {v x : V} (h : Split G A B v)
    (hx : x∈B) (hxv : x≠v) (hA : (G.induce (A:Set V)).Connected) :
    (G.induce ((Finset.univ.erase x:Finset V):Set V)).Connected ↔
      (G.induce ((B.erase x:Finset V):Set V)).Connected :=
  h.symm.Zco G hx hxv hA
theorem Split.ZcW {A B : Finset V} {v x : V} (h : Split G A B v)
    (hx : x∈A) (hxv : x≠v) (hB : (G.induce (B:Set V)).Connected) :
    x∈ZcR G Finset.univ ↔ x∈ZcR G A:=by
  simp [ZcR,hx,h.Zco G hx hxv hB]
theorem Split.ZcX {A B : Finset V} {v x : V} (h : Split G A B v)
    (hx : x∈B) (hxv : x≠v) (hA : (G.induce (A:Set V)).Connected) :
    x∈ZcR G Finset.univ ↔ x∈ZcR G B :=
  h.symm.ZcW G hx hxv hA
set_option maxHeartbeats 1000000 in
theorem Split.ZlI {A B : Finset V} {v : V} (h : Split G A B v)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : v ∈ ZcR G Finset.univ:=by
  simp only [ZcR,Finset.mem_filter,Finset.mem_univ,true_and]
  intro hconn
  have hlo : ∃ x ∈ A, x≠v:=by
    by_contra! hh
    have ha : A⊆{v}:=by intro x hx; simpa using hh x hx
    have hc:=Finset.card_le_card ha
    simp at hc
    omega
  have hro : ∃ y ∈ B, y≠v:=by
    by_contra! hh
    have hb : B⊆{v}:=by intro x hx; simpa using hh x hx
    have hc:=Finset.card_le_card hb
    simp at hc
    omega
  rcases hlo with ⟨x,hx,hxv⟩
  rcases hro with ⟨y,hy,hyv⟩
  have hcases:=h.Zbf G (S:=Finset.univ.erase v) (by simp) hconn
  rcases hcases with hS|hS
  · have hya : y∈A:=hS (Finset.mem_erase.mpr ⟨hyv,Finset.mem_univ _⟩)
    exact hyv (h.Zdi G hya hy)
  · have hxb : x∈B:=hS (Finset.mem_erase.mpr ⟨hxv,Finset.mem_univ _⟩)
    exact hxv (h.Zdi G hx hxb)
set_option maxHeartbeats 1000000 in
theorem Split.ZcU {A B : Finset V} {v : V} (h : Split G A B v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    ZcR G Finset.univ=insert v ((ZcR G A).erase v ∪ (ZcR G B).erase v):=by
  ext x
  by_cases hxv : x=v
  · subst x
    simp [h.ZlI G hA2 hB2]
  · simp only [Finset.mem_insert,hxv,false_or,Finset.mem_union,Finset.mem_erase]
    constructor
    · intro hx
      rcases h.mem_or G x with ha|hb
      · exact Or.inl ⟨hxv,(h.ZcW G ha hxv hB).mp hx⟩
      · exact Or.inr ⟨hxv,(h.ZcX G hb hxv hA).mp hx⟩
    · rintro (ha|hb)
      · have hxa : x∈A:=(Finset.mem_filter.mp ha.2).1
        exact (h.ZcW G hxa hxv hB).mpr ha.2
      · have hxb : x∈B:=(Finset.mem_filter.mp hb.2).1
        exact (h.ZcX G hxb hxv hA).mpr hb.2
theorem Split.ZbO {A B : Finset V} {v : V} (h : Split G A B v) :
    A.card+B.card=Fintype.card V+1:=by
  have hh:=Finset.card_union_add_card_inter A B
  rw [h.cover,h.inter,Finset.card_univ,Finset.card_singleton] at hh
  exact hh.symm
set_option maxHeartbeats 1000000 in
theorem Split.ZcT {A B : Finset V} {v : V} (h : Split G A B v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    (ZcR G Finset.univ).card =
      (ZcR G A |>.erase v).card+(ZcR G B |>.erase v).card+1:=by
  have hd : Disjoint ((ZcR G A).erase v) ((ZcR G B).erase v):=by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxa : x∈A:=(Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
    have hxb : x∈B:=(Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1
    exact (Finset.mem_erase.mp hx).1 (h.Zdi G hxa hxb)
  have hv : v∉(ZcR G A).erase v ∪ (ZcR G B).erase v:=by simp
  rw [h.ZcU G hA hB hA2 hB2,Finset.card_insert_of_notMem hv,Finset.card_union_of_disjoint hd]
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zax : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected
set_option maxHeartbeats 1000000 in
theorem Zdn (hG : Zax G) (S : Finset V)
    (hS : 2 ≤ S.card) (hproper : S ≠ Finset.univ) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ (∀ z ∈ L, z ∉ S) ∧
        (x :: L ++ [y]).IsChain G.Adj:=by
  classical
  let D : Set V:=(S:Set V)ᶜ
  let K:=G.induce D
  have hd : D.Nonempty:=by
    by_contra! hh
    apply hproper
    ext x
    constructor
    · intro _; simp
    · intro _
      by_contra hx
      have hxD : x∈D:=hx
      rw [hh] at hxD
      exact hxD
  let u : D:=⟨hd.choose,hd.choose_spec⟩
  let C:=K.connectedComponentMk u
  let A : Set V:=(Subtype.val : D → V) '' C.supp
  have hA : A.Nonempty:=C.nonempty_supp.image _
  have hAD : A ⊆ D:=by
    rintro _ ⟨p,hp,rfl⟩
    exact p.property
  have hAS : ∀ a ∈ A, a ∉ S:=hAD
  have hclosed : ∀ a ∈ A, ∀ b ∉ S, G.Adj a b → b ∈ A:=by
    rintro a ⟨p,hp,rfl⟩ b hb hab
    let q : D:=⟨b,hb⟩
    have hq : q∈C.supp:=(C.mem_supp_congr_adj (show K.Adj p q from hab)).mp hp
    exact ⟨q,hq,rfl⟩
  have hAc : Aᶜ.Nonempty:=by
    obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0< S.card by omega)
    exact ⟨s,fun h => hAS s h hs⟩
  obtain ⟨a,ha,x,hx,hax⟩:=Zcq G hG.1 A hA hAc
  have hxS : x∈S:=by
    by_contra h
    exact hx (hclosed a ha x h hax)
  have hne : (S.erase x).Nonempty:=Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxS]; omega)
  obtain ⟨z,hz⟩:=hne
  have hzS:=(Finset.mem_erase.mp hz).2
  have hzx:=(Finset.mem_erase.mp hz).1
  let A' : Set ({x}ᶜ:Set V):={p | p.val ∈ A}
  have hA' : A'.Nonempty:=by
    have hax' : a≠x:=fun h => hAS a ha (h.symm ▸ hxS)
    exact ⟨⟨a,hax'⟩,ha⟩
  have hAc' : A'ᶜ.Nonempty:=by
    exact ⟨⟨z,hzx⟩,fun h => hAS z h hzS⟩
  obtain ⟨b,hb,y,hy,hby⟩:=Zcq (G.induce ({x}ᶜ:Set V)) (hG.2 x) A' hA' hAc'
  have hyS : y.val∈S:=by
    by_contra h
    exact hy (hclosed b.val hb y.val h hby)
  have hxy : x≠y.val:=fun he => y.property he.symm
  obtain ⟨p,hp,hpa⟩:=ha
  obtain ⟨q,hq,hqb⟩:=hb
  obtain ⟨w⟩:=C.reachable_of_mem_supp hp hq
  let P:=w.toPath
  let L : List V:=P.val.support.map Subtype.val
  have hLne : L≠[]:=by
    intro hnil
    exact P.val.support_ne_nil (List.map_eq_nil_iff.mp hnil)
  have hLno : L.Nodup:=P.property.support_nodup.map Subtype.val_injective
  have hLout : ∀ z∈L, z∉S:=by
    intro z hz
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp hz
    exact p.property
  let W : G.Walk p.val q.val:=P.val.map (SimpleGraph.Embedding.induce D).toHom
  have hap : G.Adj x p.val:=by rw [hpa]; exact hax.symm
  have hqy : G.Adj q.val y.val:=by rw [hqb]; exact hby
  have hchain:=((Walk.cons hap W).concat hqy).isChain_adj_support
  rw [Walk.support_concat,Walk.support_cons] at hchain
  have hW : W.support=L:=by
    exact Walk.support_map (SimpleGraph.Embedding.induce D).toHom P.val
  rw [hW] at hchain
  exact ⟨x,hxS,y.val,hyS,hxy,L,hLne,hLno,hLout,hchain⟩
structure Zau (s t : V) (l : List V) : Prop where
  nodup : l.Nodup
  smem : s∈l
  tmem : t∈l
  pred : ∀ z∈l, z≠s → ∃ a, G.Adj a z ∧ [a,z].Sublist l
  succ : ∀ z∈l, z≠t → ∃ b, G.Adj z b ∧ [z,b].Sublist l
set_option maxHeartbeats 1000000 in
theorem ZmA {s t : V} (ha : G.Adj s t) : Zau G s t [s,t]:=by
  have hne:=ha.ne
  refine ⟨by simp [hne],by simp,by simp,?_,?_⟩
  · intro z hz hzs
    have hzt : z=t:=by simp at hz; tauto
    subst z
    exact ⟨s,ha,List.Sublist.refl _⟩
  · intro z hz hzt
    have hzs : z=s:=by simp at hz; tauto
    subst z
    exact ⟨t,ha,List.Sublist.refl _⟩
set_option maxHeartbeats 1000000 in
theorem Zdc {x y z : V} {L : List V}
    (hz : z∈L) (hc : (x::L++[y]).IsChain G.Adj) :
    (∃ a, G.Adj a z ∧ [a,z].Sublist (x::L++[y])) ∧
    (∃ b, G.Adj z b ∧ [z,b].Sublist (x::L++[y])):=by
  obtain ⟨A,B,rfl⟩:=List.mem_iff_append.mp hz
  let P:=x::A
  let Q:=B++[y]
  have hPn : P≠[]:=by simp [P]
  have hQn : Q≠[]:=by simp [Q]
  have he : x::(A++z::B)++[y] = P++z::Q:=by simp [P,Q,List.append_assoc]
  rw [he] at hc ⊢
  constructor
  · let a:=P.getLast hPn
    have ha : a∈P:=List.getLast_mem _
    have hadj : G.Adj a z:=by
      have hh:=hc.rel_getLast_head_of_append hPn (by simp : z::Q≠[])
      simpa [a] using hh
    have hs : [a,z].Sublist (P++z::Q):=by
      exact (List.singleton_sublist.mpr ha).append ((List.nil_sublist Q).cons_cons z)
    exact ⟨a,hadj,hs⟩
  · let b:=Q.head hQn
    have hb : b∈Q:=List.head_mem _
    have hc' : (P++[z]++Q).IsChain G.Adj:=by simpa [List.append_assoc] using hc
    have hadj : G.Adj z b:=by
      have hh:=hc'.rel_getLast_head_of_append (by simp : P++[z]≠[]) hQn
      simpa [b,List.getLast_append_singleton] using hh
    have hs : [z,b].Sublist (P++z::Q):=((List.singleton_sublist.mpr hb).cons_cons z).trans (List.sublist_append_right P (z::Q))
    exact ⟨b,hadj,hs⟩
set_option maxHeartbeats 1000000 in
theorem Zmz {s t x y : V} {A B L : List V}
    (h : Zau G s t (A++x::B)) (hy : y∈B)
    (hLN : L.Nodup) (hLout : ∀ z∈L,z∉A++x::B)
    (hchain : (x::L++[y]).IsChain G.Adj) :
    Zau G s t (A++x::(L++B)):=by
  have hold : (A++x::B) = (A++[x])++B:=by simp
  have hnew : (A++x::(L++B)) = ((A++[x])++L)++B:=by simp [List.append_assoc]
  have hsub : (A++x::B).Sublist (A++x::(L++B)):=by
    exact (List.Sublist.refl A).append ((List.sublist_append_right L B).cons_cons x)
  have hear : (x::L++[y]).Sublist (A++x::(L++B)):=by
    have hh:=(List.Sublist.refl (x::L)).append (List.singleton_sublist.mpr hy)
    exact hh.trans (List.sublist_append_right A (x::(L++B)))
  have hnodup : (A++x::(L++B)).Nodup:=by
    have hh:=h.nodup
    rw [hold,List.nodup_append'] at hh
    rw [hnew]
    apply List.Nodup.append
    · apply List.Nodup.append hh.1 hLN
      intro z hz hzL
      exact hLout z hzL (by rw [hold]; exact List.mem_append_left _ hz)
    · exact hh.2.1
    · intro z hz hzB
      rcases List.mem_append.mp hz with ha|hl
      · exact hh.2.2 ha hzB
      · exact hLout z hl (by rw [hold]; exact List.mem_append_right _ hzB)
  have hcases : ∀ z∈A++x::(L++B), z∈A++x::B ∨ z∈L:=by
    intro z hz
    simp only [List.mem_append,List.mem_cons] at hz ⊢
    tauto
  refine ⟨hnodup,hsub.subset h.smem,hsub.subset h.tmem,?_,?_⟩
  · intro z hz hzs
    rcases hcases z hz with ho|hl
    · obtain ⟨a,ha,hbefore⟩:=h.pred z ho hzs
      exact ⟨a,ha,hbefore.trans hsub⟩
    · obtain ⟨a,ha,hbefore⟩:=(Zdc G hl hchain).1
      exact ⟨a,ha,hbefore.trans hear⟩
  · intro z hz hzt
    rcases hcases z hz with ho|hl
    · obtain ⟨b,hb,hbefore⟩:=h.succ z ho hzt
      exact ⟨b,hb,hbefore.trans hsub⟩
    · obtain ⟨b,hb,hbefore⟩:=(Zdc G hl hchain).2
      exact ⟨b,hb,hbefore.trans hear⟩
set_option maxHeartbeats 1000000 in
theorem Zau.extend {s t : V} {l : List V} (hG : Zax G)
    (h : Zau G s t l) (hst : s≠t) (hproper : l.toFinset≠Finset.univ) :
    ∃ l', Zau G s t l' ∧ l.length < l'.length:=by
  have hcard : 2≤ l.toFinset.card:=by
    have hh : {s,t}⊆l.toFinset:=by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact List.mem_toFinset.mpr h.smem
      · exact List.mem_toFinset.mpr h.tmem
    simpa [hst] using Finset.card_le_card hh
  obtain ⟨x,hx,y,hy,hxy,L,hLne,hLno,hLout,hchain⟩:=Zdn G hG l.toFinset hcard hproper
  have hLout' : ∀ z∈L,z∉l:=by
    intro z hz hzl
    exact hLout z hz (List.mem_toFinset.mpr hzl)
  have hLpos : 0< L.length:=List.length_pos_iff.mpr hLne
  obtain ⟨A,B,hAB⟩:=List.mem_iff_append.mp (List.mem_toFinset.mp hx)
  have hyAB : y∈A ∨ y∈B:=by
    have hh:=List.mem_toFinset.mp hy
    rw [hAB] at hh
    simp only [List.mem_append,List.mem_cons] at hh
    exact hh.imp id (fun hy => hy.resolve_left hxy.symm)
  rcases hyAB with hyA|hyB
  · obtain ⟨A1,A2,hA⟩:=List.mem_iff_append.mp hyA
    have he : l=A1++y::(A2++x::B):=by rw [hAB,hA]; simp [List.append_assoc]
    have hrev : (y::L.reverse++[x]).IsChain G.Adj:=by
      have hh : (x::L++[y]).reverse.IsChain G.Adj :=
        List.isChain_reverse.mpr (hchain.imp (fun _ _ ha => ha.symm))
      simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using hh
    have hrevN : L.reverse.Nodup:=by simpa using hLno
    have hrevOut : ∀ z∈L.reverse,z∉A1++y::(A2++x::B):=by
      intro z hz
      rw [← he]
      exact hLout' z (List.mem_reverse.mp hz)
    refine ⟨A1++y::(L.reverse++(A2++x::B)),?_,?_⟩
    · exact Zmz G (show Zau G s t (A1++y::(A2++x::B)) from he ▸ h)
        (by simp) hrevN hrevOut hrev
    · rw [he]
      simp only [List.length_append,List.length_cons,List.length_reverse]
      omega
  · have hLout'' : ∀ z∈L,z∉A++x::B:=by simpa only [← hAB] using hLout'
    refine ⟨A++x::(L++B),?_,?_⟩
    · exact Zmz G (show Zau G s t (A++x::B) from hAB ▸ h) hyB hLno hLout'' hchain
    · rw [hAB]
      simp only [List.length_append,List.length_cons]
      omega
set_option maxHeartbeats 1000000 in
theorem Zdp (hG : Zax G) {s t : V} (ha : G.Adj s t) :
    ∃ l : List V, Zau G s t l ∧ l.toFinset=Finset.univ:=by
  classical
  have haux : ∀ n : ℕ, ∀ l : List V, Zau G s t l →
      Fintype.card V-l.length=n →
      ∃ l' : List V, Zau G s t l' ∧ l'.toFinset=Finset.univ:=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hl hn
      by_cases he : l.toFinset=Finset.univ
      · exact ⟨l,hl,he⟩
      · obtain ⟨l',hl',hgt⟩:=hl.extend G hG ha.ne he
        have hle : l'.length≤ Fintype.card V:=by
          rw [← List.toFinset_card_of_nodup hl'.nodup]
          exact Finset.card_le_univ _
        exact ih _ (by omega) l' hl' rfl
  exact haux _ [s,t] (ZmA G ha) rfl
set_option maxHeartbeats 1000000 in
theorem Zbv {a b : V} {l : List V} (hn : l.Nodup) (h : [a,b].Sublist l) :
    l.idxOf a < l.idxOf b:=by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    have hnd:=List.nodup_cons.mp hn
    rcases List.sublist_cons_iff.mp h with htail|⟨r,he,hr⟩
    · have ha : a∈l:=htail.subset (by simp)
      have hb : b∈l:=htail.subset (by simp)
      have hxa : x≠a:=fun he' => hnd.1 (he'.symm ▸ ha)
      have hxb : x≠b:=fun he' => hnd.1 (he'.symm ▸ hb)
      rw [List.idxOf_cons_ne _ hxa,List.idxOf_cons_ne _ hxb]
      exact Nat.succ_lt_succ (ih hnd.2 htail)
    · obtain ⟨hax,hrb⟩ : a=x ∧ [b]=r:=by simpa using he
      subst a
      subst r
      have hb:=List.singleton_sublist.mp hr
      have hxb : x≠b:=fun he' => hnd.1 (he'.symm ▸ hb)
      rw [List.idxOf_cons_self,List.idxOf_cons_ne _ hxb]
      omega
theorem Zfq {l : List V} (h : l.Nodup) {i : ℕ} (hi : i< l.length) :
    l.idxOf l[i]=i:=by
  have hm : l[i]∈l:=List.getElem_mem hi
  let j:=l.idxOf l[i]
  have hj : j< l.length:=List.idxOf_lt_length_of_mem hm
  exact (h.getElem_inj_iff).mp (List.getElem_idxOf hj)
set_option maxHeartbeats 1000000 in
theorem Zau.idx_s {s t : V} {l : List V} (h : Zau G s t l) :
    l.idxOf s = 0:=by
  cases l with
  | nil => have hh:=h.smem; simp at hh
  | cons a l =>
    by_cases ha : a=s
    · subst a; exact List.idxOf_cons_self
    · obtain ⟨b,_,hb⟩:=h.pred a (by simp) ha
      have hh:=Zbv h.nodup hb
      rw [List.idxOf_cons_self] at hh
      omega
set_option maxHeartbeats 1000000 in
theorem Zau.ZmB {s t : V} {l : List V} (h : Zau G s t l) :
    Zau G t s l.reverse:=by
  refine ⟨by simpa using h.nodup,by simpa using h.tmem,by simpa using h.smem,?_,?_⟩
  · intro z hz hzt
    obtain ⟨b,hb,hbefore⟩:=h.succ z (List.mem_reverse.mp hz) hzt
    exact ⟨b,hb.symm,by simpa using hbefore.reverse⟩
  · intro z hz hzs
    obtain ⟨a,ha,hbefore⟩:=h.pred z (List.mem_reverse.mp hz) hzs
    exact ⟨a,ha.symm,by simpa using hbefore.reverse⟩
set_option maxHeartbeats 1000000 in
theorem Zau.Zna {s t : V} {l : List V} (h : Zau G s t l)
    (k : ℕ) (hk : 1≤ k) (hkl : k≤ l.length) :
    (G.induce ((l.take k).toFinset : Set V)).Connected:=by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k=0
    · subst k
      cases l with
      | nil => simp at hkl
      | cons a l =>
        change (G.induce (([a]:List V).toFinset:Set V)).Connected
        have he : (([a]:List V).toFinset:Set V)={a}:=by ext x; simp
        rw [he]
        exact Zmf G a
    · have hi : k< l.length:=by omega
      let z:=l[k]
      have hz : z∈l:=List.getElem_mem hi
      have hzidx : l.idxOf z=k:=Zfq h.nodup hi
      have hzs : z≠s:=by
        intro he
        rw [he,h.idx_s G] at hzidx
        omega
      obtain ⟨a,ha,hab⟩:=h.pred z hz hzs
      have haL : a∈l:=hab.subset (by simp)
      have hlt:=Zbv h.nodup hab
      rw [hzidx] at hlt
      have htake : a∈l.take k:=(List.mem_take_iff_idxOf_lt haL).mpr hlt
      have hc:=ih (by omega) (by omega)
      rw [List.take_succ_eq_append_getElem hi,List.toFinset_append]
      have he : (l.take k).toFinset ∪ [z].toFinset = insert z (l.take k).toFinset:=by ext x; simp
      change (G.induce (((l.take k).toFinset ∪ [z].toFinset : Finset V) : Set V)).Connected
      rw [he]
      exact Zcr G hc (List.mem_toFinset.mpr htake) ha
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def ZfM (l : List V) (i j : ℕ) : Finset V :=
  (l.take i).toFinset ∪ (l.drop (l.length-j)).toFinset
set_option maxHeartbeats 1000000 in
theorem Zhp {l : List V} {x : V} (hn : l.Nodup) (hx : x∈l) (i : ℕ) :
    x∈l.drop i ↔ i≤ l.idxOf x:=by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨k,hk,he⟩
    have hix:=Zfq hn (show i+k< l.length by omega)
    rw [he] at hix
    omega
  · intro h
    have hl:=List.idxOf_lt_length_of_mem hx
    refine ⟨l.idxOf x-i,by omega,?_⟩
    have he : i+(l.idxOf x-i)=l.idxOf x:=by omega
    exact (hn.getElem_inj_iff.mpr he).trans (List.getElem_idxOf hl)
theorem ZfP {l : List V} (hn : l.Nodup) {x : V} (hx : x∈l) (i j : ℕ) :
    x∈ZfM l i j ↔ l.idxOf x < i ∨ l.length-j ≤ l.idxOf x:=by
  simp only [ZfM,Finset.mem_union,List.mem_toFinset,
    List.mem_take_iff_idxOf_lt hx,Zhp hn hx]
theorem ZfS (l : List V) (i j : ℕ) : ZfM l i j⊆l.toFinset:=by
  intro x hx
  simp only [ZfM,Finset.mem_union,List.mem_toFinset] at hx ⊢
  exact hx.elim (fun h => (List.take_sublist i l).subset h) (fun h => (List.drop_sublist (l.length-j) l).subset h)
set_option maxHeartbeats 1000000 in
theorem ZfQ {l : List V} (hn : l.Nodup) {i j : ℕ} (hij : i+j < l.length) :
    ∃ x∈l.toFinset, x∉ZfM l i j:=by
  have hi : i< l.length:=by omega
  let x:=l[i]
  have hx : x∈l:=List.getElem_mem hi
  refine ⟨x,List.mem_toFinset.mpr hx,?_⟩
  rw [ZfP hn hx,Zfq hn hi]
  omega
set_option maxHeartbeats 1000000 in
theorem ZfO {l : List V} (hn : l.Nodup) {i j a b : ℕ}
    (hij : i+j < l.length) (hab : a+b < l.length) (he : ZfM l i j=ZfM l a b) :
    i=a ∧ j=b:=by
  have hi : i=a:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hi : i< l.length:=by omega
      let x:=l[i]
      have hx : x∈l:=List.getElem_mem hi
      have hxa : x∈ZfM l a b:=by
        rw [ZfP hn hx,Zfq hn hi]
        exact Or.inl hlt
      rw [← he,ZfP hn hx,Zfq hn hi] at hxa
      omega
    · have ha : a< l.length:=by omega
      let x:=l[a]
      have hx : x∈l:=List.getElem_mem ha
      have hxi : x∈ZfM l i j:=by
        rw [ZfP hn hx,Zfq hn ha]
        exact Or.inl hlt
      rw [he,ZfP hn hx,Zfq hn ha] at hxi
      omega
  subst a
  refine ⟨rfl,?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hp : l.length-b< l.length:=by omega
    let x:=l[l.length-b]
    have hx : x∈l:=List.getElem_mem hp
    have hxb : x∈ZfM l i b:=by
      rw [ZfP hn hx,Zfq hn hp]; omega
    rw [← he,ZfP hn hx,Zfq hn hp] at hxb
    omega
  · have hp : l.length-j< l.length:=by omega
    let x:=l[l.length-j]
    have hx : x∈l:=List.getElem_mem hp
    have hxj : x∈ZfM l i j:=by
      rw [ZfP hn hx,Zfq hn hp]; omega
    rw [he,ZfP hn hx,Zfq hn hp] at hxj
    omega
set_option maxHeartbeats 1000000 in
theorem Zau.ZfN {s t : V} {l : List V} (h : Zau G s t l)
    (ha : G.Adj s t) {i j : ℕ} (hi : 1 ≤ i) (hij : i+j < l.length) :
    (G.induce (ZfM l i j : Set V)).Connected:=by
  have hp:=h.Zna G i hi (by omega)
  by_cases hj : j=0
  · subst j
    unfold ZfM
    rw [Nat.sub_zero, List.drop_length]
    have he : (l.take i).toFinset ∪ ([]:List V).toFinset = (l.take i).toFinset:=by ext x; simp
    rw [he]
    exact hp
  · have hsuf:=(h.ZmB G).Zna G j (by omega) (by simp;omega)
    rw [List.take_reverse,List.toFinset_reverse] at hsuf
    have hs : s∈(l.take i).toFinset:=by
      rw [List.mem_toFinset,List.mem_take_iff_idxOf_lt h.smem,h.idx_s G]
      omega
    have ht : t∈(l.reverse.take j).toFinset:=by
      rw [List.mem_toFinset,List.mem_take_iff_idxOf_lt (h.ZmB G).smem,(h.ZmB G).idx_s G]
      omega
    rw [List.take_reverse,List.toFinset_reverse] at ht
    unfold ZfM
    rw [Finset.coe_union]
    exact G.connected_induce_union hp.preconnected hsuf.preconnected hs ht ha
theorem Zau.ZfR {s t : V} {l : List V} (h : Zau G s t l)
    {i j : ℕ} (hi : 1 ≤ i) : s∈ZfM l i j:=by
  rw [ZfP h.nodup h.smem,h.idx_s G]
  exact Or.inl (by omega)
def tri (d : ℕ) : Finset (Σ _ : ℕ, ℕ):=(Finset.range d).sigma fun a => Finset.range (d-a)
theorem Zhy {d : ℕ} {p : Σ _ : ℕ, ℕ} : p∈tri d ↔ p.1+p.2< d:=by
  rw [tri,Finset.mem_sigma]
  simp only [Finset.mem_range]
  omega
set_option maxHeartbeats 1000000 in
theorem Znn (d : ℕ) : 2*(tri d).card = d*(d+1):=by
  have h : (tri d).card = (∑ a∈Finset.range d, (d-a)):=by simp [tri,Finset.card_sigma]
  rw [h]
  clear h
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ a∈Finset.range n, (n+1-a)) = (∑ a∈Finset.range n, (n-a))+n:=by
      calc
        _ = (∑ a∈Finset.range n, ((n-a)+1)):=by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mem_range] at ha
          omega
        _ = _:=by simp [Finset.sum_add_distrib]
    have hlast : n+1-n=1:=by omega
    rw [hsum,hlast]
    nlinarith
def ZfK (l : List V) (a b d : ℕ) : Finset (Finset V) :=
  (tri d).image (fun p => ZfM l (a+p.1) (b+p.2))
set_option maxHeartbeats 1000000 in
theorem ZfL {l : List V} (hn : l.Nodup) (a b d : ℕ)
    (hab : a+b+d≤ l.length) : 2*(ZfK l a b d).card=d*(d+1):=by
  unfold ZfK
  rw [Finset.card_image_of_injOn]
  · exact Znn d
  · intro p hp q hq he
    have hp':=Zhy.mp (show p∈tri d from hp)
    have hq':=Zhy.mp (show q∈tri d from hq)
    have hh:=ZfO hn (show (a+p.1)+(b+p.2)< l.length by omega)
      (show (a+q.1)+(b+q.2)< l.length by omega) he
    rcases p with ⟨p1,p2⟩
    rcases q with ⟨q1,q2⟩
    simp only at hh ⊢
    have hpq : p1=q1:=by omega
    subst q1
    have hpq2 : p2=q2:=by omega
    subst q2
    rfl
set_option maxHeartbeats 1000000 in
theorem Zau.Zdx {s t : V} {l : List V} (h : Zau G s t l)
    (ha : G.Adj s t) (a b d : ℕ) (hpos : 1 ≤ a) (hab : a+b+d≤ l.length) :
    ZfK l a b d ⊆ Zlx G l.toFinset s:=by
  intro S hS
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hS
  have hp':=Zhy.mp hp
  have hi : 1 ≤ a+p.1:=by omega
  have hs:=h.ZfR G (j:=b+p.2) hi
  apply (Zhx G).mpr
  exact ⟨⟨ZfS _ _ _,⟨s,hs⟩,h.ZfN G ha hi (by omega)⟩,hs⟩
theorem Zek {l : List V} (hn : l.Nodup) (a b d : ℕ)
    (hab : a+b+d≤ l.length) : l.toFinset∉ZfK l a b d:=by
  intro h
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
  have hp':=Zhy.mp hp
  obtain ⟨x,hx,hxn⟩:=ZfQ hn (show (a+p.1)+(b+p.2)< l.length by omega)
  exact hxn (he.symm ▸ hx)
set_option maxHeartbeats 1000000 in
theorem Zau.ZlH {s t : V} {l : List V} (h : Zau G s t l)
    (ha : G.Adj s t) (hconn : (G.induce (l.toFinset:Set V)).Connected)
    (hn : 2 ≤ l.length) :
    l.length*(l.length-1)+2≤ 2*(Zlx G l.toFinset s).card:=by
  let d:=l.length-1
  let C:=ZfK l 1 0 d
  have hC : C⊆Zlx G l.toFinset s:=h.Zdx G ha 1 0 d (by omega) (by dsimp [d]; omega)
  have hd : 2*C.card=d*(d+1):=ZfL h.nodup 1 0 d (by dsimp [d];omega)
  have hnC : l.toFinset∉C:=Zek h.nodup 1 0 d (by dsimp [d];omega)
  have hfull : l.toFinset∈Zlx G l.toFinset s:=by
    exact (Zhx G).mpr ⟨⟨Finset.Subset.refl _,⟨s,List.mem_toFinset.mpr h.smem⟩,hconn⟩,List.mem_toFinset.mpr h.smem⟩
  have hbound:=Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hfull,hC⟩ :
    insert l.toFinset C⊆Zlx G l.toFinset s)
  rw [Finset.card_insert_of_notMem hnC] at hbound
  have he : d+1=l.length:=by dsimp [d];omega
  rw [he] at hd
  dsimp [d] at hd
  nlinarith
def Zge (T : Finset V) (s u : V) : Finset (Finset V) :=
  (Zlx G T s).filter fun S => u∈S
set_option maxHeartbeats 1000000 in
theorem Zau.Zgf {s t u : V} {l : List V} (h : Zau G s t l)
    (ha : G.Adj s t) (hconn : (G.induce (l.toFinset:Set V)).Connected)
    (hu : u∈l) (hsu : s≠u) :
    1+(l.length-1)^2/4 ≤ (Zge G l.toFinset s u).card:=by
  classical
  let n:=l.length
  let p:=l.idxOf u
  have hp : p < n:=List.idxOf_lt_length_of_mem hu
  have hp1 : 1 ≤ p:=by
    by_contra! hh
    have he : l.idxOf u=0:=by omega
    have hu':=List.getElem_idxOf hp
    have hs':=List.getElem_idxOf (List.idxOf_lt_length_of_mem h.smem)
    have hhidx : l.idxOf s = l.idxOf u:=by rw [h.idx_s G,he]
    have hget : l[l.idxOf s]'(List.idxOf_lt_length_of_mem h.smem) = l[l.idxOf u]'hp:=(h.nodup.getElem_inj_iff).mpr hhidx
    exact hsu (hs'.symm.trans (hget.trans hu'))
  let d:=n-p-1
  let e:=p-1
  let A:=ZfK l (p+1) 0 d
  let B:=ZfK l 1 (n-p) e
  have haLen : p+1+0+d≤ l.length:=by dsimp [d,n] at *; omega
  have hbLen : 1+(n-p)+e≤ l.length:=by dsimp [e,n] at *; omega
  have hAr:=h.Zdx G ha (p+1) 0 d (by omega) haLen
  have hBr:=h.Zdx G ha 1 (n-p) e (by omega) hbLen
  have hA : A⊆Zge G l.toFinset s u:=by
    intro S hS
    refine Finset.mem_filter.mpr ⟨hAr hS,?_⟩
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hS
    rw [ZfP h.nodup hu]
    exact Or.inl (by dsimp [p];omega)
  have hB : B⊆Zge G l.toFinset s u:=by
    intro S hS
    refine Finset.mem_filter.mpr ⟨hBr hS,?_⟩
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hS
    rw [ZfP h.nodup hu]
    exact Or.inr (by dsimp [p,n] at *; omega)
  have hdis : Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨q,hq,heq⟩:=Finset.mem_image.mp hSA
    obtain ⟨r,hr,her⟩:=Finset.mem_image.mp hSB
    have hq':=Zhy.mp hq
    have hr':=Zhy.mp hr
    have hh:=ZfO h.nodup
      (show (p+1+q.1)+(0+q.2)< l.length by omega)
      (show (1+r.1)+(n-p+r.2)< l.length by omega) (heq.trans her.symm)
    omega
  have hfull : l.toFinset∈Zge G l.toFinset s u:=by
    apply Finset.mem_filter.mpr
    exact ⟨(Zhx G).mpr ⟨⟨Finset.Subset.refl _,⟨s,List.mem_toFinset.mpr h.smem⟩,hconn⟩,List.mem_toFinset.mpr h.smem⟩,List.mem_toFinset.mpr hu⟩
  have hne : l.toFinset∉A∪B:=by
    rw [Finset.mem_union]
    exact fun hh => hh.elim (Zek h.nodup (p+1) 0 d haLen) (Zek h.nodup 1 (n-p) e hbLen)
  have hcount:=Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hfull,Finset.union_subset hA hB⟩ :
    insert l.toFinset (A∪B)⊆Zge G l.toFinset s u)
  rw [Finset.card_insert_of_notMem hne,Finset.card_union_of_disjoint hdis] at hcount
  have hd : 2*A.card=d*(d+1):=ZfL h.nodup _ _ _ haLen
  have he : 2*B.card=e*(e+1):=ZfL h.nodup _ _ _ hbLen
  have hsum : d+e+1=n-1:=by dsimp [d,e]; omega
  have hnn : 1 ≤ n:=by omega
  have hsq : (n-1)^2 ≤ 4*(Zge G l.toFinset s u).card-3:=by
    rw [← hsum]
    have hh : (d+e+1)^2+3 ≤ 4*(Zge G l.toFinset s u).card:=by
      nlinarith [sq_nonneg ((d:ℤ)-(e:ℤ))]
    omega
  have hfloor:=Nat.div_mul_le_self ((n-1)^2) 4
  change 1+(n-1)^2/4 ≤ _
  omega
set_option maxHeartbeats 1000000 in
theorem Zax.ZlH (hG : Zax G) (hn : 2 ≤ Fintype.card V) (s : V) :
    Fintype.card V*(Fintype.card V-1)+2≤ 2*(Zlx G Finset.univ s).card:=by
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,ha⟩:=hG.1.preconnected.exists_adj_of_nontrivial s
  obtain ⟨l,h,hl⟩:=Zdp G hG ha
  have hlen : l.length=Fintype.card V:=by
    rw [← List.toFinset_card_of_nodup h.nodup,hl,Finset.card_univ]
  have hconn : (G.induce (l.toFinset:Set V)).Connected:=by
    rw [hl,Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG.1
  have hh:=h.ZlH G ha hconn (by omega)
  rwa [hl,hlen] at hh
set_option maxHeartbeats 1000000 in
theorem Zax.Zgf (hG : Zax G) (hn : 2 ≤ Fintype.card V) {s u : V} (hsu : s≠u) :
    1+(Fintype.card V-1)^2/4 ≤ (Zge G Finset.univ s u).card:=by
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,ha⟩:=hG.1.preconnected.exists_adj_of_nontrivial s
  obtain ⟨l,h,hl⟩:=Zdp G hG ha
  have hlen : l.length=Fintype.card V:=by
    rw [← List.toFinset_card_of_nodup h.nodup,hl,Finset.card_univ]
  have hconn : (G.induce (l.toFinset:Set V)).Connected:=by
    rw [hl,Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG.1
  have hu : u∈l:=List.mem_toFinset.mp (by simp [hl])
  have hh:=h.Zgf G ha hconn hu hsu
  rwa [hl,hlen] at hh
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def lift (A : Finset V) (S : Finset ↥(A:Set V)) : Finset V :=
  S.map (Function.Embedding.subtype (fun x => x∈(A:Set V)))
theorem ZgI (A : Finset V) (S : Finset ↥(A:Set V)) :
    lift A S ⊆ A:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
  exact y.property
set_option maxHeartbeats 1000000 in
theorem Zhs {A : Finset V} {S : Finset ↥(A:Set V)} (x : ↥(A:Set V)) :
    x.val∈lift A S ↔ x∈S:=by
  constructor
  · rintro hx
    obtain ⟨y,hy,he⟩:=Finset.mem_map.mp hx
    have h : y=x:=Subtype.ext he
    exact h ▸ hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
theorem ZgF (A : Finset V) : Function.Injective (lift A) :=
  Finset.map_injective _
@[simp] theorem ZgD (A : Finset V) (S : Finset ↥(A:Set V)) :
    (lift A S).card=S.card:=Finset.card_map _
theorem ZgM (A : Finset V) : lift A Finset.univ = A:=by
  ext x
  constructor
  · intro hx; exact ZgI A _ hx
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩
theorem ZgK (A U : Finset V) (hU : U⊆A) :
    lift A (U.subtype fun x => x∈(A:Set V)) = U:=by
  unfold lift
  rw [Finset.subtype_map]
  exact Finset.filter_true_of_mem hU
theorem ZgE (A : Finset V) (U : Finset ↥(A:Set V)) (x : ↥(A:Set V)) :
    lift A (U.erase x)=(lift A U).erase x.val :=
  Finset.map_erase _ _ _
set_option maxHeartbeats 1000000 in
def Zfr (A : Finset V) (S : Finset ↥(A:Set V)) :
    (G.induce (A:Set V)).induce (S:Set ↥(A:Set V)) ≃g G.induce (lift A S:Set V) where
  toEquiv:={
    toFun:=fun z => ⟨z.val.val,(Zhs z.val).mpr z.property⟩
    invFun:=fun z => ⟨⟨z.val,ZgI A S z.property⟩,(Zhs ⟨z.val,ZgI A S z.property⟩).mp z.property⟩
    left_inv:=fun z => rfl
    right_inv:=fun z => rfl
  }
  map_rel_iff':=Iff.rfl
theorem Zfs (A : Finset V) (S : Finset ↥(A:Set V)) :
    ((G.induce (A:Set V)).induce (S:Set ↥(A:Set V))).Connected ↔
      (G.induce (lift A S:Set V)).Connected :=
  (Zfr G A S).connected_iff
set_option maxHeartbeats 1000000 in
theorem Zfw (A : Finset V) :
    ((Zcj (G.induce (A:Set V)) Finset.univ).image (lift A)) = Zcj G A:=by
  ext U
  rw [Finset.mem_image,Zhn]
  constructor
  · rintro ⟨S,hS,rfl⟩
    rw [Zhn] at hS
    refine ⟨ZgI A S,?_,(Zfs G A S).mp hS.2.2⟩
    exact Finset.card_pos.mp (by rw [ZgD]; exact Finset.card_pos.mpr hS.2.1)
  · rintro ⟨hUA,hUne,hUc⟩
    let S:=U.subtype fun x => x∈(A:Set V)
    have he : lift A S=U:=ZgK A U hUA
    refine ⟨S,(Zhn _).mpr ⟨Finset.subset_univ _,?_,?_⟩,he⟩
    · apply Finset.card_pos.mp
      rw [← ZgD A S,he]
      exact Finset.card_pos.mpr hUne
    · apply (Zfs G A S).mpr
      rwa [he]
set_option maxHeartbeats 1000000 in
theorem ZfJ (A : Finset V) (r : ↥(A:Set V)) :
    ((Zlx (G.induce (A:Set V)) Finset.univ r).image (lift A)) =
      Zlx G A r.val:=by
  ext U
  rw [Finset.mem_image,Zhx]
  constructor
  · rintro ⟨S,hS,rfl⟩
    rw [Zhx] at hS
    refine ⟨⟨ZgI A S,?_,(Zfs G A S).mp hS.1.2.2⟩,(Zhs r).mpr hS.2⟩
    exact Finset.card_pos.mp (by rw [ZgD]; exact Finset.card_pos.mpr hS.1.2.1)
  · rintro ⟨⟨hUA,hUne,hUc⟩,hr⟩
    let S:=U.subtype fun x => x∈(A:Set V)
    have he : lift A S=U:=ZgK A U hUA
    have hx : r∈S:=(Zhs r).mp (he.symm ▸ hr)
    refine ⟨S,(Zhx _).mpr ⟨⟨Finset.subset_univ _,⟨r,hx⟩,?_⟩,hx⟩,he⟩
    apply (Zfs G A S).mpr
    rwa [he]
set_option maxHeartbeats 1000000 in
theorem Zfz (A : Finset V) :
    ((ZcR (G.induce (A:Set V)) Finset.univ).image Subtype.val)=ZcR G A:=by
  ext x
  rw [Finset.mem_image]
  simp only [ZcR,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨r.property,?_⟩
    intro hc
    apply hr
    apply (Zfs G A (Finset.univ.erase r)).mpr
    rwa [ZgE,ZgM]
  · rintro ⟨hx,hc⟩
    let r : ↥(A:Set V):=⟨x,hx⟩
    refine ⟨r,?_,rfl⟩
    intro hr
    apply hc
    have h:=(Zfs G A (Finset.univ.erase r)).mp hr
    rw [ZgE,ZgM] at h
    exact h
theorem Zfv (A : Finset V) :
    (Zcj (G.induce (A:Set V)) Finset.univ).card=(Zcj G A).card:=by
  rw [← Zfw G A,Finset.card_image_of_injOn (ZgF A).injOn]
theorem ZfG (A : Finset V) (r : ↥(A:Set V)) :
    (Zlx (G.induce (A:Set V)) Finset.univ r).card=(Zlx G A r.val).card:=by
  rw [← ZfJ G A r,Finset.card_image_of_injOn (ZgF A).injOn]
theorem Zfx (A : Finset V) :
    (ZcR (G.induce (A:Set V)) Finset.univ).card=(ZcR G A).card:=by
  rw [← Zfz G A,Finset.card_image_of_injOn Subtype.val_injective.injOn]
set_option maxHeartbeats 1000000 in
theorem Zfy (A : Finset V) (r : ↥(A:Set V)) :
    ((ZcR (G.induce (A:Set V)) Finset.univ).erase r).card =
    ((ZcR G A).erase r.val).card:=by
  have he : ((ZcR (G.induce (A:Set V)) Finset.univ).erase r).image Subtype.val =
      ((ZcR (G.induce (A:Set V)) Finset.univ).image Subtype.val).erase r.val:=by
    ext x
    simp only [Finset.mem_image,Finset.mem_erase]
    constructor
    · rintro ⟨y,⟨hy,hym⟩,rfl⟩
      exact ⟨fun he => hy (Subtype.ext he),⟨y,hym,rfl⟩⟩
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      exact ⟨y,⟨fun h => hx (congrArg Subtype.val h),hy⟩,rfl⟩
  rw [← Zfz G A,← he,Finset.card_image_of_injOn Subtype.val_injective.injOn]
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem Zhq {A S : Finset V} {r v : V} :
    S∈Zge G A r v ↔ S∈Zlx G A r ∧ v∈S:=by simp [Zge]
set_option maxHeartbeats 1000000 in
theorem Split.Zlh {A B : Finset V} {r v : V} (h : Split G A B v)
    (hr : r∈A) (hrv : r≠v) :
    Zge G Finset.univ r v =
      ((Zge G A r v) ×ˢ (Zlx G B v)).image (fun p=>p.1∪p.2):=by
  ext S
  rw [Zhq,Zhx,Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨_,hne,hc⟩,hrS⟩,hv⟩
    refine ⟨(S∩A,S∩B),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · apply (Zhq G).mpr
      exact ⟨(Zhx G).mpr ⟨⟨Finset.inter_subset_right,⟨r,Finset.mem_inter.mpr ⟨hrS,hr⟩⟩,
        h.Zcs G hv hc⟩,Finset.mem_inter.mpr ⟨hrS,hr⟩⟩,Finset.mem_inter.mpr ⟨hv,h.ZlL G⟩⟩
    · exact (Zhx G).mpr ⟨⟨Finset.inter_subset_right,⟨v,Finset.mem_inter.mpr ⟨hv,h.ZlT G⟩⟩,
        h.Zct G hv hc⟩,Finset.mem_inter.mpr ⟨hv,h.ZlT G⟩⟩
    · change S∩A∪S∩B=S
      rw [←Finset.inter_union_distrib_left,h.cover,Finset.inter_univ]
  · rintro ⟨⟨P,Q⟩,hpq,rfl⟩
    rw [Finset.mem_product,Zhq,Zhx,Zhx] at hpq
    rcases hpq with ⟨⟨⟨⟨hPA,hPne,hP⟩,hrP⟩,hvP⟩,⟨⟨hQB,hQne,hQ⟩,hvQ⟩⟩
    refine ⟨⟨⟨Finset.subset_univ _,⟨r,Finset.mem_union_left _ hrP⟩,?_⟩,Finset.mem_union_left _ hrP⟩,
      Finset.mem_union_left _ hvP⟩
    rw [Finset.coe_union]
    exact G.induce_union_connected hP.preconnected hQ.preconnected ⟨v,hvP,hvQ⟩
set_option maxHeartbeats 1000000 in
theorem Split.Zlg {A B : Finset V} {r v : V} (h : Split G A B v)
    (hr : r∈A) (hrv : r≠v) :
    (Zge G Finset.univ r v).card=(Zge G A r v).card*(Zlx G B v).card:=by
  rw [h.Zlh G hr hrv,Finset.card_image_of_injOn]
  · exact Finset.card_product _ _
  · intro x hx y hy he
    rcases x with ⟨P,Q⟩
    rcases y with ⟨R,S⟩
    change (P,Q) ∈ (Zge G A r v ×ˢ Zlx G B v : Finset (Finset V × Finset V)) at hx
    change (R,S) ∈ (Zge G A r v ×ˢ Zlx G B v : Finset (Finset V × Finset V)) at hy
    rw [Finset.mem_product,Zhq,Zhx,Zhx] at hx hy
    rcases hx with ⟨⟨⟨hP,hrP⟩,hvP⟩,⟨hQ,hvQ⟩⟩
    rcases hy with ⟨⟨⟨hR,hrR⟩,hvR⟩,⟨hS,hvS⟩⟩
    change P∪Q=R∪S at he
    have hp:=congrArg (fun T : Finset V=>T∩A) he
    rw [h.ZnC G hP.1 hQ.1 hvP,h.ZnC G hR.1 hS.1 hvR] at hp
    have hq:=congrArg (fun T : Finset V=>T∩B) (show Q∪P=S∪R by simpa [Finset.union_comm] using he)
    rw [h.symm.ZnC G hQ.1 hP.1 hvQ,h.symm.ZnC G hS.1 hR.1 hvS] at hq
    exact Prod.ext hp hq
set_option maxHeartbeats 1000000 in
theorem Split.ZjX {A B : Finset V} {r v : V} (h : Split G A B v)
    (hr : r∈A) (hrv : r≠v) :
    (Zlx G Finset.univ r).filter (fun S=>v∉S) =
      (Zlx G A r).filter (fun S=>v∉S):=by
  ext S
  rw [Finset.mem_filter,Finset.mem_filter,Zhx,Zhx]
  constructor
  · rintro ⟨⟨⟨_,hne,hc⟩,hrS⟩,hv⟩
    rcases h.Zbf G hv hc with hSA|hSB
    · exact ⟨⟨⟨hSA,hne,hc⟩,hrS⟩,hv⟩
    · exact (hrv (h.Zdi G hr (hSB hrS))).elim
  · rintro ⟨⟨⟨_,hne,hc⟩,hrS⟩,hv⟩
    exact ⟨⟨⟨Finset.subset_univ _,hne,hc⟩,hrS⟩,hv⟩
set_option maxHeartbeats 1000000 in
theorem ZlK (A : Finset V) (r v : V) :
    (Zlx G A r).card=
    ((Zlx G A r).filter fun S=>v∉S).card+(Zge G A r v).card:=by
  unfold Zge
  have hd : Disjoint ((Zlx G A r).filter fun S=>v∉S)
      ((Zlx G A r).filter fun S=>v∈S):=by
    rw [Finset.disjoint_left]
    intro S hs ht
    exact (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext S
  simp
  tauto
theorem Split.Ziq {A B : Finset V} {r v : V} (h : Split G A B v)
    (hr : r∈A) (hrv : r≠v) :
    (Zlx G Finset.univ r).card+(Zge G A r v).card =
      (Zlx G A r).card+(Zge G A r v).card*(Zlx G B v).card:=by
  rw [ZlK G Finset.univ r v,h.ZjX G hr hrv,h.Zlg G hr hrv,ZlK G A r v]
  omega
def ZhR (A : Finset V) : Finset V:=A \ ZcR G A
def ZhP (A : Finset V) (r : V) : Finset V:=(ZhR G A).erase r
theorem Zht {A : Finset V} {x : V} :
    x∈ZhR G A ↔ x∈A ∧ (G.induce ((A.erase x:Finset V):Set V)).Connected:=by
  simp only [ZhR,ZcR,Finset.mem_sdiff,Finset.mem_filter,not_and,not_not]
  tauto
set_option maxHeartbeats 1000000 in
theorem Split.ZhU {A B : Finset V} {v : V} (h : Split G A B v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    ZhR G Finset.univ = (ZhR G A).erase v ∪ (ZhR G B).erase v:=by
  ext x
  by_cases hxr : x=v
  · subst x
    have hh:=h.ZlI G hA2 hB2
    simp [ZhR,hh]
  · simp only [Finset.mem_union,Finset.mem_erase,Zht,Finset.mem_univ,true_and]
    constructor
    · intro hc
      rcases h.mem_or G x with ha|hb
      · exact Or.inl ⟨hxr,ha,(h.Zco G ha hxr hB).mp hc⟩
      · exact Or.inr ⟨hxr,hb,(h.Zcp G hb hxr hA).mp hc⟩
    · rintro (⟨_,ha,hc⟩|⟨_,hb,hc⟩)
      · exact (h.Zco G ha hxr hB).mpr hc
      · exact (h.Zcp G hb hxr hA).mpr hc
theorem Split.ZhV {A B : Finset V} {v : V} (h : Split G A B v) :
    Disjoint ((ZhR G A).erase v) ((ZhR G B).erase v):=by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [Finset.mem_erase,Zht] at hx hy
  exact hx.1 (h.Zdi G hx.2.1 hy.2.1)
set_option maxHeartbeats 1000000 in
theorem Split.ZhX {A B : Finset V} {v : V} (h : Split G A B v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    (ZhP G Finset.univ v).card=(ZhP G A v).card+(ZhP G B v).card:=by
  unfold ZhP
  rw [h.ZhU G hA hB hA2 hB2]
  have he : (((ZhR G A).erase v ∪ (ZhR G B).erase v).erase v) =
      ((ZhR G A).erase v ∪ (ZhR G B).erase v):=by ext x; simp
  rw [he,Finset.card_union_of_disjoint (h.ZhV G)]
set_option maxHeartbeats 1000000 in
theorem Split.ZhW {A B : Finset V} {r v : V} (h : Split G A B v)
    (hr : r∈A) (hrv : r≠v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    (ZhP G Finset.univ r).card=
      ((ZhP G A r).erase v).card+(ZhP G B v).card:=by
  have hrB : r∉B:=fun he => hrv (h.Zdi G hr he)
  unfold ZhP
  rw [h.ZhU G hA hB hA2 hB2]
  have he : (((ZhR G A).erase v ∪ (ZhR G B).erase v).erase r) =
      (((ZhR G A).erase r).erase v ∪ (ZhR G B).erase v):=by
    ext x
    simp only [Finset.mem_erase,Finset.mem_union,Zht]
    by_cases he : x=r
    · subst x; simp [hrv,hrB]
    · tauto
  rw [he,Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hy
  apply (Finset.disjoint_left.mp (h.ZhV G)) ?_ hy
  simp only [Finset.mem_erase] at hx ⊢
  exact ⟨hx.1,hx.2.2⟩
end
end CutGraph
namespace CutArithmetic
noncomputable section
def T (x : ℝ) : ℝ:=x * (x + 1) / 2
def X (x : ℝ) : ℝ:=x * (x - 1) / 2
set_option maxHeartbeats 1000000 in
theorem Zit (u v : ℕ) (y s H : ℝ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hys : s ≤ y)
    (hy : T (u : ℝ) ≤ y) (hs : T (v : ℝ) ≤ s) (hH : y + 1 ≤ H) :
    (y + s + 2 - T (u : ℝ) - T (v : ℝ)) *
      ((u : ℝ) + (v : ℝ) - 1) * ((u : ℝ) + (v : ℝ) - 2) ≤ H * y * s:=by
  have hu' : (1 : ℝ) ≤ u:=by exact_mod_cast hu
  have hv' : (1 : ℝ) ≤ v:=by exact_mod_cast hv
  have ht_u : 1 ≤ T (u : ℝ):=by unfold T; nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ (u : ℝ) + 2 by linarith)]
  have ht_v : 1 ≤ T (v : ℝ):=by unfold T; nlinarith [mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ (v : ℝ) + 2 by linarith)]
  have hs1 : 1 ≤ s:=le_trans ht_v hs
  have hy1 : 1 ≤ y:=le_trans ht_u hy
  have hs0 : 0 ≤ s:=by linarith
  have hy0 : 0 ≤ y:=by linarith
  let A:=T (u : ℝ) + T (v : ℝ)
  let D:=y + s + 2 - A
  have hD : 0 ≤ D:=by dsimp [D, A]; linarith
  have hb : (y + 1) * y * s ≤ H * y * s:=by gcongr
  have hDeq : y+s+2-T (u:ℝ)-T (v:ℝ) = D:=by dsimp [D,A]; ring
  rw [hDeq]
  change D * ((u : ℝ) + (v : ℝ) - 1) * ((u : ℝ) + (v : ℝ) - 2) ≤ _
  by_cases h5 : 5 ≤ s
  · have hpow : ((u : ℝ) + (v : ℝ) - 1) * ((u : ℝ) + (v : ℝ) - 2) ≤ 4*A:=by
      dsimp [A, T]
      nlinarith [sq_nonneg ((u : ℝ) - v)]
    have hquad : 4 * D * A ≤ (y+s+2)^2:=by
      dsimp [D]
      nlinarith [sq_nonneg (y+s+2-2*A)]
    have hm : (y+s+2)^2 ≤ (y+1)*y*s:=by
      let z:=s-5
      let w:=y-s
      have hz : 0 ≤ z:=sub_nonneg.mpr h5
      have hw : 0 ≤ w:=sub_nonneg.mpr hys
      have hp : 0 ≤ (6:ℝ)+37*z+12*z^2+z^3+(2*s^2-3*s-4)*w+(s-1)*w^2:=by
        have hc : 0 ≤ 2*s^2-3*s-4:=by nlinarith [sq_nonneg (s-5)]
        positivity
      have hr : (y+1)*y*s-(y+s+2)^2 = 6+37*z+12*z^2+z^3+(2*s^2-3*s-4)*w+(s-1)*w^2:=by dsimp [z,w]; ring
      linarith
    calc
      D * ((u : ℝ)+(v : ℝ)-1) * ((u : ℝ)+(v : ℝ)-2)
          ≤ D*(4*A):=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hD
      _ = 4*D*A:=by ring
      _ ≤ (y+s+2)^2:=hquad
      _ ≤ (y+1)*y*s:=hm
      _ ≤ H*y*s:=hb
  · have hs5 : s < 5:=lt_of_not_ge h5
    have hv2 : v ≤ 2:=by
      by_contra! hv3
      have hv3' : (3:ℝ) ≤ v:=by exact_mod_cast hv3
      unfold T at hs
      nlinarith [mul_nonneg (sub_nonneg.mpr hv3') (show 0 ≤ (v:ℝ)+4 by linarith)]
    have hvc : v = 1 ∨ v = 2:=by omega
    rcases hvc with rfl | rfl
    · norm_num only [Nat.cast_one]
      have hvT : T (1:ℝ) = 1:=by norm_num [T]
      have hD' : D = y+s+1-T (u:ℝ):=by dsimp [D,A]; norm_num [T]; ring
      have hp : ((u:ℝ)+1-1)*((u:ℝ)+1-2) ≤ 2*T (u:ℝ):=by unfold T; nlinarith
      by_cases hy4 : 4 ≤ y
      · have hquad : 2*D*T (u:ℝ) ≤ (y+s+1)^2/2:=by
          rw [hD']; nlinarith [sq_nonneg (y+s+1-2*T (u:ℝ))]
        have hm : (y+s+1)^2 ≤ 2*s*y*(y+1):=by
          have h1 : 0 ≤ y^2-2*y-4:=by nlinarith [sq_nonneg (y-4)]
          have h2 : 0 ≤ 2*y^2-s-3:=by nlinarith [sq_nonneg (y-4)]
          have hp:=mul_nonneg (show 0 ≤ s-1 by linarith) h2
          nlinarith [show 2*s*y*(y+1)-(y+s+1)^2 = y^2-2*y-4+(s-1)*(2*y^2-s-3) by ring]
        calc
          D * ((u:ℝ)+1-1)*((u:ℝ)+1-2) ≤ D*(2*T (u:ℝ)):=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp hD
          _ = 2*D*T (u:ℝ):=by ring
          _ ≤ (y+s+1)^2/2:=hquad
          _ ≤ (y+1)*y*s:=by linarith
          _ ≤ H*y*s:=hb
      · have hy4' : y < 4:=lt_of_not_ge hy4
        have hu2 : u ≤ 2:=by
          by_contra! h3
          have h3' : (3:ℝ) ≤ u:=by exact_mod_cast h3
          unfold T at hy
          nlinarith [mul_nonneg (sub_nonneg.mpr h3') (show 0 ≤ (u:ℝ)+4 by linarith)]
        have huc : u = 1 ∨ u = 2:=by omega
        rcases huc with rfl | rfl
        · norm_num
          exact mul_nonneg (mul_nonneg (by linarith) hy0) hs0
        · have h3 : 3 ≤ y:=by unfold T at hy; norm_num at hy; exact hy
          have hD2 : D = y+s-2:=by rw [hD']; norm_num [T]; ring
          rw [hD2]
          norm_num
          have hsmall : (y+s-2)*2 ≤ (y+1)*y*s:=by
            have hz : 0 ≤ (y-3)*(y+4):=mul_nonneg (by linarith) (by linarith)
            have hz' : 0 ≤ ((y+1)*y-12)*s:=mul_nonneg (by nlinarith) hs0
            have hz'' : 0 ≤ (y-1)*(s-1):=mul_nonneg (by linarith) (by linarith)
            nlinarith
          exact hsmall.trans hb
    · have hvT : T (2:ℝ) = 3:=by norm_num [T]
      have hs3 : 3 ≤ s:=by unfold T at hs; norm_num at hs; exact hs
      have hD' : D = y+s-1-T (u:ℝ):=by dsimp [D,A]; norm_num [T]; ring
      have hp : ((u:ℝ)+2-1)*((u:ℝ)+2-2) = 2*T (u:ℝ):=by unfold T; ring
      have hquad : 2*D*T (u:ℝ) ≤ (y+s-1)^2/2:=by
        rw [hD']; nlinarith [sq_nonneg (y+s-1-2*T (u:ℝ))]
      have hsmall : (y+s-1)^2/2 ≤ 2*y^2:=by
        have hfac:=mul_nonneg (show 0 ≤ y-s+1 by linarith) (show 0 ≤ 3*y+s-1 by linarith)
        nlinarith
      have hlarge : 2*y^2 ≤ (y+1)*y*s:=by
        have h1:=mul_nonneg (show 0 ≤ s-2 by linarith) (sq_nonneg y)
        have h2:=mul_nonneg hy0 hs0
        nlinarith
      calc
        D * ((u:ℝ)+2-1)*((u:ℝ)+2-2) = D*(2*T (u:ℝ)):=by rw [mul_assoc,hp]
        _ = 2*D*T (u:ℝ):=by ring
        _ ≤ (y+s-1)^2/2:=hquad
        _ ≤ 2*y^2:=hsmall
        _ ≤ (y+1)*y*s:=hlarge
        _ ≤ H*y*s:=hb
end
end CutArithmetic
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem ZhT (A : Finset V) (r : V) (hr : r∈A) :
    ((ZcR G A).erase r).card+(ZhP G A r).card=A.card-1:=by
  have hd : Disjoint ((ZcR G A).erase r) (ZhP G A r):=by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [ZhP,ZhR,Finset.mem_erase,Finset.mem_sdiff] at hx hy
    exact hy.2.2 hx.2
  rw [←Finset.card_union_of_disjoint hd]
  have he : (ZcR G A).erase r ∪ ZhP G A r = A.erase r:=by
    ext x
    simp only [ZhP,ZhR,ZcR,Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  rw [he,Finset.card_erase_of_mem hr]
set_option maxHeartbeats 2000000 in
theorem ZfF (A : Finset V) (r : ↥(A:Set V)) :
    (ZhP (G.induce (A:Set V)) Finset.univ r).card=(ZhP G A r.val).card:=by
  have h₁:=ZhT (G.induce (A:Set V)) Finset.univ r (Finset.mem_univ _)
  have h₂:=ZhT G A r.val r.property
  rw [Zfy G A r,Finset.card_univ] at h₁
  have hc : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  rw [hc] at h₁
  omega
set_option maxHeartbeats 2000000 in
theorem Zgg {A : Finset V} {r v : V} (hr : r∈A) (hv : v∈A)
    (hA : (G.induce (A:Set V)).Connected) :
    ((ZhP G A r).erase v).card+1 ≤ (Zge G A r v).card:=by
  let F:=(ZhP G A r).erase v
  have hF (x : V) (hx : x∈F) : x≠v ∧ x≠r ∧ x∈A ∧ (G.induce ((A.erase x:Finset V):Set V)).Connected:=by
    simpa only [F,ZhP,Finset.mem_erase,Zht] using hx
  have hinj : Set.InjOn (fun x : V => A.erase x) (F:Set V):=by
    intro x hx y hy h
    by_contra hn
    have hxm : x∈A.erase y:=Finset.mem_erase.mpr ⟨hn,(hF x hx).2.2.1⟩
    change A.erase x = A.erase y at h
    rw [←h] at hxm
    exact (Finset.notMem_erase x A) hxm
  have hnot : A∉F.image (fun x=>A.erase x):=by
    intro he
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp he
    have hm:=(hF x hx).2.2.1
    rw [←he] at hm
    exact (Finset.notMem_erase x A) hm
  have hsub : insert A (F.image (fun x=>A.erase x)) ⊆ Zge G A r v:=by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl|hS
    · exact (Zhq G).mpr ⟨(Zhx G).mpr ⟨⟨Finset.Subset.rfl,⟨r,hr⟩,hA⟩,hr⟩,hv⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hS
      obtain ⟨hxv,hxr,hxA,hconn⟩:=hF x hx
      have hr' : r∈A.erase x:=Finset.mem_erase.mpr ⟨Ne.symm hxr,hr⟩
      have hv' : v∈A.erase x:=Finset.mem_erase.mpr ⟨Ne.symm hxv,hv⟩
      exact (Zhq G).mpr ⟨(Zhx G).mpr ⟨⟨Finset.erase_subset _ _,⟨r,hr'⟩,hconn⟩,hr'⟩,hv'⟩
  have h:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj] at h
  exact h
theorem ZaA (t : ℕ) : 0 ≤ X (t:ℝ):=by
  rcases t with _|t
  · norm_num [X]
  · unfold X
    have h : (1:ℝ) ≤ (↑(t+1):ℝ):=by exact_mod_cast Nat.succ_pos t
    positivity
theorem Zaz {a b : ℕ} (h : a≤ b) : X (a:ℝ) ≤ X (b:ℝ):=by
  rcases a with _|a
  · simpa [X] using ZaA b
  · have ha : (1:ℝ) ≤ (↑(a+1):ℝ):=by exact_mod_cast Nat.succ_pos a
    have hab : (↑(a+1):ℝ) ≤ b:=by exact_mod_cast h
    unfold X
    exact div_le_div_of_nonneg_right (mul_le_mul hab (sub_le_sub_right hab _) (by linarith) (by positivity)) (by norm_num)
set_option maxHeartbeats 2000000 in
theorem Zlj (a b t s H K : ℝ)
    (ht : 0≤ t) (hs : 0≤ s) (hta : t+1≤ a) (hsb : s+1≤ b)
    (hH : a+X t≤ H) (hK : b+X s≤ K) (hXt : 0≤ X t) (hXs : 0≤ X s) :
    a+b-1+X (t+s)≤ H*K:=by
  have hHt : t≤ H-1:=by linarith
  have hKs : s≤ K-1:=by linarith
  have hh:=mul_le_mul hHt hKs hs (by linarith)
  unfold X at *
  nlinarith
set_option maxHeartbeats 2000000 in
theorem Zli (a b t s H K J R : ℝ)
    (ht : 0≤ t) (hs : 0≤ s) (hsb : s+1≤ b)
    (hH : a+X t≤ H) (hK : b+X s≤ K) (hXs : 0≤ X s)
    (hJ : 1+t≤ J) (hR : R+J=H+J*K) :
    a+b-1+X (t+s)≤ R:=by
  have hKs : s≤ K-1:=by linarith
  have hh:=mul_le_mul hJ hKs hs (by linarith)
  have hhh : t*s≤(J-1)*(K-1):=mul_le_mul (by linarith) hKs hs (by linarith)
  unfold X at *
  nlinarith
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zat (A : Finset V) (r : V) : Prop :=
  (A.card:ℝ)+X ((ZhP G A r).card:ℝ) ≤ ((Zlx G A r).card:ℝ)
theorem ZhS (A : Finset V) (r : V) (hr : r∈A) :
    (ZhP G A r).card+1≤ A.card:=by
  have h:=ZhT G A r hr
  have hp:=Finset.card_pos.mpr ⟨r,hr⟩
  omega
theorem Zlk (A : Finset V) (r : ↥(A:Set V))
    (h : Zat (G.induce (A:Set V)) Finset.univ r) :
    Zat G A r.val:=by
  unfold Zat at *
  rw [ZfG G A r,ZfF G A r,Finset.card_univ] at h
  have hc : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  rwa [hc] at h
set_option maxHeartbeats 2000000 in
theorem Split.ZlC {A B : Finset V} {v : V} (h : Split G A B v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (ha : 2≤ A.card) (hb : 2≤ B.card) (h₁ : Zat G A v) (h₂ : Zat G B v) :
    Zat G Finset.univ v:=by
  unfold Zat at *
  have hta : ((ZhP G A v).card:ℝ)+1≤ A.card:=by exact_mod_cast ZhS G A v (h.ZlL G)
  have hsb : ((ZhP G B v).card:ℝ)+1≤ B.card:=by exact_mod_cast ZhS G B v (h.ZlT G)
  have hh:=Zlj (A.card:ℝ) (B.card:ℝ) ((ZhP G A v).card:ℝ) ((ZhP G B v).card:ℝ)
    ((Zlx G A v).card:ℝ) ((Zlx G B v).card:ℝ)
    (by positivity) (by positivity) hta hsb h₁ h₂ (ZaA _) (ZaA _)
  have hs : (A.card:ℝ)+(B.card:ℝ)=(Fintype.card V:ℝ)+1:=by exact_mod_cast h.ZbO G
  rw [h.ZlD G,h.ZhX G hA hB ha hb,Finset.card_univ,Nat.cast_mul,Nat.cast_add]
  linarith
set_option maxHeartbeats 2000000 in
theorem Split.ZlB {A B : Finset V} {r v : V} (h : Split G A B v)
    (hr : r∈A) (hrv : r≠v)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (ha : 2≤ A.card) (hb : 2≤ B.card) (h₁ : Zat G A r) (h₂ : Zat G B v) :
    Zat G Finset.univ r:=by
  unfold Zat at *
  have hsb : ((ZhP G B v).card:ℝ)+1≤ B.card:=by exact_mod_cast ZhS G B v (h.ZlT G)
  have hm:=Zaz (Finset.card_erase_le (a:=v) (s:=ZhP G A r))
  have h₁' : (A.card:ℝ)+X (((ZhP G A r).erase v).card:ℝ) ≤ ((Zlx G A r).card:ℝ):=by linarith
  have hJ : 1+(((ZhP G A r).erase v).card:ℝ) ≤ ((Zge G A r v).card:ℝ):=by
    exact_mod_cast (show 1+((ZhP G A r).erase v).card ≤ (Zge G A r v).card by simpa [Nat.add_comm] using Zgg G hr (h.ZlL G) hA)
  have hR : ((Zlx G Finset.univ r).card:ℝ)+((Zge G A r v).card:ℝ)=
      ((Zlx G A r).card:ℝ)+((Zge G A r v).card:ℝ)*((Zlx G B v).card:ℝ):=by
    exact_mod_cast h.Ziq G hr hrv
  have hh:=Zli (A.card:ℝ) (B.card:ℝ) (((ZhP G A r).erase v).card:ℝ) ((ZhP G B v).card:ℝ)
    ((Zlx G A r).card:ℝ) ((Zlx G B v).card:ℝ) ((Zge G A r v).card:ℝ)
    ((Zlx G Finset.univ r).card:ℝ) (by positivity) (by positivity) hsb h₁' h₂ (ZaA _) hJ hR
  have hs : (A.card:ℝ)+(B.card:ℝ)=(Fintype.card V:ℝ)+1:=by exact_mod_cast h.ZbO G
  rw [h.ZhW G hr hrv hA hB ha hb,Finset.card_univ,Nat.cast_add]
  linarith
set_option maxHeartbeats 2000000 in
theorem ZlA (n : ℕ) : ∀ (W : Type u) [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) (r : W), Fintype.card W=n → K.Connected → Zat K Finset.univ r:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ K r hn hK
    by_cases hsmall : Fintype.card W < 2
    · have ht:=ZhS K Finset.univ r (Finset.mem_univ _)
      rw [Finset.card_univ] at ht
      have hz : (ZhP K Finset.univ r).card=0:=by omega
      have hc : (K.induce ((Finset.univ:Finset W):Set W)).Connected:=by
        rw [Finset.coe_univ]
        exact (SimpleGraph.induceUnivIso K).connected_iff.mpr hK
      have hh:=ZlE K hc (Finset.mem_univ r)
      unfold Zat
      rw [hz]
      norm_num [X]
      exact_mod_cast hh
    · have hlarge : 2≤ Fintype.card W:=by omega
      by_cases htwo : Zax K
      · have hcut : ZcR K Finset.univ=∅:=by
          ext v
          have he : ((Finset.univ.erase v:Finset W):Set W)={v}ᶜ:=by ext x; simp
          simp only [ZcR,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_not]
          rw [he]
          exact htwo.2 v
        have ht : (ZhP K Finset.univ r).card=Fintype.card W-1:=by
          simp [ZhP,ZhR,hcut,Finset.card_erase_of_mem]
        have hh:=htwo.ZlH K hlarge r
        have hh' : (Fintype.card W:ℝ)*((Fintype.card W:ℝ)-1)+2≤ 2*((Zlx K Finset.univ r).card:ℝ):=by
          have hc : (Fintype.card W:ℝ)*((Fintype.card W-1:ℕ):ℝ)+2≤ 2*((Zlx K Finset.univ r).card:ℝ):=by exact_mod_cast hh
          rw [Nat.cast_sub (by omega : 1≤ Fintype.card W)] at hc
          simpa using hc
        unfold Zat
        rw [ht,Finset.card_univ,Nat.cast_sub (by omega : 1≤ Fintype.card W)]
        unfold X
        nlinarith
      · have hcut : ∃ v : W, ¬ (K.induce ({v}ᶜ:Set W)).Connected:=by
          by_contra! hh
          exact htwo ⟨hK,hh⟩
        obtain ⟨v,hv⟩:=hcut
        obtain ⟨A,B,hs,hA,hB,ha,hb,haN,hbN⟩:=Zdo K v hK hv hlarge
        have hAcard : Fintype.card ↥(A:Set W)=A.card:=Fintype.card_coe A
        have hBcard : Fintype.card ↥(B:Set W)=B.card:=Fintype.card_coe B
        have IA (x : W) (hx : x∈A) : Zat K A x :=
          Zlk K A ⟨x,hx⟩ (ih A.card (by omega) ↥(A:Set W) (K.induce (A:Set W)) ⟨x,hx⟩ hAcard hA)
        have IB (x : W) (hx : x∈B) : Zat K B x :=
          Zlk K B ⟨x,hx⟩ (ih B.card (by omega) ↥(B:Set W) (K.induce (B:Set W)) ⟨x,hx⟩ hBcard hB)
        by_cases hr : r=v
        · subst r
          exact hs.ZlC K hA hB ha hb (IA v (hs.ZlL K)) (IB v (hs.ZlT K))
        · rcases hs.mem_or K r with hrA|hrB
          · exact hs.ZlB K hrA hr hA hB ha hb (IA r hrA) (IB v (hs.ZlT K))
          · exact hs.symm.ZlB K hrB hr hB hA hb ha (IB r hrB) (IA v (hs.ZlL K))
theorem ZnD (hG : G.Connected) (r : V) : Zat G Finset.univ r :=
  ZlA (Fintype.card V) V G r rfl hG
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem ZcS (A : Finset V) : ZcR G A ⊆ A:=by
  exact Finset.filter_subset _ _
theorem ZfE (A : Finset V) :
    (ZhR (G.induce (A:Set V)) Finset.univ).card=(ZhR G A).card:=by
  unfold ZhR
  rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_univ,Finset.inter_eq_left.mpr (ZcS G A),Zfx G A,Finset.card_univ]
  have hc : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  rw [hc]
set_option maxHeartbeats 1000000 in
theorem Zib (n : ℕ) : ∀ (W : Type u) [Fintype W] [DecidableEq W]
    (K : SimpleGraph W), Fintype.card W=n → 2≤ n → K.Connected →
    2≤(ZhR K Finset.univ).card:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ K hn hlarge hK
    by_cases htwo : Zax K
    · have he : ZcR K Finset.univ=∅:=by
        ext v
        have he : ((Finset.univ.erase v:Finset W):Set W)={v}ᶜ:=by ext x; simp
        simp only [ZcR,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_not]
        rw [he]
        exact htwo.2 v
      simp [ZhR,he,hn,hlarge]
    · have hcut : ∃ v : W, ¬ (K.induce ({v}ᶜ:Set W)).Connected:=by
        by_contra! hh
        exact htwo ⟨hK,hh⟩
      obtain ⟨v,hv⟩:=hcut
      obtain ⟨A,B,hs,hA,hB,ha,hb,haN,hbN⟩:=Zdo K v hK hv (by omega)
      have hAcard : Fintype.card ↥(A:Set W)=A.card:=Fintype.card_coe A
      have hBcard : Fintype.card ↥(B:Set W)=B.card:=Fintype.card_coe B
      have IA:=ih A.card (by omega) ↥(A:Set W) (K.induce (A:Set W)) hAcard ha hA
      have IB:=ih B.card (by omega) ↥(B:Set W) (K.induce (B:Set W)) hBcard hb hB
      rw [ZfE K A] at IA
      rw [ZfE K B] at IB
      rw [hs.ZhU K hA hB ha hb,Finset.card_union_of_disjoint (hs.ZhV K)]
      have hA' : 1≤((ZhR K A).erase v).card:=by
        by_cases hh : v∈ZhR K A
        · rw [Finset.card_erase_of_mem hh]; omega
        · rw [Finset.erase_eq_of_notMem hh]; exact le_trans (by decide) IA
      have hB' : 1≤((ZhR K B).erase v).card:=by
        by_cases hh : v∈ZhR K B
        · rw [Finset.card_erase_of_mem hh]; omega
        · rw [Finset.erase_eq_of_notMem hh]; exact le_trans (by decide) IB
      omega
theorem Zia (hG : G.Connected) (h : 2≤ Fintype.card V) :
    2≤(ZhR G Finset.univ).card :=
  Zib (Fintype.card V) V G rfl h hG
theorem ZhQ (hG : G.Connected) (h : 2≤ Fintype.card V) (r : V) :
    1≤(ZhP G Finset.univ r).card:=by
  have hh:=Zia G hG h
  unfold ZhP
  by_cases hr : r∈ZhR G Finset.univ
  · rw [Finset.card_erase_of_mem hr]; omega
  · rw [Finset.erase_eq_of_notMem hr]; omega
def Zcx (A R : Finset V) : Finset (Finset V) :=
  (Zcj G A).filter fun S => R⊆S
theorem Zho {A R S : Finset V} :
    S∈Zcx G A R ↔ S∈Zcj G A ∧ R⊆S:=by simp [Zcx]
set_option maxHeartbeats 1000000 in
theorem Zax.Zcy (hG : Zax G) (hn : 2≤ Fintype.card V) (R : Finset V) :
    (Finset.univ \ R).card+1≤(Zcx G Finset.univ R).card:=by
  let F : Finset V:=Finset.univ \ R
  let A : Finset V:=Finset.univ
  have hF (x : V) (hx : x∈F) : x∉R:=by simpa [F] using hx
  have hinj : Set.InjOn (fun x : V => A.erase x) (F:Set V):=by
    intro x hx y hy he
    by_contra hn
    have hm : x∈A.erase y:=Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
    change A.erase x=A.erase y at he
    rw [←he] at hm
    exact (Finset.notMem_erase x A) hm
  have hnot : A∉F.image (fun x=>A.erase x):=by
    intro he
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp he
    have hm : x∈A:=Finset.mem_univ _
    rw [←he] at hm
    exact (Finset.notMem_erase x A) hm
  have hsub : insert A (F.image (fun x=>A.erase x)) ⊆ Zcx G A R:=by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl|hS
    · apply (Zho G).mpr
      have hconn : (G.induce (A:Set V)).Connected:=by
        change (G.induce ((Finset.univ:Finset V):Set V)).Connected
        rw [Finset.coe_univ]
        exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG.1
      obtain ⟨x⟩:=hconn.nonempty
      exact ⟨(Zhn G).mpr ⟨Finset.Subset.rfl,⟨x.val,x.property⟩, hconn⟩,Finset.subset_univ _⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hS
      have he : ((A.erase x:Finset V):Set V)={x}ᶜ:=by ext y; simp [A]
      have hc : (G.induce ((A.erase x:Finset V):Set V)).Connected:=by rw [he]; exact hG.2 x
      have hne : (A.erase x).Nonempty:=by
        obtain ⟨y⟩:=hc.nonempty
        exact ⟨y.val,y.property⟩
      exact (Zho G).mpr ⟨(Zhn G).mpr ⟨Finset.erase_subset _ _,hne,hc⟩,fun y hy=>Finset.mem_erase.mpr ⟨fun he=>hF x hx (he ▸ hy),Finset.mem_univ _⟩⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj] at hh
  exact hh
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
structure Zav (T A B : Finset V) (v : V) : Prop where
  cover : A∪B=T
  inter : A∩B={v}
  nocross : ∀ x∈A, ∀ y∈B, x≠v → y≠v → ¬G.Adj x y
theorem Zav.ZgA {T A B : Finset V} {v : V} (h : Zav G T A B v) : A⊆T:=by
  rw [←h.cover]; exact Finset.subset_union_left
theorem Zav.ZkD {T A B : Finset V} {v : V} (h : Zav G T A B v) : B⊆T:=by
  rw [←h.cover]; exact Finset.subset_union_right
theorem Zav.ZlL {T A B : Finset V} {v : V} (h : Zav G T A B v) : v∈A:=by
  have hv : v∈A∩B:=by rw [h.inter]; simp
  exact (Finset.mem_inter.mp hv).1
theorem Zav.ZlT {T A B : Finset V} {v : V} (h : Zav G T A B v) : v∈B:=by
  have hv : v∈A∩B:=by rw [h.inter]; simp
  exact (Finset.mem_inter.mp hv).2
theorem Zav.mem_or {T A B : Finset V} {v x : V} (h : Zav G T A B v) (hx : x∈T) : x∈A ∨ x∈B:=by
  rw [←h.cover] at hx
  exact Finset.mem_union.mp hx
theorem Zav.Zdi {T A B : Finset V} {v x : V} (h : Zav G T A B v) (hx : x∈A) (hy : x∈B) : x=v:=by
  have hh:=Finset.mem_inter.mpr ⟨hx,hy⟩
  rw [h.inter] at hh
  exact Finset.mem_singleton.mp hh
theorem Zav.symm {T A B : Finset V} {v : V} (h : Zav G T A B v) : Zav G T B A v:=by
  refine ⟨by rw [Finset.union_comm,h.cover],by rw [Finset.inter_comm,h.inter],?_⟩
  intro x hx y hy hxr hyr ha
  exact h.nocross y hy x hx hyr hxr ha.symm
theorem ZgL (T : Finset V) (A B : Finset ↥(T:Set V)) :
    lift T (A∪B)=lift T A∪lift T B:=by
  unfold lift
  rw [Finset.map_union]
theorem ZgG (T : Finset V) (A B : Finset ↥(T:Set V)) :
    lift T (A∩B)=lift T A∩lift T B:=by
  unfold lift
  rw [Finset.map_inter]
theorem ZgH (T : Finset V) (v : ↥(T:Set V)) :
    lift T {v}={v.val}:=by simp [lift]
set_option maxHeartbeats 2000000 in
theorem Zmt {T : Finset V} {v : V}
    (hc : (G.induce (T:Set V)).Connected) (hv : v∈T)
    (hcut : ¬(G.induce ((T.erase v:Finset V):Set V)).Connected) (hn : 2≤ T.card) :
    ∃ A B : Finset V, Zav G T A B v ∧
      (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected ∧
      2≤ A.card ∧ 2≤ B.card ∧ A.card< T.card ∧ B.card< T.card:=by
  let K:=G.induce (T:Set V)
  let z : ↥(T:Set V):=⟨v,hv⟩
  have hK : ¬(K.induce ({z}ᶜ:Set ↥(T:Set V))).Connected:=by
    intro h
    have he : ((Finset.univ.erase z:Finset ↥(T:Set V)):Set ↥(T:Set V))={z}ᶜ:=by ext x; simp
    have hh:=(Zfs G T (Finset.univ.erase z)).mp (by rwa [he])
    rw [ZgE,ZgM] at hh
    exact hcut hh
  have hcard : Fintype.card ↥(T:Set V)=T.card:=Fintype.card_coe T
  obtain ⟨A,B,hs,hA,hB,ha,hb,haT,hbT⟩:=Zdo K z hc hK (by rw [hcard]; exact hn)
  refine ⟨lift T A,lift T B,?_,(Zfs G T A).mp hA,(Zfs G T B).mp hB,by simpa using ha,by simpa using hb,by simpa [hcard] using haT,by simpa [hcard] using hbT⟩
  refine ⟨?_,?_,?_⟩
  · rw [←ZgL,hs.cover,ZgM]
  · rw [←ZgG,hs.inter,ZgH]
  · intro x hx y hy hxr hyr ha
    obtain ⟨a,ha',rfl⟩:=Finset.mem_map.mp hx
    obtain ⟨b,hb',rfl⟩:=Finset.mem_map.mp hy
    exact hs.nocross a ha' b hb' (fun he=>hxr (congrArg Subtype.val he)) (fun he=>hyr (congrArg Subtype.val he)) ha
def Zay (A : Finset V) : Prop :=
  (G.induce (A:Set V)).Connected ∧ ∀ v∈A, (G.induce ((A.erase v:Finset V):Set V)).Connected
set_option maxHeartbeats 2000000 in
theorem Znp (A : Finset V) :
    Zay G A ↔ Zax (G.induce (A:Set V)):=by
  unfold Zay Zax
  constructor
  · rintro ⟨hc,hd⟩
    refine ⟨hc,fun z=>?_⟩
    have he : ((Finset.univ.erase z:Finset ↥(A:Set V)):Set ↥(A:Set V))={z}ᶜ:=by ext x; simp
    rw [←he]
    apply (Zfs G A (Finset.univ.erase z)).mpr
    rw [ZgE,ZgM]
    exact hd z.val z.property
  · rintro ⟨hc,hd⟩
    refine ⟨hc,fun z hz=>?_⟩
    let x : ↥(A:Set V):=⟨z,hz⟩
    have he : ((Finset.univ.erase x:Finset ↥(A:Set V)):Set ↥(A:Set V))={x}ᶜ:=by ext y; simp
    have hh:=(Zfs G A (Finset.univ.erase x)).mp (by rw [he]; exact hd x)
    rw [ZgE,ZgM] at hh
    exact hh
set_option maxHeartbeats 2000000 in
theorem Zav.Zcu {T A B U : Finset V} {v : V}
    (h : Zav G T A B v) (hUT : U⊆T) (hv : v∉U)
    (hc : (G.induce (U:Set V)).Connected) :
    U⊆A ∨ U⊆B:=by
  by_contra! hh
  obtain ⟨x,hx,hxA⟩:=Finset.not_subset.mp hh.1
  obtain ⟨y,hy,hyB⟩:=Finset.not_subset.mp hh.2
  have hxB:=(h.mem_or G (hUT hx)).resolve_left hxA
  have hyA:=(h.mem_or G (hUT hy)).resolve_right hyB
  let P : Set ↥(U:Set V):={z|z.val∈A}
  have hP : P.Nonempty:=⟨⟨y,hy⟩,hyA⟩
  have hPc : Pᶜ.Nonempty:=⟨⟨x,hx⟩,hxA⟩
  obtain ⟨a,ha,b,hb,hadj⟩:=Zcq (G.induce (U:Set V)) hc P hP hPc
  have hbB:=(h.mem_or G (hUT b.property)).resolve_left hb
  exact h.nocross a.val ha b.val hbB (fun h=>hv (h ▸ a.property)) (fun h=>hv (h ▸ b.property)) hadj
set_option maxHeartbeats 2000000 in
theorem Zav.Zns {T A B U : Finset V} {v : V}
    (h : Zav G T A B v) (hUT : U⊆T) (hc : Zay G U) :
    U⊆A ∨ U⊆B:=by
  by_cases hv : v∈U
  · have hdel:=hc.2 v hv
    have hh:=h.Zcu G ((Finset.erase_subset v U).trans hUT) (Finset.notMem_erase _ _) hdel
    rcases hh with hA|hB
    · left; intro x hx
      by_cases hh : x=v
      · subst x; exact h.ZlL G
      · exact hA (Finset.mem_erase.mpr ⟨hh,hx⟩)
    · right; intro x hx
      by_cases hh : x=v
      · subst x; exact h.ZlT G
      · exact hB (Finset.mem_erase.mpr ⟨hh,hx⟩)
  · exact h.Zcu G hUT hv hc.1
def Zal (T B : Finset V) : Prop :=
  B⊆T ∧ Zay G B ∧ 2≤ B.card ∧
    ∀ C : Finset V, B⊆C → C⊆T → Zay G C → C=B
theorem Zal.Zkz {T A B : Finset V} (h : Zal G T B) (hBA : B⊆A) (hAT : A⊆T) :
    Zal G A B :=
  ⟨hBA,h.2.1,h.2.2.1,fun C hBC hCA hC=>h.2.2.2 C hBC (hCA.trans hAT) hC⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
structure Zac (T B : Finset V) where
  sets : V→Finset V
  root_mem : ∀ b∈B, b∈sets b
  subset : ∀ b∈B, sets b⊆T
  inter : ∀ b∈B, sets b∩B={b}
  cover : ∀ x∈T, ∃ b∈B, x∈sets b
  disj : ∀ b∈B, ∀ c∈B, b≠c → Disjoint (sets b) (sets c)
  connected : ∀ b∈B, (G.induce (sets b:Set V)).Connected
  cross : ∀ b∈B, ∀ c∈B, b≠c → ∀ x∈sets b, ∀ y∈sets c, G.Adj x y → x=b ∧ y=c
set_option maxHeartbeats 2000000 in
def Zac.Zno (B : Finset V) : Zac G B B where
  sets b:={b}
  root_mem:=by simp
  subset:=by intro b hb; exact Finset.singleton_subset_iff.mpr hb
  inter:=by
    intro b hb
    ext x
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor <;> intro h
    · exact h.1
    · exact ⟨h,h ▸ hb⟩
  cover:=by intro x hx; exact ⟨x,hx,by simp⟩
  disj:=by intro b hb c hc hbc; simpa using hbc
  connected:=by intro b hb; rw [Finset.coe_singleton]; exact Zmf G b
  cross:=by intro b hb c hc hbc x hx y hy ha; exact ⟨Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy⟩
theorem Zac.ZlU {T B : Finset V} (h : Zac G T B)
    {b c x : V} (hb : b∈B) (hc : c∈B) (hx : x∈h.sets b) (hy : x∈h.sets c) :
    b=c:=by
  by_contra hn
  exact (Finset.disjoint_left.mp (h.disj b hb c hc hn)) hx hy
set_option maxHeartbeats 2000000 in
def Zac.extend {T L R B : Finset V} {v : V}
    (h : Zav G T L R v) (hBL : B⊆L)
    (hR : (G.induce (R:Set V)).Connected) (C : Zac G L B) :
    Zac G T B:=by
  let z:=Classical.choose (C.cover v (h.ZlL G))
  have hz : z∈B:=(Classical.choose_spec (C.cover v (h.ZlL G))).1
  have hvz : v∈C.sets z:=(Classical.choose_spec (C.cover v (h.ZlL G))).2
  let D : V→Finset V:=fun b=>if b=z then C.sets b∪R else C.sets b
  have hmono (b : V) : C.sets b⊆D b:=by
    by_cases hb : b=z
    · simp [D,hb,Finset.subset_union_left]
    · simp [D,hb]
  have hD (b : V) : D b = C.sets b ∪ (if b=z then R else ∅):=by
    by_cases hb : b=z <;> simp [D,hb]
  have hv_other (b : V) (hb : b∈B) (hbz : b≠z) : v∉C.sets b:=by
    intro hm
    exact hbz (C.ZlU G hb hz hm hvz)
  have hRold (b : V) (hb : b∈B) (hbz : b≠z) : Disjoint R (C.sets b):=by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    have he:=h.Zdi G (C.subset b hb hxC) hxR
    exact hv_other b hb hbz (he ▸ hxC)
  have hRoot (b : V) (hb : b∈B) : b∈D b:=hmono b (C.root_mem b hb)
  have hsub (b : V) (hb : b∈B) : D b⊆T:=by
    rw [hD]
    intro x hx
    rcases Finset.mem_union.mp hx with hC|hR'
    · exact h.ZgA G (C.subset b hb hC)
    · by_cases he : b=z
      · exact h.ZkD G (by simpa [he] using hR')
      · simp [he] at hR'
  have hdisj (b : V) (hb : b∈B) (c : V) (hc : c∈B) (hbc : b≠c) : Disjoint (D b) (D c):=by
    by_cases hbz : b=z <;> by_cases hcz : c=z
    · exact (hbc (hbz.trans hcz.symm)).elim
    · rw [show D b=C.sets b∪R by simp [D,hbz],show D c=C.sets c by simp [D,hcz],Finset.disjoint_union_left]
      exact ⟨C.disj b hb c hc hbc,hRold c hc hcz⟩
    · rw [show D b=C.sets b by simp [D,hbz],show D c=C.sets c∪R by simp [D,hcz],Finset.disjoint_union_right]
      exact ⟨C.disj b hb c hc hbc,(hRold b hb hbz).symm⟩
    · simpa [D,hbz,hcz] using C.disj b hb c hc hbc
  refine ⟨D,hRoot,hsub,?_,?_,hdisj,?_,?_⟩
  · intro b hb
    ext x
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hxD,hxB⟩
      rw [hD,Finset.mem_union] at hxD
      rcases hxD with hxC|hxR
      · have hh:=Finset.mem_inter.mpr ⟨hxC,hxB⟩
        rw [C.inter b hb] at hh
        exact Finset.mem_singleton.mp hh
      · by_cases hbz : b=z
        · have hxR' : x∈R:=by simpa [hbz] using hxR
          have hxv:=h.Zdi G (hBL hxB) hxR'
          have hxC : x∈C.sets z:=hxv.symm ▸ hvz
          have hh:=Finset.mem_inter.mpr ⟨hxC,hxB⟩
          rw [C.inter z hz] at hh
          exact (Finset.mem_singleton.mp hh).trans hbz.symm
        · simp [hbz] at hxR
    · intro he
      subst x
      exact ⟨hRoot b hb,hb⟩
  · intro x hx
    rcases h.mem_or G hx with hxL|hxR
    · obtain ⟨b,hb,hx⟩:=C.cover x hxL
      exact ⟨b,hb,hmono b hx⟩
    · exact ⟨z,hz,by simp [D,hxR]⟩
  · intro b hb
    by_cases hbz : b=z
    · subst b
      rw [show D z=C.sets z∪R by simp [D],Finset.coe_union]
      exact G.induce_union_connected (C.connected z hz).preconnected hR.preconnected ⟨v,hvz,h.ZlT G⟩
    · rw [show D b=C.sets b by simp [D,hbz]]
      exact C.connected b hb
  · intro b hb c hc hbc x hx y hy ha
    by_cases hbz : b=z <;> by_cases hcz : c=z
    · exact (hbc (hbz.trans hcz.symm)).elim
    · have hyC : y∈C.sets c:=by simpa [D,hcz] using hy
      have hxC : x∈C.sets b:=by
        have hx' : x∈C.sets b∪R:=by simpa [D,hbz] using hx
        rcases Finset.mem_union.mp hx' with hx'|hxR
        · exact hx'
        · by_cases hxv : x=v
          · subst x; simpa [hbz] using hvz
          · exact (h.nocross y (C.subset c hc hyC) x hxR (fun he=>hv_other c hc hcz (he ▸ hyC)) hxv ha.symm).elim
      exact C.cross b hb c hc hbc x hxC y hyC ha
    · have hxC : x∈C.sets b:=by simpa [D,hbz] using hx
      have hyC : y∈C.sets c:=by
        have hy' : y∈C.sets c∪R:=by simpa [D,hcz] using hy
        rcases Finset.mem_union.mp hy' with hy'|hyR
        · exact hy'
        · by_cases hyv : y=v
          · subst y; simpa [hcz] using hvz
          · exact (h.nocross x (C.subset b hb hxC) y hyR (fun he=>hv_other b hb hbz (he ▸ hxC)) hyv ha).elim
      exact C.cross b hb c hc hbc x hxC y hyC ha
    · exact C.cross b hb c hc hbc x (by simpa [D,hbz] using hx) y (by simpa [D,hcz] using hy) ha
set_option maxHeartbeats 2000000 in
theorem Zbx (n : ℕ) (T B : Finset V) (hn : T.card=n)
    (hT : (G.induce (T:Set V)).Connected) (hB : Zal G T B) :
    Nonempty (Zac G T B):=by
  induction n using Nat.strong_induction_on generalizing T B with
  | h n ih =>
    by_cases htwo : Zay G T
    · have he : T=B:=hB.2.2.2 T hB.1 Finset.Subset.rfl htwo
      subst T
      exact ⟨Zac.Zno G B⟩
    · have hcard:=Finset.card_le_card hB.1
      have hnT : 2≤ T.card:=le_trans hB.2.2.1 hcard
      have hc : ∃ v∈T, ¬(G.induce ((T.erase v:Finset V):Set V)).Connected:=by
        by_contra! hh
        exact htwo ⟨hT,hh⟩
      obtain ⟨v,hv,hvcut⟩:=hc
      obtain ⟨L,R,hs,hL,hR,hl,hr,hlT,hrT⟩:=Zmt G hT hv hvcut hnT
      rcases hs.Zns G hB.1 hB.2.1 with hBL|hBR
      · obtain ⟨C⟩:=ih L.card (by omega) L B rfl hL (hB.Zkz G hBL (hs.ZgA G))
        exact ⟨C.extend G hs hBL hR⟩
      · obtain ⟨C⟩:=ih R.card (by omega) R B rfl hR (hB.Zkz G hBR (hs.ZkD G))
        exact ⟨C.extend G (hs.symm G) hBR hL⟩
theorem Zbw (T B : Finset V) (hT : (G.induce (T:Set V)).Connected) (hB : Zal G T B) :
    Nonempty (Zac G T B) :=
  Zbx G T.card T B rfl hT hB
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zcw (B : Finset V) (C : V→Finset V) (D : Finset V)
    (hB : (G.induce (B:Set V)).Connected) (hD : D⊆B)
    (hC : ∀ d∈D, d∈C d ∧ (G.induce (C d:Set V)).Connected) :
    (G.induce ((B∪D.biUnion C:Finset V):Set V)).Connected:=by
  induction D using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty,Finset.union_empty]; exact hB
  | @insert a D ha ih =>
    have haB : a∈B:=hD (Finset.mem_insert_self _ _)
    have haC:=hC a (Finset.mem_insert_self _ _)
    have hD' : D⊆B:=fun x hx=>hD (Finset.mem_insert_of_mem hx)
    have hC' : ∀ d∈D, d∈C d ∧ (G.induce (C d:Set V)).Connected:=fun d hd=>hC d (Finset.mem_insert_of_mem hd)
    have h:=ih hD' hC'
    rw [Finset.biUnion_insert,←Finset.union_assoc,Finset.union_comm B (C a),Finset.union_assoc]
    rw [Finset.coe_union]
    exact G.induce_union_connected haC.2.preconnected h.preconnected ⟨a,haC.1,Finset.mem_union_left _ haB⟩
def Zac.rest {T B : Finset V} (C : Zac G T B) (b : V) : Finset V :=
  B ∪ (B.erase b).biUnion C.sets
set_option maxHeartbeats 2000000 in
theorem Zac.Zkx {T B : Finset V} (C : Zac G T B) {b x : V} :
    x∈C.rest G b ↔ x∈B ∨ ∃ c∈B, c≠b ∧ x∈C.sets c:=by
  unfold Zac.rest
  rw [Finset.mem_union,Finset.mem_biUnion]
  constructor
  · rintro (h|⟨c,hc,hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c,(Finset.mem_erase.mp hc).2,(Finset.mem_erase.mp hc).1,hx⟩
  · rintro (h|⟨c,hc,hcb,hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c,Finset.mem_erase.mpr ⟨hcb,hc⟩,hx⟩
theorem Zac.Zkt {T B : Finset V} (C : Zac G T B)
    (hB : (G.induce (B:Set V)).Connected) (b : V) :
    (G.induce (C.rest G b:Set V)).Connected :=
  Zcw G B C.sets (B.erase b) hB (Finset.erase_subset _ _)
    (fun c hc=>⟨C.root_mem c (Finset.mem_erase.mp hc).2,C.connected c (Finset.mem_erase.mp hc).2⟩)
set_option maxHeartbeats 2000000 in
theorem Zac.Zkw {T B : Finset V} (C : Zac G T B) (b : V) (hb : b∈B) :
    (C.rest G b).erase b=(B.erase b)∪(B.erase b).biUnion C.sets:=by
  ext x
  rw [Finset.mem_erase,C.Zkx G,Finset.mem_union,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨hxb,hxB|⟨c,hc,hcb,hx⟩⟩
    · exact Or.inl ⟨hxb,hxB⟩
    · exact Or.inr ⟨c,Finset.mem_erase.mpr ⟨hcb,hc⟩,hx⟩
  · rintro (⟨hxb,hxB⟩|⟨c,hc,hx⟩)
    · exact ⟨hxb,Or.inl hxB⟩
    · obtain ⟨hcb,hcB⟩:=Finset.mem_erase.mp hc
      refine ⟨?_,Or.inr ⟨c,hcB,hcb,hx⟩⟩
      intro he
      subst x
      exact hcb (C.ZlU G hcB hb hx (C.root_mem b hb))
theorem Zac.Zkv {T B : Finset V} (C : Zac G T B)
    (hB : Zay G B) (b : V) (hb : b∈B) :
    (G.induce (((C.rest G b).erase b:Finset V):Set V)).Connected:=by
  rw [C.Zkw G b hb]
  exact Zcw G (B.erase b) C.sets (B.erase b) (hB.2 b hb) Finset.Subset.rfl
    (fun c hc=>⟨C.root_mem c (Finset.mem_erase.mp hc).2,C.connected c (Finset.mem_erase.mp hc).2⟩)
set_option maxHeartbeats 2000000 in
theorem Zac.Zmu {T B : Finset V} (C : Zac G T B) (b : V) (hb : b∈B) :
    Zav G T (C.sets b) (C.rest G b) b:=by
  refine ⟨?_,?_,?_⟩
  · ext x
    rw [Finset.mem_union,C.Zkx G]
    constructor
    · rintro (hx|hx|⟨c,hc,hcb,hx⟩)
      · exact C.subset b hb hx
      · exact C.subset x hx (C.root_mem x hx)
      · exact C.subset c hc hx
    · intro hx
      obtain ⟨c,hc,hxC⟩:=C.cover x hx
      by_cases hcb : c=b
      · subst c; exact Or.inl hxC
      · exact Or.inr (Or.inr ⟨c,hc,hcb,hxC⟩)
  · ext x
    rw [Finset.mem_inter,C.Zkx G,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hxB|⟨c,hc,hcb,hy⟩⟩
      · have hh:=Finset.mem_inter.mpr ⟨hx,hxB⟩
        rw [C.inter b hb] at hh
        exact Finset.mem_singleton.mp hh
      · exact (hcb (C.ZlU G hc hb hy hx)).elim
    · intro he
      subst x
      exact ⟨C.root_mem b hb,Or.inl hb⟩
  · intro x hx y hy hxb hyb ha
    rw [C.Zkx G] at hy
    rcases hy with hyB|⟨c,hc,hcb,hyC⟩
    · exact hxb (C.cross b hb y hyB (Ne.symm hyb) x hx y (C.root_mem y hyB) ha).1
    · exact hxb (C.cross b hb c hc (Ne.symm hcb) x hx y hyC ha).1
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem Zac.ZaM {B : Finset V} (C : Zac G Finset.univ B) {b : V} (hb : b∈B) :
    Split G (C.sets b) (C.rest G b) b :=
  let h:=C.Zmu G b hb
  ⟨h.cover,h.inter,h.nocross⟩
theorem Zac.Zku {T B : Finset V} (C : Zac G T B) (b : V) :
    B⊆C.rest G b:=by intro x hx; exact (C.Zkx G).mpr (Or.inl hx)
set_option maxHeartbeats 1000000 in
theorem Zac.ZcK {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB2 : 2≤ B.card) (b : V) (hb : b∈B) :
    b∈ZcR G Finset.univ ↔ 2≤(C.sets b).card:=by
  have hs:=C.ZaM G hb
  have hrest : 2≤(C.rest G b).card:=hB2.trans (Finset.card_le_card (C.Zku G b))
  constructor
  · intro hc
    by_contra! hh
    have hCpos : 0<(C.sets b).card:=Finset.card_pos.mpr ⟨b,C.root_mem b hb⟩
    have hC : C.sets b={b}:=by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (C.root_mem b hb))
      simp; omega
    have hU : C.rest G b=Finset.univ:=by
      have hcov:=hs.cover
      rw [hC,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (hs.ZlT G))] at hcov
      exact hcov
    have hconn:=C.Zkv G hB b hb
    rw [hU] at hconn
    exact (Finset.mem_filter.mp hc).2 hconn
  · intro hC
    exact hs.ZlI G hC hrest
theorem Zac.Zir {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) {b x : V} (hb : b∈B) (hx : x∈C.sets b) (hxb : x≠b) :
    x∈ZcR G Finset.univ ↔ x∈ZcR G (C.sets b) :=
  (C.ZaM G hb).ZcW G hx hxb (C.Zkt G hB.1 b)
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zac.active {T B : Finset V} (C : Zac G T B) : Finset V :=
  B.filter fun b=>2≤(C.sets b).card
def Zac.ZbB {T B : Finset V} (C : Zac G T B) (b : V) : Finset V :=
  (ZcR G (C.sets b)).erase b
def Zac.ZbE {T B : Finset V} (C : Zac G T B) (b : V) : Finset V :=
  ZhP G (C.sets b) b
theorem Zac.ZaC {T B : Finset V} (C : Zac G T B) : C.active G⊆B :=
  Finset.filter_subset _ _
theorem Zac.ZbJ {T B : Finset V} (C : Zac G T B) {b : V}
    (hb : b∈B) (h : b∉C.active G) : C.sets b={b}:=by
  have hCpos : 0<(C.sets b).card:=Finset.card_pos.mpr ⟨b,C.root_mem b hb⟩
  have hn : ¬2≤(C.sets b).card:=fun hc=>h (Finset.mem_filter.mpr ⟨hb,hc⟩)
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (C.root_mem b hb))
  simp; omega
theorem Zac.Zis {T B : Finset V} (C : Zac G T B) {b x : V}
    (hb : b∈B) (hx : x∈C.sets b) (hxb : x≠b) : x∉B:=by
  intro hxB
  have h:=Finset.mem_inter.mpr ⟨hx,hxB⟩
  rw [C.inter b hb] at h
  exact hxb (Finset.mem_singleton.mp h)
set_option maxHeartbeats 2000000 in
theorem Zac.Zda {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB2 : 2≤ B.card) :
    ZcR G Finset.univ=C.active G ∪ (C.active G).biUnion (C.ZbB G):=by
  ext x
  rw [Finset.mem_union,Finset.mem_biUnion]
  constructor
  · intro hx
    by_cases hxB : x∈B
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxB,(C.ZcK G hB hB2 x hxB).mp hx⟩)
    · obtain ⟨b,hb,hxb⟩:=C.cover x (Finset.mem_univ _)
      have hne : x≠b:=fun he=>hxB (he.symm ▸ hb)
      have hbA : b∈C.active G:=by
        by_contra hn
        rw [C.ZbJ G hb hn] at hxb
        exact hne (Finset.mem_singleton.mp hxb)
      exact Or.inr ⟨b,hbA,Finset.mem_erase.mpr ⟨hne,(C.Zir G hB hb hxb hne).mp hx⟩⟩
  · rintro (hx|⟨b,hb,hx⟩)
    · obtain ⟨hxB,hc⟩:=Finset.mem_filter.mp hx
      exact (C.ZcK G hB hB2 x hxB).mpr hc
    · obtain ⟨hne,hc⟩:=Finset.mem_erase.mp hx
      exact (C.Zir G hB (C.ZaC G hb) (ZcS G _ hc) hne).mpr hc
set_option maxHeartbeats 2000000 in
theorem Zac.ZhY {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB2 : 2≤ B.card) :
    ZhR G Finset.univ=(B\C.active G) ∪ (C.active G).biUnion (C.ZbE G):=by
  ext x
  simp only [ZhR,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_biUnion]
  constructor
  · intro hx
    by_cases hxB : x∈B
    · refine Or.inl ⟨hxB,?_⟩
      intro ha
      exact hx ((C.ZcK G hB hB2 x hxB).mpr (Finset.mem_filter.mp ha).2)
    · obtain ⟨b,hb,hxb⟩:=C.cover x (Finset.mem_univ _)
      have hne : x≠b:=fun he=>hxB (he.symm ▸ hb)
      have hbA : b∈C.active G:=by
        by_contra hn
        rw [C.ZbJ G hb hn] at hxb
        exact hne (Finset.mem_singleton.mp hxb)
      exact Or.inr ⟨b,hbA,Finset.mem_erase.mpr ⟨hne,Finset.mem_sdiff.mpr ⟨hxb,fun hc=>hx ((C.Zir G hB hb hxb hne).mpr hc)⟩⟩⟩
  · rintro (⟨hxB,hnA⟩|⟨b,hb,hx⟩)
    · exact fun hc=>hnA (Finset.mem_filter.mpr ⟨hxB,(C.ZcK G hB hB2 x hxB).mp hc⟩)
    · obtain ⟨hne,hxs⟩:=Finset.mem_erase.mp hx
      obtain ⟨hxb,hnc⟩:=Finset.mem_sdiff.mp hxs
      exact fun hc=>hnc ((C.Zir G hB (C.ZaC G hb) hxb hne).mp hc)
theorem Zac.ZbD {T B : Finset V} (C : Zac G T B) (b : V) :
    C.ZbB G b⊆C.sets b:=(Finset.erase_subset _ _).trans (ZcS G _)
theorem Zac.ZbG {T B : Finset V} (C : Zac G T B) (b : V) :
    C.ZbE G b⊆C.sets b:=(Finset.erase_subset _ _).trans Finset.sdiff_subset
theorem Zac.ZbC {T B : Finset V} (C : Zac G T B) {b x : V} (hb : b∈B) (hx : x∈C.ZbB G b) : x∉B :=
  C.Zis G hb (C.ZbD G b hx) (Finset.mem_erase.mp hx).1
theorem Zac.ZbF {T B : Finset V} (C : Zac G T B) {b x : V} (hb : b∈B) (hx : x∈C.ZbE G b) : x∉B :=
  C.Zis G hb (C.ZbG G b hx) (Finset.mem_erase.mp hx).1
theorem Zac.ZmT {T B : Finset V} (C : Zac G T B) (D : Finset V) (hD : D⊆B) :
    (D.biUnion (C.ZbB G)).card=∑ b∈D,(C.ZbB G b).card:=by
  apply Finset.card_biUnion
  intro b hb c hc hbc
  exact (C.disj b (hD hb) c (hD hc) hbc).mono (C.ZbD G b) (C.ZbD G c)
theorem Zac.ZmU {T B : Finset V} (C : Zac G T B) (D : Finset V) (hD : D⊆B) :
    (D.biUnion (C.ZbE G)).card=∑ b∈D,(C.ZbE G b).card:=by
  apply Finset.card_biUnion
  intro b hb c hc hbc
  exact (C.disj b (hD hb) c (hD hc) hbc).mono (C.ZbG G b) (C.ZbG G c)
set_option maxHeartbeats 2000000 in
theorem Zac.Znj {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB2 : 2≤ B.card) :
    (ZcR G Finset.univ).card = ∑ b∈C.active G, ((C.ZbB G b).card+1):=by
  have hd : Disjoint (C.active G) ((C.active G).biUnion (C.ZbB G)):=by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,hxb⟩:=Finset.mem_biUnion.mp hy
    exact C.ZbC G (C.ZaC G hb) hxb (C.ZaC G hx)
  rw [C.Zda G hB hB2,Finset.card_union_of_disjoint hd,C.ZmT G _ (C.ZaC G),Finset.sum_add_distrib]
  simp [Nat.add_comm]
set_option maxHeartbeats 2000000 in
theorem Zac.Znk {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB2 : 2≤ B.card) :
    (ZhR G Finset.univ).card = (B\C.active G).card + ∑ b∈C.active G, (C.ZbE G b).card:=by
  have hd : Disjoint (B\C.active G) ((C.active G).biUnion (C.ZbE G)):=by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,hxb⟩:=Finset.mem_biUnion.mp hy
    exact C.ZbF G (C.ZaC G hb) hxb (Finset.mem_sdiff.mp hx).1
  rw [C.ZhY G hB hB2,Finset.card_union_of_disjoint hd,C.ZmU G _ (C.ZaC G)]
set_option maxHeartbeats 2000000 in
theorem Zac.ZhZ {T B : Finset V} (C : Zac G T B) {b : V} (hb : b∈C.active G) :
    1≤(C.ZbE G b).card:=by
  obtain ⟨hbB,hbcard⟩:=Finset.mem_filter.mp hb
  let A:=C.sets b
  let r : ↥(A:Set V):=⟨b,C.root_mem b hbB⟩
  have hcard : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  have h:=ZhQ (G.induce (A:Set V)) (C.connected b hbB) (by rwa [hcard]) r
  rw [ZfF G A r] at h
  exact h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zac.Zci {T B : Finset V} (C : Zac G T B) (b : V) : Finset (Finset V) :=
  (Zlx G (C.sets b) b).erase {b}
set_option maxHeartbeats 2000000 in
theorem Zac.Zce {T B : Finset V} (C : Zac G T B) {b : V} (hb : b∈B) :
    (C.Zci G b).card=(Zlx G (C.sets b) b).card-1:=by
  unfold Zac.Zci
  rw [Finset.card_erase_of_mem]
  apply (Zhx G).mpr
  refine ⟨⟨Finset.singleton_subset_iff.mpr (C.root_mem b hb),Finset.singleton_nonempty _,?_⟩,by simp⟩
  rw [Finset.coe_singleton]
  exact Zmf G b
def ZiA (J : Finset V) (p : ∀ b∈J, Finset V) (b : V) : Finset V :=
  if h : b∈J then p b h else ∅
theorem ZiB {J : Finset V} {p : ∀ b∈J, Finset V} {b : V} (hb : b∈J) :
    ZiA J p b=p b hb:=by simp [ZiA,hb]
def ZaN (J S : Finset V) (p : ∀ b∈J, Finset V) : Finset V :=
  S∪J.biUnion (ZiA J p)
set_option maxHeartbeats 2000000 in
theorem Zhm {J S : Finset V} {p : ∀ b∈J, Finset V} {x : V} :
    x∈ZaN J S p ↔ x∈S ∨ ∃ b, ∃ hb : b∈J, x∈p b hb:=by
  rw [ZaN,Finset.mem_union,Finset.mem_biUnion]
  constructor
  · rintro (h|⟨b,hb,hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,hb,by rwa [←ZiB (p:=p) hb]⟩
  · rintro (h|⟨b,hb,hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,hb,by rwa [ZiB hb]⟩
theorem Zac.Zch {T B J : Finset V} (C : Zac G T B)
    {p : ∀ b∈J, Finset V} (hp : p∈J.pi (C.Zci G)) (b : V) (hb : b∈J) :
    p b hb≠{b} ∧ p b hb⊆C.sets b ∧ (G.induce (p b hb:Set V)).Connected ∧ b∈p b hb:=by
  obtain ⟨hn,hm⟩:=Finset.mem_erase.mp (Finset.mem_pi.mp hp b hb)
  have h:=(Zhx G).mp hm
  exact ⟨hn,h.1.1,h.1.2.2,h.2⟩
set_option maxHeartbeats 2000000 in
theorem Zac.ZaQ {T B J S : Finset V} (C : Zac G T B) {r : V}
    {p : ∀ b∈J, Finset V} (hJ : J⊆B.erase r)
    (hS : S∈Zcx G B (insert r J)) (hp : p∈J.pi (C.Zci G)) :
    ZaN J S p∈Zlx G (C.rest G r) r:=by
  obtain ⟨hSc',hRS⟩:=(Zho G).mp hS
  obtain ⟨hSB,hSn,hSc⟩:=(Zhn G).mp hSc'
  have hrS : r∈S:=hRS (Finset.mem_insert_self _ _)
  have hJS : J⊆S:=fun b hb=>hRS (Finset.mem_insert_of_mem hb)
  have hcon : (G.induce (ZaN J S p:Set V)).Connected:=by
    unfold ZaN
    apply Zcw G S (ZiA J p) J hSc hJS
    intro b hb
    rw [ZiB hb]
    exact ⟨(C.Zch G hp b hb).2.2.2,(C.Zch G hp b hb).2.2.1⟩
  have hsub : ZaN J S p⊆C.rest G r:=by
    intro x hx
    rcases Zhm.mp hx with hxS|⟨b,hb,hxP⟩
    · exact (C.Zkx G).mpr (Or.inl (hSB hxS))
    · obtain ⟨hbr,hbB⟩:=Finset.mem_erase.mp (hJ hb)
      exact (C.Zkx G).mpr (Or.inr ⟨b,hbB,hbr,(C.Zch G hp b hb).2.1 hxP⟩)
  have hrA:=Zhm.mpr (Or.inl hrS : r∈S ∨ ∃ b, ∃ hb : b∈J, r∈p b hb)
  exact (Zhx G).mpr ⟨⟨hsub,⟨r,hrA⟩,hcon⟩,hrA⟩
set_option maxHeartbeats 2000000 in
theorem Zac.ZaP {T B J S : Finset V} (C : Zac G T B)
    {p : ∀ b∈J, Finset V} (hSB : S⊆B) (hJS : J⊆S) (hp : p∈J.pi (C.Zci G)) :
    ZaN J S p∩B=S:=by
  ext x
  rw [Finset.mem_inter,Zhm]
  constructor
  · rintro ⟨hx|⟨b,hb,hx⟩,hxB⟩
    · exact hx
    · have he:=Finset.mem_inter.mpr ⟨(C.Zch G hp b hb).2.1 hx,hxB⟩
      rw [C.inter b (hSB (hJS hb))] at he
      exact (Finset.mem_singleton.mp he).symm ▸ hJS hb
  · intro hx
    exact ⟨Or.inl hx,hSB hx⟩
set_option maxHeartbeats 2000000 in
theorem Zac.ZaO {T B J S : Finset V} (C : Zac G T B)
    {p : ∀ b∈J, Finset V} (hSB : S⊆B) (hJS : J⊆S) (hp : p∈J.pi (C.Zci G))
    {b : V} (hb : b∈J) :
    ZaN J S p∩C.sets b=p b hb:=by
  ext x
  rw [Finset.mem_inter,Zhm]
  constructor
  · rintro ⟨hx|⟨c,hc,hx⟩,hxB⟩
    · have he:=Finset.mem_inter.mpr ⟨hxB,hSB hx⟩
      rw [C.inter b (hSB (hJS hb))] at he
      exact (Finset.mem_singleton.mp he).symm ▸ (C.Zch G hp b hb).2.2.2
    · have hcb:=C.ZlU G (hSB (hJS hc)) (hSB (hJS hb)) ((C.Zch G hp c hc).2.1 hx) hxB
      subst c
      exact hx
  · intro hx
    exact ⟨Or.inr ⟨b,hb,hx⟩,(C.Zch G hp b hb).2.1 hx⟩
set_option maxHeartbeats 2000000 in
theorem Zac.ZaR {T B J S : Finset V} (C : Zac G T B)
    {p : ∀ b∈J, Finset V} (hSB : S⊆B) (hJS : J⊆S) (hp : p∈J.pi (C.Zci G))
    {b : V} (hb : b∈B) :
    b∈J ↔ ∃ x∈ZaN J S p, x∈C.sets b ∧ x≠b:=by
  constructor
  · intro hbJ
    have h:=C.Zch G hp b hbJ
    have hn : ¬ p b hbJ⊆{b}:=by
      intro hh
      exact h.1 (Finset.Subset.antisymm hh (Finset.singleton_subset_iff.mpr h.2.2.2))
    obtain ⟨x,hx,hxn⟩:=Finset.not_subset.mp hn
    exact ⟨x,Zhm.mpr (Or.inr ⟨b,hbJ,hx⟩),h.2.1 hx,fun he=>hxn (Finset.mem_singleton.mpr he)⟩
  · rintro ⟨x,hx,hxc,hne⟩
    rcases Zhm.mp hx with hxS|⟨c,hc,hxp⟩
    · exact (C.Zis G hb hxc hne (hSB hxS)).elim
    · have hcb:=C.ZlU G (hSB (hJS hc)) hb ((C.Zch G hp c hc).2.1 hxp) hxc
      rwa [←hcb]
abbrev Zaa (V : Type*) [DecidableEq V]:=Σ J : Finset V, Finset V × (∀ b∈J, Finset V)
def ZaT (d : Zaa V) : Finset V :=
  ZaN d.1 d.2.1 d.2.2
def Zac.ZaS {T B : Finset V} (C : Zac G T B) (r : V) (D : Finset V) :
    Finset (Zaa V) :=
  D.powerset.sigma fun J=>(Zcx G B (insert r J)) ×ˢ (J.pi (C.Zci G))
set_option maxHeartbeats 2000000 in
theorem Zac.ZaU {T B : Finset V} (C : Zac G T B) (r : V) (D : Finset V) :
    Set.InjOn ZaT (C.ZaS G r D:Set (Zaa V)):=by
  rintro ⟨J,S,p⟩ h₁ ⟨K,Q,q⟩ h₂ he
  change ZaN J S p=ZaN K Q q at he
  change (⟨J,(S,p)⟩:Zaa V)∈C.ZaS G r D at h₁
  change (⟨K,(Q,q)⟩:Zaa V)∈C.ZaS G r D at h₂
  rw [Zac.ZaS,Finset.mem_sigma,Finset.mem_product] at h₁ h₂
  obtain ⟨_,hS,hp⟩:=h₁
  obtain ⟨_,hQ,hq⟩:=h₂
  change S∈Zcx G B (insert r J) at hS
  change Q∈Zcx G B (insert r K) at hQ
  change p∈J.pi (C.Zci G) at hp
  change q∈K.pi (C.Zci G) at hq
  obtain ⟨hS'',hRS⟩:=(Zho G).mp hS
  obtain ⟨hQ'',hRQ⟩:=(Zho G).mp hQ
  have hS':=(Zhn G).mp hS''
  have hQ':=(Zhn G).mp hQ''
  have hJS : J⊆S:=fun b hb=>hRS (Finset.mem_insert_of_mem hb)
  have hKQ : K⊆Q:=fun b hb=>hRQ (Finset.mem_insert_of_mem hb)
  have hJ : J=K:=by
    ext b
    constructor
    · intro hb
      have hbB:=hS'.1 (hJS hb)
      rw [C.ZaR G hS'.1 hJS hp hbB] at hb
      rwa [he,←C.ZaR G hQ'.1 hKQ hq hbB] at hb
    · intro hb
      have hbB:=hQ'.1 (hKQ hb)
      rw [C.ZaR G hQ'.1 hKQ hq hbB] at hb
      rwa [←he,←C.ZaR G hS'.1 hJS hp hbB] at hb
  subst K
  have hSQ : S=Q:=by
    rw [←C.ZaP G hS'.1 hJS hp,he,C.ZaP G hQ'.1 hKQ hq]
  subst Q
  have hpq : p=q:=by
    funext b hb
    rw [←C.ZaO G hS'.1 hJS hp hb,he,C.ZaO G hQ'.1 hKQ hq hb]
  subst q
  rfl
theorem Zac.ZaV {T B : Finset V} (C : Zac G T B) (r : V) (D : Finset V) (hD : D⊆B.erase r) :
    (C.ZaS G r D).image ZaT⊆Zlx G (C.rest G r) r:=by
  intro U hU
  obtain ⟨⟨J,S,p⟩,hd,rfl⟩:=Finset.mem_image.mp hU
  rw [Zac.ZaS,Finset.mem_sigma,Finset.mem_powerset,Finset.mem_product] at hd
  exact C.ZaQ G (hd.1.trans hD) hd.2.1 hd.2.2
theorem Zac.ZnP {T B : Finset V} (C : Zac G T B) (r : V) (D : Finset V) (hD : D⊆B.erase r) :
    ∑ J∈D.powerset, (Zcx G B (insert r J)).card * ∏ b∈J,(C.Zci G b).card ≤
      (Zlx G (C.rest G r) r).card:=by
  have h:=Finset.card_le_card (C.ZaV G r D hD)
  rw [Finset.card_image_of_injOn (C.ZaU G r D),Zac.ZaS,Finset.card_sigma] at h
  simpa only [Finset.card_product,Finset.card_pi] using h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zac.ZlP {B S : Finset V} (C : Zac G Finset.univ B)
    {b x r : V} (hb : b∈B) (hx : x∈C.sets b) (hxS : x∈S)
    (hrB : r∈B) (hrS : r∈S) (hc : (G.induce (S:Set V)).Connected) : b∈S:=by
  by_contra hn
  let hs:=C.ZaM G hb
  rcases hs.Zbf G hn hc with hA|hR
  · have he:=Finset.mem_inter.mpr ⟨hA hrS,hrB⟩
    rw [C.inter b hb] at he
    exact hn ((Finset.mem_singleton.mp he) ▸ hrS)
  · exact hn ((hs.Zdi G hx (hR hxS)) ▸ hxS)
set_option maxHeartbeats 2000000 in
theorem Zac.ZcM {B S : Finset V} (C : Zac G Finset.univ B)
    {r : V} (hrB : r∈B) (hrS : r∈S) (hc : (G.induce (S:Set V)).Connected) :
    (G.induce ((S∩B:Finset V):Set V)).Connected:=by
  let K:=G.induce ((S∩B:Finset V):Set V)
  have hroot (x : ↥(S:Set V)) : ∃ b∈B, x.val∈C.sets b:=C.cover x.val (Finset.mem_univ _)
  let f : ↥(S:Set V) → ↥((S∩B:Finset V):Set V):=fun x =>
    ⟨Classical.choose (hroot x),Finset.mem_inter.mpr
      ⟨C.ZlP G (Classical.choose_spec (hroot x)).1 (Classical.choose_spec (hroot x)).2 x.property hrB hrS hc,
      (Classical.choose_spec (hroot x)).1⟩⟩
  have hfx (x : ↥(S:Set V)) : x.val∈C.sets (f x).val:=(Classical.choose_spec (hroot x)).2
  have hfix (x : ↥((S∩B:Finset V):Set V)) : f ⟨x.val,(Finset.mem_inter.mp x.property).1⟩=x:=by
    apply Subtype.ext
    exact C.ZlU G (Finset.mem_inter.mp (f ⟨x.val,(Finset.mem_inter.mp x.property).1⟩).property).2
      (Finset.mem_inter.mp x.property).2 (hfx _) (C.root_mem x.val (Finset.mem_inter.mp x.property).2)
  have hf (x y : ↥(S:Set V)) (ha : (G.induce (S:Set V)).Adj x y) : K.Reachable (f x) (f y):=by
    by_cases he : f x=f y
    · rw [he]
    · have hne : (f x).val≠(f y).val:=fun h=>he (Subtype.ext h)
      have hh:=C.cross (f x).val (Finset.mem_inter.mp (f x).property).2 (f y).val (Finset.mem_inter.mp (f y).property).2 hne x.val (hfx x) y.val (hfx y) ha
      change G.Adj x.val y.val at ha
      rw [hh.1,hh.2] at ha
      exact SimpleGraph.Adj.reachable (G:=K) ha
  letI : Nonempty ↥((S∩B:Finset V):Set V):=⟨⟨r,Finset.mem_inter.mpr ⟨hrS,hrB⟩⟩⟩
  constructor
  intro x y
  have hh:=ZjY (G.induce (S:Set V)) K f hf
    (hc.preconnected ⟨x.val,(Finset.mem_inter.mp x.property).1⟩ ⟨y.val,(Finset.mem_inter.mp y.property).1⟩)
  simpa only [hfix] using hh
set_option maxHeartbeats 2000000 in
theorem Zac.ZaW {B : Finset V} (C : Zac G Finset.univ B)
    (r : V) (hr : r∈B) :
    Zlx G (C.rest G r) r⊆(C.ZaS G r ((C.active G).erase r)).image ZaT:=by
  intro S hS
  obtain ⟨⟨hsub,hne,hc⟩,hrS⟩:=(Zhx G).mp hS
  let Q:=S∩B
  let J:=B.filter fun b=>∃ x∈S,x∈C.sets b ∧ x≠b
  have hJ : J⊆(C.active G).erase r:=by
    intro b hb
    obtain ⟨hbB,x,hxS,hxC,hxb⟩:=Finset.mem_filter.mp hb
    have hbr : b≠r:=by
      intro he
      subst b
      exact hxb ((C.ZaM G hr).Zdi G hxC (hsub hxS))
    have hb2 : 2≤(C.sets b).card:=by
      have hh:=Finset.card_le_card (show ({x,b}:Finset V)⊆C.sets b from Finset.insert_subset_iff.mpr ⟨hxC,Finset.singleton_subset_iff.mpr (C.root_mem b hbB)⟩)
      rw [Finset.card_pair hxb] at hh
      exact hh
    exact Finset.mem_erase.mpr ⟨hbr,Finset.mem_filter.mpr ⟨hbB,hb2⟩⟩
  have hJS : J⊆Q:=by
    intro b hb
    obtain ⟨hbB,x,hxS,hxC,hxb⟩:=Finset.mem_filter.mp hb
    exact Finset.mem_inter.mpr ⟨C.ZlP G hbB hxC hxS hr hrS hc,hbB⟩
  let p : ∀ b∈J, Finset V:=fun b _=>S∩C.sets b
  have hp : p∈J.pi (C.Zci G):=by
    rw [Finset.mem_pi]
    intro b hb
    obtain ⟨hbB,x,hxS,hxC,hxb⟩:=Finset.mem_filter.mp hb
    have hbS:=(Finset.mem_inter.mp (hJS hb)).1
    have hbP : b∈p b hb:=Finset.mem_inter.mpr ⟨hbS,C.root_mem b hbB⟩
    have hxP : x∈p b hb:=Finset.mem_inter.mpr ⟨hxS,hxC⟩
    have hpN : p b hb≠{b}:=by intro he; rw [he] at hxP; exact hxb (Finset.mem_singleton.mp hxP)
    refine Finset.mem_erase.mpr ⟨hpN,(Zhx G).mpr ⟨⟨Finset.inter_subset_right,⟨b,hbP⟩,?_⟩,hbP⟩⟩
    exact (C.ZaM G hbB).Zcs G hbS hc
  have hQ : Q∈Zcx G B (insert r J) :=
    (Zho G).mpr ⟨(Zhn G).mpr
      ⟨Finset.inter_subset_right,⟨r,Finset.mem_inter.mpr ⟨hrS,hr⟩⟩,C.ZcM G hr hrS hc⟩,
      Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hrS,hr⟩,hJS⟩⟩
  have he : ZaN J Q p=S:=by
    ext x
    rw [Zhm]
    constructor
    · rintro (hx|⟨b,hb,hx⟩)
      · exact (Finset.mem_inter.mp hx).1
      · exact (Finset.mem_inter.mp hx).1
    · intro hx
      by_cases hxB : x∈B
      · exact Or.inl (Finset.mem_inter.mpr ⟨hx,hxB⟩)
      · obtain ⟨b,hbB,hxb⟩:=C.cover x (Finset.mem_univ _)
        have hne : x≠b:=fun he=>hxB (he.symm ▸ hbB)
        have hbJ : b∈J:=Finset.mem_filter.mpr ⟨hbB,x,hx,hxb,hne⟩
        exact Or.inr ⟨b,hbJ,Finset.mem_inter.mpr ⟨hx,hxb⟩⟩
  refine Finset.mem_image.mpr ⟨⟨J,(Q,p)⟩,?_,he⟩
  rw [Zac.ZaS,Finset.mem_sigma,Finset.mem_powerset,Finset.mem_product]
  exact ⟨hJ,hQ,hp⟩
set_option maxHeartbeats 2000000 in
theorem Zac.ZnN {B : Finset V} (C : Zac G Finset.univ B) (r : V) (hr : r∈B) :
    ∑ J∈((C.active G).erase r).powerset, (Zcx G B (insert r J)).card * ∏ b∈J,(C.Zci G b).card =
      (Zlx G (C.rest G r) r).card:=by
  have hsub : (C.active G).erase r⊆B.erase r:=by intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,C.ZaC G (Finset.mem_erase.mp hx).2⟩
  have he:=Finset.Subset.antisymm (C.ZaV G r _ hsub) (C.ZaW G r hr)
  have h:=congrArg Finset.card he
  rw [Finset.card_image_of_injOn (C.ZaU G r _),Zac.ZaS,Finset.card_sigma] at h
  simpa only [Finset.card_product,Finset.card_pi] using h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
theorem ZiW {n : ℕ} {S : Finset (Fin n)}
    (hc : ((pathGraph n).induce (S:Set (Fin n))).Connected)
    {a b x : Fin n} (ha : a∈S) (hb : b∈S) (hax : a≤ x) (hxb : x≤ b) : x∈S:=by
  by_contra hn
  have hax' : a.val< x.val:=by
    have hn' : a.val≠x.val:=fun h=>hn (Fin.ext h ▸ ha)
    have hle : a.val≤ x.val:=hax
    omega
  have hxb' : x.val< b.val:=by
    have hn' : x.val≠b.val:=fun h=>hn ((Fin.ext h).symm ▸ hb)
    have hle : x.val≤ b.val:=hxb
    omega
  let P : Set (S:Set (Fin n)):={y|y.val.val< x.val}
  have hP : P.Nonempty:=⟨⟨a,ha⟩,hax'⟩
  have hPc : Pᶜ.Nonempty:=⟨⟨b,hb⟩,by change ¬b.val< x.val; omega⟩
  obtain ⟨u,hu,v,hv,hadj⟩:=Zcq (pathGraph n |>.induce (S:Set (Fin n))) hc P hP hPc
  change u.val.val< x.val at hu
  change ¬v.val.val< x.val at hv
  change (pathGraph n).Adj u.val v.val at hadj
  rw [pathGraph_adj] at hadj
  have he : v.val.val=x.val:=by omega
  exact hn ((Fin.ext he) ▸ v.property)
def ZiI {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => a.val≤ x.val ∧ x.val≤ b.val)
theorem Zhv {n : ℕ} {a b x : Fin n} :
    x∈ZiI a b ↔ a.val≤ x.val ∧ x.val≤ b.val:=by simp [ZiI]
set_option maxHeartbeats 2000000 in
theorem ZiR {n : ℕ} {a b : Fin n} (hab : a.val≤ b.val) :
    ((pathGraph n).induce (ZiI a b:Set (Fin n))).Connected:=by
  let m:=b.val-a.val+1
  have hm : 0< m:=by omega
  let e : Fin m ≃ ↥(ZiI a b:Set (Fin n)) :=
    { toFun:=fun i => ⟨⟨a.val+i.val,by have hi:=i.isLt; dsimp [m] at hi; omega⟩,
        (Zhv).mpr ⟨by simp only [Fin.val_mk]; omega,by simp only [Fin.val_mk]; have hi:=i.isLt; dsimp [m] at hi; omega⟩⟩
      invFun:=fun x => ⟨x.val.val-a.val,by
        have hx:=Zhv.mp x.property
        dsimp [m]; omega⟩
      left_inv:=by intro i; apply Fin.ext; simp
      right_inv:=by
        intro x; apply Subtype.ext; apply Fin.ext
        have hx:=Zhv.mp x.property
        change a.val+(x.val.val-a.val)=x.val.val
        omega }
  let iso : pathGraph m ≃g (pathGraph n).induce (ZiI a b:Set (Fin n)) :=
    { toEquiv:=e
      map_rel_iff':=by
        intro i j
        change (pathGraph n).Adj (⟨a.val+i.val,_⟩:Fin n) ⟨a.val+j.val,_⟩ ↔ (pathGraph m).Adj i j
        simp only [pathGraph_adj]
        omega }
  have hc : (pathGraph m).Connected:=by
    have he : m=m-1+1:=by omega
    rw [he]
    exact pathGraph_connected _
  exact iso.connected_iff.mp hc
set_option maxHeartbeats 2000000 in
theorem ZiM {n : ℕ} {S : Finset (Fin n)}
    (h : S∈Zcj (pathGraph n) Finset.univ) :
    ∃ a b : Fin n, a.val≤ b.val ∧ S=ZiI a b:=by
  obtain ⟨_,hne,hc⟩:=(Zhn _).mp h
  let a:=S.min' hne
  let b:=S.max' hne
  have ha : a∈S:=Finset.min'_mem _ _
  have hb : b∈S:=Finset.max'_mem _ _
  have hab : a≤ b:=Finset.min'_le _ _ hb
  refine ⟨a,b,hab,?_⟩
  ext x
  rw [Zhv]
  constructor
  · intro hx
    exact ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
  · rintro ⟨hax,hxb⟩
    exact ZiW hc ha hb hax hxb
def pathIJ (n : ℕ) (p : Σ _ : ℕ, ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x=>p.1≤ x.val ∧ x.val+p.2< n
theorem Zhu {n : ℕ} {p : Σ _ : ℕ, ℕ} {x : Fin n} :
    x∈pathIJ n p ↔ p.1≤ x.val ∧ x.val+p.2< n:=by simp [pathIJ]
set_option maxHeartbeats 2000000 in
theorem ZiH {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p∈tri n) :
    pathIJ n p=ZiI ⟨p.1,by have h:=Zhy.mp hp; omega⟩
      ⟨n-1-p.2,by have h:=Zhy.mp hp; omega⟩:=by
  ext x
  rw [Zhu,Zhv]
  have h:=Zhy.mp hp
  simp only [Fin.val_mk]
  omega
set_option maxHeartbeats 2000000 in
theorem ZiG (n : ℕ) : Set.InjOn (pathIJ n) (tri n:Set (Σ _ : ℕ, ℕ)):=by
  intro p hp q hq he
  have hp':=Zhy.mp hp
  have hq':=Zhy.mp hq
  have h₁ : (⟨p.1,by omega⟩:Fin n)∈pathIJ n p:=Zhu.mpr ⟨le_rfl,hp'⟩
  have h₂ : (⟨q.1,by omega⟩:Fin n)∈pathIJ n q:=Zhu.mpr ⟨le_rfl,hq'⟩
  have h₃ : (⟨n-1-p.2,by omega⟩:Fin n)∈pathIJ n p:=Zhu.mpr ⟨by simp only [Fin.val_mk]; omega,by simp only [Fin.val_mk]; omega⟩
  have h₄ : (⟨n-1-q.2,by omega⟩:Fin n)∈pathIJ n q:=Zhu.mpr ⟨by simp only [Fin.val_mk]; omega,by simp only [Fin.val_mk]; omega⟩
  rw [he] at h₁ h₃
  rw [←he] at h₂ h₄
  rw [Zhu] at h₁ h₂ h₃ h₄
  simp only [Fin.val_mk] at h₁ h₂ h₃ h₄
  have e₁ : p.1=q.1:=by omega
  have e₂ : p.2=q.2:=by omega
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  simp_all
set_option maxHeartbeats 2000000 in
theorem ZiL (n : ℕ) :
    Zcj (pathGraph n) Finset.univ=(tri n).image (pathIJ n):=by
  ext S
  constructor
  · intro hS
    obtain ⟨a,b,hab,rfl⟩:=ZiM hS
    let p : Σ _ : ℕ, ℕ:=⟨a.val,n-1-b.val⟩
    have hp : p∈tri n:=Zhy.mpr (by dsimp [p]; have hb:=b.isLt; omega)
    refine Finset.mem_image.mpr ⟨p,hp,?_⟩
    ext x
    rw [Zhu,Zhv]
    have hb:=b.isLt
    dsimp [p]
    omega
  · rintro hS
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hS
    have h:=Zhy.mp hp
    rw [ZiH hp]
    apply (Zhn _).mpr
    refine ⟨Finset.subset_univ _,⟨⟨p.1,by omega⟩,Zhv.mpr ⟨by simp only [Fin.val_mk]; omega,by simp only [Fin.val_mk]; omega⟩⟩,ZiR (by simp only [Fin.val_mk]; omega)⟩
theorem ZiK (n : ℕ) :
    2*(Zcj (pathGraph n) Finset.univ).card=n*(n+1):=by
  rw [ZiL,Finset.card_image_of_injOn (ZiG n),Znn]
set_option maxHeartbeats 2000000 in
theorem ZlR (n : ℕ) (hn : 0< n) :
    Zlx (pathGraph n) Finset.univ (⟨0,hn⟩:Fin n) =
      (Finset.range n).image (fun j=>pathIJ n ⟨0,j⟩):=by
  ext S
  rw [Zhx]
  rw [←Zhn (pathGraph n)]
  rw [ZiL]
  constructor
  · rintro ⟨hS,hr⟩
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hS
    have hp':=Zhy.mp hp
    have h0 : p.1=0:=by rw [Zhu] at hr; simp only [Fin.val_mk] at hr; omega
    exact Finset.mem_image.mpr ⟨p.2,Finset.mem_range.mpr (by omega),by rcases p with ⟨a,b⟩; simp_all⟩
  · intro hS
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hS
    have hj':=Finset.mem_range.mp hj
    exact ⟨Finset.mem_image.mpr ⟨⟨0,j⟩,Zhy.mpr (by simpa using hj'),rfl⟩,Zhu.mpr ⟨by simp,by simpa using hj'⟩⟩
theorem ZlQ (n : ℕ) (hn : 0< n) :
    (Zlx (pathGraph n) Finset.univ (⟨0,hn⟩:Fin n)).card=n:=by
  rw [ZlR,Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb he
  have h₁ : (⟨0,a⟩:Σ _ : ℕ, ℕ)∈tri n:=Zhy.mpr (by simpa using Finset.mem_range.mp ha)
  have h₂ : (⟨0,b⟩:Σ _ : ℕ, ℕ)∈tri n:=Zhy.mpr (by simpa using Finset.mem_range.mp hb)
  exact congrArg Sigma.snd (ZiG n h₁ h₂ he)
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1000000 in
theorem ZlF {T P Q : Finset V} {r : V}
    (hT : (G.induce (T:Set V)).Connected) (hr : r∈T)
    (hP : P∈Zlx G T r) (hQ : Q∈Zlx G T r)
    (hpq : P≠Q) (hs : P.card=Q.card) :
    T.card < (Zlx G T r).card:=by
  let F:=Zlx G T r
  let F':=F.erase P
  have hsub : Finset.Icc 1 T.card ⊆ F'.image Finset.card:=by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases he : k=P.card
    · exact Finset.mem_image.mpr ⟨Q,Finset.mem_erase.mpr ⟨Ne.symm hpq,hQ⟩,hs.symm.trans he.symm⟩
    · obtain ⟨S,hST,hrS,hSk,hS⟩:=Zdk G hT hr k hk.1 hk.2
      have hm:=(Zhx G).mpr ⟨⟨hST,⟨r,hrS⟩,hS⟩,hrS⟩
      exact Finset.mem_image.mpr ⟨S,Finset.mem_erase.mpr ⟨fun h => he (hSk.symm.trans (congrArg Finset.card h)),hm⟩,hSk⟩
  have hh:=(Finset.card_le_card hsub).trans Finset.card_image_le
  have hI : (Finset.Icc 1 T.card).card=T.card:=by simp
  rw [hI] at hh
  change T.card≤ F'.card at hh
  have hcard : F'.card=F.card-1:=Finset.card_erase_of_mem hP
  have hpos:=Finset.card_pos.mpr ⟨P,hP⟩
  change 0< F.card at hpos
  change T.card< F.card
  omega
set_option maxHeartbeats 1000000 in
theorem ZlG {T : Finset V} {r x y : V}
    (hT : (G.induce (T:Set V)).Connected) (hr : r∈T)
    (hx : x∈T) (hy : y∈T) (hxy : x≠y)
    (hrx : G.Adj r x) (hry : G.Adj r y) :
    T.card < (Zlx G T r).card:=by
  have hxr : x≠r:=hrx.ne.symm
  have hyr : y≠r:=hry.ne.symm
  let P : Finset V:={x,r}
  let Q : Finset V:={y,r}
  have hPconn : (G.induce (P:Set V)).Connected:=by
    have h:=Zcr G (S:={r}) (v:=x) (w:=r)
    exact h (by rw [Finset.coe_singleton]; exact Zmf G r) (by simp) hrx
  have hQconn : (G.induce (Q:Set V)).Connected:=by
    have h:=Zcr G (S:={r}) (v:=y) (w:=r)
    exact h (by rw [Finset.coe_singleton]; exact Zmf G r) (by simp) hry
  have hP : P∈Zlx G T r:=(Zhx G).mpr ⟨⟨by intro z hz; simp [P] at hz; rcases hz with rfl|rfl <;> assumption,⟨r,by simp [P]⟩,hPconn⟩,by simp [P]⟩
  have hQ : Q∈Zlx G T r:=(Zhx G).mpr ⟨⟨by intro z hz; simp [Q] at hz; rcases hz with rfl|rfl <;> assumption,⟨r,by simp [Q]⟩,hQconn⟩,by simp [Q]⟩
  have hpq : P≠Q:=by
    intro he
    have hmem : x∈P:=by simp [P]
    rw [he] at hmem
    simp [Q,hxy,hxr] at hmem
  have hs : P.card=Q.card:=by simp [P,Q,hxr,hyr]
  exact ZlF G hT hr hP hQ hpq hs
set_option maxHeartbeats 1000000 in
theorem ZiU {T : Finset V} {r : V}
    (hT : (G.induce (T:Set V)).Connected) (hr : r∈T)
    (hdel : (G.induce ((T.erase r:Finset V):Set V)).Connected)
    (heq : T.card*(T.card+1)=2*(Zcj G T).card) :
    (Zlx G T r).card=T.card ∧
      (T.erase r).card*((T.erase r).card+1)=2*(Zcj G (T.erase r)).card:=by
  have h₁:=ZlE G hT hr
  have h₂:=Zcn G (T.erase r) hdel
  have h₃ : (T.erase r).card+1=T.card:=by rw [Finset.card_erase_of_mem hr]; have hp:=Finset.card_pos.mpr ⟨r,hr⟩; omega
  have h₄ : (Zcj G T).card=(Zcj G (T.erase r)).card+(Zlx G T r).card:=by
    have hcard:=ZbN G T r
    have he : ZaY G T r=Zcj G (T.erase r):=by
      ext S
      simp only [ZaY,Finset.mem_filter,Zhn]
      constructor
      · rintro ⟨⟨hST,hne,hc⟩,hn⟩
        exact ⟨fun x hx=>Finset.mem_erase.mpr ⟨fun h=>hn (h ▸ hx),hST hx⟩,hne,hc⟩
      · rintro ⟨hST,hne,hc⟩
        exact ⟨⟨fun x hx=>(Finset.mem_erase.mp (hST hx)).2,hne,hc⟩,fun hm=>(Finset.mem_erase.mp (hST hm)).1 rfl⟩
    rw [he] at hcard
    omega
  have hmul : T.card*(T.card+1)=(T.erase r).card*((T.erase r).card+1)+2*T.card:=by nlinarith
  omega
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
theorem Zck (h : G≤ H) (A : Finset V) :
    Zcj G A ⊆ Zcj H A:=by
  intro S hs
  obtain ⟨hSA,hne,hcon⟩:=(Zhn G).mp hs
  exact (Zhn H).mpr ⟨hSA,hne,hcon.mono (fun _ _ ha=>h ha)⟩
theorem Zly (h : G≤ H) (A : Finset V) (r : V) :
    Zlx G A r ⊆ Zlx H A r:=by
  intro S hs
  obtain ⟨hconn,hr⟩:=(Zhx G).mp hs
  exact (Zhx H).mpr ⟨(Zhn H).mp (Zck h A ((Zhn G).mpr hconn)),hr⟩
set_option maxHeartbeats 1000000 in
theorem Ziv {x y : V} (hxy : x≠y) :
    (G.induce (({x,y}:Finset V):Set V)).Connected ↔ G.Adj x y:=by
  constructor
  · intro hc
    let S : Finset V:={x,y}
    let T : Set (S:Set V):={z|z.val=x}
    have hT : T.Nonempty:=⟨⟨x,by simp [S]⟩,rfl⟩
    have hTc : Tᶜ.Nonempty:=⟨⟨y,by simp [S]⟩,Ne.symm hxy⟩
    obtain ⟨a,ha,b,hb,hab⟩:=Zcq (G.induce (S:Set V)) hc T hT hTc
    change a.val=x at ha
    change b.val≠x at hb
    have hby : b.val=y:=by
      have hbm:=b.property
      change b.val∈S at hbm
      change b.val∈({x,y}:Finset V) at hbm
      rcases Finset.mem_insert.mp hbm with he|he
      · exact (hb he).elim
      · exact Finset.mem_singleton.mp he
    change G.Adj a.val b.val at hab
    rwa [ha,hby] at hab
  · intro h
    exact Zcr G (S:={y}) (v:=x) (w:=y)
      (by rw [Finset.coe_singleton]; exact Zmf G y) (by simp) h.symm
set_option maxHeartbeats 1000000 in
theorem Zcl (h : G≤ H) {A : Finset V} {x y : V}
    (hx : x∈A) (hy : y∈A) (ha : H.Adj x y) (hn : ¬G.Adj x y) :
    (Zcj G A).card<(Zcj H A).card:=by
  let S : Finset V:={x,y}
  have hm : S∈Zcj H A:=(Zhn H).mpr
    ⟨by intro z hz; simp [S] at hz; rcases hz with rfl|rfl <;> assumption,
      ⟨x,by simp [S]⟩,(Ziv ha.ne).mpr ha⟩
  have hnm : S∉Zcj G A:=fun hh=>hn ((Ziv ha.ne).mp ((Zhn G).mp hh).2.2)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Zck h A,fun he=>hnm (by rw [he]; exact hm)⟩)
set_option maxHeartbeats 1000000 in
theorem Zlz (h : G≤ H) {A : Finset V} {r y : V}
    (hr : r∈A) (hy : y∈A) (ha : H.Adj r y) (hn : ¬G.Adj r y) :
    (Zlx G A r).card<(Zlx H A r).card:=by
  let S : Finset V:={r,y}
  have hm : S∈Zlx H A r:=(Zhx H).mpr ⟨⟨by intro z hz; simp [S] at hz; rcases hz with rfl|rfl <;> assumption,
      ⟨r,by simp [S]⟩,(Ziv ha.ne).mpr ha⟩,by simp [S]⟩
  have hnm : S∉Zlx G A r:=fun hh=>hn ((Ziv ha.ne).mp ((Zhx G).mp hh).1.2.2)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Zly h A r,fun he=>hnm (by rw [he]; exact hm)⟩)
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
def ZkJ (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v:=u.val+1=v.val ∨ v.val+1=u.val ∨
    (u.val=0 ∧ v.val+1=n ∧ u≠v) ∨ (v.val=0 ∧ u.val+1=n ∧ u≠v)
  symm:=⟨by
    intro u v h
    rcases h with h|h|⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨a,b,c.symm⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨a,b,c.symm⟩))⟩
  loopless:=⟨by
    intro u h
    rcases h with h|h|⟨_,_,h⟩|⟨_,_,h⟩ <;> omega⟩
theorem ZkQ {n : ℕ} {u v : Fin n} :
    (ZkJ n).Adj u v ↔ u.val+1=v.val ∨ v.val+1=u.val ∨
    (u.val=0 ∧ v.val+1=n ∧ u≠v) ∨ (v.val=0 ∧ u.val+1=n ∧ u≠v):=Iff.rfl
theorem ZiT (n : ℕ) : pathGraph n≤ ZkJ n:=by
  intro u v h
  rw [pathGraph_adj] at h
  rw [ZkQ]
  tauto
theorem ZkT {n : ℕ} (hn : 0< n) : (ZkJ n).Connected:=by
  have h : n=n-1+1:=by omega
  have hp : (pathGraph n).Connected:=by rw [h]; exact pathGraph_connected _
  exact hp.mono (ZiT n)
theorem ZkU {n : ℕ} {a b : Fin n} (hab : a.val≤ b.val) :
    ((ZkJ n).induce (ZiI a b:Set (Fin n))).Connected :=
  (ZiR hab).mono (fun _ _ h=>ZiT n h)
def ZkE (n : ℕ) (p : Σ _ : ℕ, ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x=>x.val≤ p.1 ∨ n≤ x.val+p.2
theorem Zhw {n : ℕ} {p : Σ _ : ℕ, ℕ} {x : Fin n} :
    x∈ZkE n p ↔ x.val≤ p.1 ∨ n≤ x.val+p.2:=by simp [ZkE]
theorem ZkI {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p∈tri (n-1)) (hn : 0< n) :
    (⟨0,hn⟩:Fin n)∈ZkE n p:=Zhw.mpr (Or.inl (by simp))
set_option maxHeartbeats 2000000 in
theorem ZkF {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p∈tri (n-1)) :
    ((ZkJ n).induce (ZkE n p:Set (Fin n))).Connected:=by
  have h:=Zhy.mp hp
  have hn : 0< n:=by omega
  let a : Fin n:=⟨0,hn⟩
  let b : Fin n:=⟨p.1,by omega⟩
  let P:=ZiI a b
  have hP : ((ZkJ n).induce (P:Set (Fin n))).Connected:=ZkU (by dsimp [a,b]; omega)
  by_cases hq : p.2=0
  · have he : ZkE n p=P:=by
      ext x; rw [Zhw,Zhv]
      have hx:=x.isLt
      dsimp [a,b]; simp [hq,hx.not_ge]
    rwa [he]
  · let c : Fin n:=⟨n-p.2,by omega⟩
    let d : Fin n:=⟨n-1,by omega⟩
    let Q:=ZiI c d
    have hQ : ((ZkJ n).induce (Q:Set (Fin n))).Connected:=ZkU (by dsimp [c,d]; omega)
    have he : ZkE n p=P∪Q:=by
      ext x
      rw [Zhw,Finset.mem_union,Zhv,Zhv]
      dsimp [a,b,c,d]
      have hx:=x.isLt
      omega
    have ha : a∈P:=Zhv.mpr ⟨le_rfl,by dsimp [a,b]; omega⟩
    have hd : d∈Q:=Zhv.mpr ⟨by dsimp [c,d]; omega,le_rfl⟩
    have had : (ZkJ n).Adj a d:=by
      rw [ZkQ]
      right; right; left
      refine ⟨rfl,by dsimp [d]; omega,?_⟩
      intro he
      have hh:=congrArg Fin.val he
      dsimp [a,d] at hh
      omega
    rw [he,Finset.coe_union]
    exact (ZkJ n).connected_induce_union hP.preconnected hQ.preconnected (show a∈(P:Set (Fin n)) from ha) (show d∈(Q:Set (Fin n)) from hd) had
set_option maxHeartbeats 2000000 in
theorem Zlb {n : ℕ} {S : Finset (Fin n)} (hn : 0< n)
    (hs : (⟨0,hn⟩:Fin n)∈S)
    (hc : ((ZkJ n).induce (S:Set (Fin n))).Connected)
    {a b x : Fin n} (ha : a∉S) (hb : b∉S) (hax : a.val≤ x.val) (hxb : x.val≤ b.val) :
    x∉S:=by
  intro hx
  have ha0 : 0< a.val:=by
    by_contra! h
    have he : a=(⟨0,hn⟩:Fin n):=Fin.ext (by simp only [Fin.val_mk]; omega)
    exact ha (he ▸ hs)
  have hax' : a.val< x.val:=by
    by_contra! h
    have he : a=x:=Fin.ext (by omega)
    exact ha (he ▸ hx)
  have hxb' : x.val< b.val:=by
    by_contra! h
    have he : b=x:=Fin.ext (by omega)
    exact hb (he ▸ hx)
  let P : Set (S:Set (Fin n)):={u|a.val< u.val.val ∧ u.val.val< b.val}
  have hP : P.Nonempty:=⟨⟨x,hx⟩,hax',hxb'⟩
  have hPc : Pᶜ.Nonempty:=⟨⟨⟨0,hn⟩,hs⟩,by change ¬(a.val< 0 ∧ 0< b.val); omega⟩
  obtain ⟨u,hu,v,hv,hadj⟩:=Zcq (ZkJ n |>.induce (S:Set (Fin n))) hc P hP hPc
  change a.val< u.val.val ∧ u.val.val< b.val at hu
  change ¬(a.val< v.val.val ∧ v.val.val< b.val) at hv
  change (ZkJ n).Adj u.val v.val at hadj
  have hbN:=b.isLt
  rw [ZkQ] at hadj
  have he : v.val.val=a.val ∨ v.val.val=b.val:=by
    rcases hadj with h|h|⟨h,_,_⟩|⟨_,h,_⟩ <;> omega
  rcases he with he|he
  · exact ha ((Fin.ext he) ▸ v.property)
  · exact hb ((Fin.ext he) ▸ v.property)
set_option maxHeartbeats 2000000 in
theorem Zle {n : ℕ} (hn : 0< n) :
    Zlx (ZkJ n) Finset.univ (⟨0,hn⟩:Fin n) =
      insert Finset.univ ((tri (n-1)).image (ZkE n)):=by
  ext S
  constructor
  · intro hS
    by_cases he : S=Finset.univ
    · simp [he]
    · have hs:=(Zhx _).mp hS
      let C:=(Finset.univ:Finset (Fin n))\S
      have hC : C.Nonempty:=by
        by_contra! hh
        have hC0 : C=∅:=hh
        apply he
        ext x
        constructor
        · intro hx; exact Finset.mem_univ _
        · intro _
          by_contra hn
          have hm : x∈C:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
          rw [hC0] at hm
          exact Finset.notMem_empty _ hm
      let a:=C.min' hC
      let b:=C.max' hC
      have ha : a∈C:=Finset.min'_mem _ _
      have hb : b∈C:=Finset.max'_mem _ _
      have ha' : a∉S:=(Finset.mem_sdiff.mp ha).2
      have hb' : b∉S:=(Finset.mem_sdiff.mp hb).2
      have ha0 : 0< a.val:=by
        by_contra! h
        have he : a=(⟨0,hn⟩:Fin n):=Fin.ext (by simp only [Fin.val_mk]; omega)
        exact ha' (he ▸ hs.2)
      have hab : a.val≤ b.val:=Finset.min'_le _ _ hb
      let p : Σ _ : ℕ, ℕ:=⟨a.val-1,n-1-b.val⟩
      have hp : p∈tri (n-1):=Zhy.mpr (by dsimp [p]; have hbN:=b.isLt; omega)
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨p,hp,?_⟩
      ext x
      rw [Zhw]
      dsimp [p]
      have hbN:=b.isLt
      constructor
      · intro hh
        by_contra hnS
        have hm : x∈C:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnS⟩
        have h₁ : a.val≤ x.val:=Finset.min'_le _ _ hm
        have h₂ : x.val≤ b.val:=Finset.le_max' _ _ hm
        omega
      · intro hx
        by_contra! hh
        exact Zlb hn hs.2 hs.1.2.2 ha' hb' (by omega) (by omega) hx
  · intro hS
    rcases Finset.mem_insert.mp hS with he|hS
    · subst S
      have hc : ((ZkJ n).induce ((Finset.univ:Finset (Fin n)):Set (Fin n))).Connected:=by
        rw [Finset.coe_univ]
        exact (SimpleGraph.induceUnivIso _).connected_iff.mpr (ZkT hn)
      exact (Zhx _).mpr ⟨⟨Finset.subset_univ _,⟨⟨0,hn⟩,Finset.mem_univ _⟩,hc⟩,Finset.mem_univ _⟩
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hS
      exact (Zhx _).mpr ⟨⟨Finset.subset_univ _,⟨⟨0,hn⟩,ZkI hp hn⟩,ZkF hp⟩,ZkI hp hn⟩
set_option maxHeartbeats 2000000 in
theorem ZkG (n : ℕ) : Set.InjOn (ZkE n) (tri (n-1):Set (Σ _ : ℕ, ℕ)):=by
  intro p hp q hq he
  have hp':=Zhy.mp hp
  have hq':=Zhy.mp hq
  have hP₁ : (⟨p.1+1,by omega⟩:Fin n)∉ZkE n p:=by rw [Zhw]; simp only [Fin.val_mk]; omega
  have hQ₁ : (⟨q.1+1,by omega⟩:Fin n)∉ZkE n q:=by rw [Zhw]; simp only [Fin.val_mk]; omega
  have hP₂ : (⟨n-1-p.2,by omega⟩:Fin n)∉ZkE n p:=by rw [Zhw]; simp only [Fin.val_mk]; omega
  have hQ₂ : (⟨n-1-q.2,by omega⟩:Fin n)∉ZkE n q:=by rw [Zhw]; simp only [Fin.val_mk]; omega
  rw [he] at hP₁ hP₂
  rw [←he] at hQ₁ hQ₂
  rw [Zhw] at hP₁ hP₂ hQ₁ hQ₂
  simp only [Fin.val_mk] at hP₁ hP₂ hQ₁ hQ₂
  have e₁ : p.1=q.1:=by omega
  have e₂ : p.2=q.2:=by omega
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  simp_all
theorem ZkH {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p∈tri (n-1)) :
    ZkE n p≠Finset.univ:=by
  have h:=Zhy.mp hp
  have hm : (⟨p.1+1,by omega⟩:Fin n)∉ZkE n p:=by rw [Zhw]; simp only [Fin.val_mk]; omega
  intro he
  exact hm (he.symm ▸ Finset.mem_univ _)
set_option maxHeartbeats 2000000 in
theorem Zlc {n : ℕ} (hn : 0< n) :
    2*(Zlx (ZkJ n) Finset.univ (⟨0,hn⟩:Fin n)).card=n*(n-1)+2:=by
  rw [Zle hn,Finset.card_insert_of_notMem,Finset.card_image_of_injOn (ZkG n)]
  · have hh:=Znn (n-1)
    have hh' : n-1+1=n:=by omega
    rw [hh'] at hh
    nlinarith
  · intro h
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
    exact ZkH hp he
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
def mapSet (S : Finset V) : Finset W:=S.map e.toEquiv.toEmbedding
set_option maxHeartbeats 1000000 in
theorem ZgY {x : V} {S : Finset V} : e x∈mapSet e S ↔ x∈S:=by
  unfold mapSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y,hy,hey⟩
    have h : y=x:=e.toEquiv.injective hey
    simpa [h] using hy
  · intro hx
    exact ⟨x,hx,rfl⟩
theorem ZgX (S : Finset V) : mapSet e.symm (mapSet e S)=S:=by
  ext x
  have hh:=ZgY e.symm (x:=e x) (S:=mapSet e S)
  rw [show e.symm (e x)=x from e.toEquiv.symm_apply_apply x] at hh
  exact hh.trans (ZgY e)
theorem ZgW : Function.Injective (mapSet e):=by
  intro A B h
  have h':=congrArg (mapSet e.symm) h
  simpa [ZgX] using h'
theorem Zhc : mapSet e (Finset.univ:Finset V)=Finset.univ:=by
  ext w
  obtain ⟨x,rfl⟩:=e.toEquiv.surjective w
  simp [ZgY]
set_option maxHeartbeats 1000000 in
theorem Zhb {A B : Finset V} :
    mapSet e A⊆mapSet e B ↔ A⊆B:=by
  constructor
  · intro h x hx
    exact (ZgY e).mp (h ((ZgY e).mpr hx))
  · intro h y hy
    obtain ⟨x,rfl⟩:=e.toEquiv.surjective y
    exact (ZgY e).mpr (h ((ZgY e).mp hy))
set_option maxHeartbeats 1000000 in
def ZgQ (S : Finset V) : G.induce (S:Set V) ≃g H.induce (mapSet e S:Set W) where
  toEquiv:={
    toFun:=fun x=>⟨e x.val,(ZgY e).mpr x.property⟩
    invFun:=fun y=>⟨e.symm y.val,by
      apply (ZgY e).mp
      have he : e (e.symm y.val)=y.val:=e.toEquiv.apply_symm_apply y.val
      rw [he]
      exact y.property⟩
    left_inv:=fun x=>Subtype.ext (e.toEquiv.symm_apply_apply x.val)
    right_inv:=fun y=>Subtype.ext (e.toEquiv.apply_symm_apply y.val)
  }
  map_rel_iff':=e.map_rel_iff
theorem ZgS (S : Finset V) :
    (G.induce (S:Set V)).Connected ↔ (H.induce (mapSet e S:Set W)).Connected :=
  (ZgQ e S).connected_iff
theorem ZgZ (S : Finset V) : (mapSet e S).Nonempty↔S.Nonempty:=by
  simp [mapSet]
theorem ZgR {A S : Finset V} :
    mapSet e S∈Zcj H (mapSet e A) ↔ S∈Zcj G A:=by
  simp only [Zhn,Zhb,ZgZ,←ZgS]
theorem Zha {A S : Finset V} {r : V} :
    mapSet e S∈Zlx H (mapSet e A) (e r) ↔ S∈Zlx G A r:=by
  rw [Zhx,Zhx,Zhb,ZgZ,←ZgS,ZgY]
set_option maxHeartbeats 1000000 in
theorem ZfV (A : Finset V) :
    Zcj H (mapSet e A)=(Zcj G A).image (mapSet e):=by
  ext S
  constructor
  · intro hS
    let P:=mapSet e.symm S
    have hP : mapSet e P=S:=ZgX e.symm S
    exact Finset.mem_image.mpr ⟨P,(ZgR e).mp (by rwa [hP]),hP⟩
  · intro hS
    obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hS
    exact (ZgR e).mpr hP
set_option maxHeartbeats 1000000 in
theorem Zga (A : Finset V) (r : V) :
    Zlx H (mapSet e A) (e r)=(Zlx G A r).image (mapSet e):=by
  ext S
  constructor
  · intro hS
    let P:=mapSet e.symm S
    have hP : mapSet e P=S:=ZgX e.symm S
    exact Finset.mem_image.mpr ⟨P,(Zha e).mp (by rwa [hP]),hP⟩
  · intro hS
    obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hS
    exact (Zha e).mpr hP
theorem ZfU (e : G ≃g H) : (Zcj H Finset.univ).card=(Zcj G Finset.univ).card:=by
  rw [←Zhc e,ZfV,Finset.card_image_of_injOn (ZgW e).injOn]
theorem ZfZ (r : V) :
    (Zlx H Finset.univ (e r)).card=(Zlx G Finset.univ r).card:=by
  rw [←Zhc e,Zga,Finset.card_image_of_injOn (ZgW e).injOn]
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
def ZlX (k : ℕ) (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ:=⟨p.1+k,p.2⟩
def ZlZ (k : ℕ) (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ:=⟨p.1,p.2+k⟩
theorem ZlY (k : ℕ) : Function.Injective (ZlX k):=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [ZlX] at h ⊢
  omega
theorem Zma (k : ℕ) : Function.Injective (ZlZ k):=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [ZlZ] at h ⊢
  omega
def Zgb (n j : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((tri (n-1)).filter fun p=>j≤ p.1 ∨ n≤ j+p.2)
set_option maxHeartbeats 2000000 in
theorem Zgd {n j : ℕ} (hj : 0< j) (hjn : j< n) :
    Zgb n j=(tri (n-1-j)).image (ZlX j) ∪ (tri (j-1)).image (ZlZ (n-j)):=by
  ext p
  simp only [Zgb,Finset.mem_filter,Zhy,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨hp,(h|h)⟩
    · left
      refine ⟨⟨p.1-j,p.2⟩,by simp only; omega,?_⟩
      rcases p with ⟨a,b⟩
      dsimp at hp h
      simp [ZlX]; omega
    · right
      refine ⟨⟨p.1,p.2-(n-j)⟩,by simp only; omega,?_⟩
      rcases p with ⟨a,b⟩
      dsimp at hp h
      simp [ZlZ]; omega
  · rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · dsimp [ZlX] at *
      omega
    · dsimp [ZlZ] at *
      omega
set_option maxHeartbeats 2000000 in
theorem Zgc {n j : ℕ} (hj : 0< j) (hjn : j< n) :
    (Zgb n j).card=(tri (n-1-j)).card+(tri (j-1)).card:=by
  have hd : Disjoint ((tri (n-1-j)).image (ZlX j)) ((tri (j-1)).image (ZlZ (n-j))):=by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hq
    have ha':=Zhy.mp ha
    have hb':=Zhy.mp hb
    have h₁:=congrArg Sigma.fst he
    have h₂:=congrArg Sigma.snd he
    dsimp [ZlX,ZlZ] at h₁ h₂
    omega
  rw [Zgd hj hjn,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injOn (ZlY _).injOn,Finset.card_image_of_injOn (Zma _).injOn]
set_option maxHeartbeats 2000000 in
theorem ZkZ {n : ℕ} (hn : 0< n) (u : Fin n) :
    Zge (ZkJ n) Finset.univ (⟨0,hn⟩:Fin n) u =
      insert Finset.univ ((Zgb n u.val).image (ZkE n)):=by
  ext S
  rw [Zhq,Zle hn]
  constructor
  · rintro ⟨h,hu⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact Finset.mem_insert_self _ _
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,Zhw.mp hu⟩,rfl⟩)
  · intro hS
    rcases Finset.mem_insert.mp hS with rfl|hS
    · exact ⟨Finset.mem_insert_self _ _,Finset.mem_univ _⟩
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hS
      obtain ⟨hpt,hpu⟩:=Finset.mem_filter.mp hp
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hpt,rfl⟩),Zhw.mpr hpu⟩
set_option maxHeartbeats 2000000 in
theorem ZkX {n : ℕ} (hn : 0< n) (u : Fin n) (hu : 0< u.val) :
    (Zge (ZkJ n) Finset.univ (⟨0,hn⟩:Fin n) u).card =
      1+(tri (n-1-u.val)).card+(tri (u.val-1)).card:=by
  rw [ZkZ hn u,Finset.card_insert_of_notMem,Finset.card_image_of_injOn,Zgc hu u.isLt]
  · omega
  · intro p hp q hq he
    exact ZkG n (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  · intro h
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
    exact ZkH (Finset.mem_filter.mp hp).1 he
set_option maxHeartbeats 2000000 in
theorem ZkW {n : ℕ} (hn : 2≤ n) (u : Fin n)
    (hu : u.val=n/2) :
    (Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) u).card =
      1+(n-1)^2/4:=by
  have hp : 0< u.val:=by omega
  rw [ZkX (by omega) u hp]
  have h₁:=Znn (n-1-u.val)
  have h₂:=Znn (u.val-1)
  have hn' : n=2*u.val ∨ n=2*u.val+1:=by omega
  rcases hn' with h|h
  · have he : n-1-u.val=u.val-1:=by omega
    rw [he] at h₁ ⊢
    have hh : (n-1)^2=4*((u.val-1)*u.val)+1:=by
      have hsub : u.val-1+1=u.val:=by omega
      have hnsub : n-1+1=n:=by omega
      nlinarith
    rw [hh]
    rw [Nat.mul_add_div (by decide : 0< 4)]
    have hh' : u.val-1+1=u.val:=by omega
    rw [hh'] at h₂
    omega
  · have he : n-1-u.val=u.val:=by omega
    rw [he] at h₁ ⊢
    have hh : (n-1)^2=4*u.val^2:=by
      have hnsub : n-1=2*u.val:=by omega
      rw [hnsub]; ring
    rw [hh,Nat.mul_div_cancel_left _ (by decide : 0< 4)]
    have hh' : u.val-1+1=u.val:=by omega
    rw [hh'] at h₂
    have hmul : u.val*(u.val+1)+(u.val-1)*u.val=2*u.val^2:=by nlinarith
    omega
set_option maxHeartbeats 2000000 in
theorem Zbe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (r : V) :
    ZaY G A r=Zcj G (A.erase r):=by
  ext S
  simp only [ZaY,Finset.mem_filter,Zhn]
  constructor
  · rintro ⟨⟨hST,hne,hc⟩,hn⟩
    exact ⟨fun x hx=>Finset.mem_erase.mpr ⟨fun h=>hn (h ▸ hx),hST hx⟩,hne,hc⟩
  · rintro ⟨hST,hne,hc⟩
    exact ⟨⟨fun x hx=>(Finset.mem_erase.mp (hST hx)).2,hne,hc⟩,fun hm=>(Finset.mem_erase.mp (hST hm)).1 rfl⟩
set_option maxHeartbeats 2000000 in
def ZkP (n : ℕ) :
    pathGraph n ≃g (ZkJ (n+1)).induce (((Finset.univ:Finset (Fin (n+1))).erase ⟨0,by omega⟩):Set (Fin (n+1))) where
  toEquiv:={
    toFun:=fun i=>⟨⟨i.val+1,by omega⟩,Finset.mem_erase.mpr ⟨by intro he; have h:=congrArg Fin.val he; simp only [Fin.val_mk] at h; omega,Finset.mem_univ _⟩⟩
    invFun:=fun x=>⟨x.val.val-1,by
      have h:=x.val.isLt
      have hne:=(Finset.mem_erase.mp x.property).1
      have h0 : 0< x.val.val:=by
        by_contra! hh
        exact hne (Fin.ext (by simp only [Fin.val_mk]; omega))
      omega⟩
    left_inv:=by intro i; apply Fin.ext; simp
    right_inv:=by
      intro x; apply Subtype.ext; apply Fin.ext
      have hne:=(Finset.mem_erase.mp x.property).1
      have h0 : 0< x.val.val:=by
        by_contra! hh
        exact hne (Fin.ext (by simp only [Fin.val_mk]; omega))
      change x.val.val-1+1=x.val.val
      omega
  }
  map_rel_iff':=by
    intro i j
    change (ZkJ (n+1)).Adj ⟨i.val+1,_⟩ ⟨j.val+1,_⟩ ↔ (pathGraph n).Adj i j
    rw [ZkQ,pathGraph_adj]
    simp only [Fin.val_mk]
    omega
theorem ZkR (n : ℕ) :
    2*(ZaY (ZkJ (n+1)) Finset.univ (⟨0,by omega⟩:Fin (n+1))).card=n*(n+1):=by
  rw [Zbe,←Zfv]
  rw [ZfU (ZkP n),ZiK]
theorem ZkS (n : ℕ) :
    (Zcj (ZkJ (n+1)) Finset.univ).card=n*(n+1)+1:=by
  have h₁:=Zlc (n:=n+1) (by omega)
  have h₂:=ZkR n
  have hh:=ZbN (ZkJ (n+1)) Finset.univ (⟨0,by omega⟩:Fin (n+1))
  rw [Nat.add_sub_cancel] at h₁
  nlinarith
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1500000 in
theorem ZmO {T A B : Finset V} {r : V} (h : Zav G T A B r) :
    Split (G.induce (T:Set V)) (A.subtype fun x=>x∈(T:Set V)) (B.subtype fun x=>x∈(T:Set V))
      (⟨r,h.ZgA G (h.ZlL G)⟩:↥(T:Set V)):=by
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [Finset.mem_union,Finset.mem_univ,iff_true,Finset.mem_subtype]
    exact h.mem_or G x.property
  · ext x
    rw [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hxA,hxB⟩
      exact Subtype.ext (h.Zdi G (Finset.mem_subtype.mp hxA) (Finset.mem_subtype.mp hxB))
    · intro he
      subst x
      exact ⟨Finset.mem_subtype.mpr (h.ZlL G),Finset.mem_subtype.mpr (h.ZlT G)⟩
  · intro x hx y hy hxr hyr ha
    exact h.nocross x.val (Finset.mem_subtype.mp hx) y.val (Finset.mem_subtype.mp hy)
      (fun he=>hxr (Subtype.ext he)) (fun he=>hyr (Subtype.ext he)) ha
set_option maxHeartbeats 1500000 in
theorem Zft (T A : Finset V) (hAT : A⊆T) (r : ↥(T:Set V)) :
    (ZaY (G.induce (T:Set V)) (A.subtype fun x=>x∈(T:Set V)) r).card=(ZaY G A r.val).card:=by
  rw [Zbe,Zbe]
  have he : lift T ((A.subtype fun x=>x∈(T:Set V)).erase r)=A.erase r.val:=by rw [ZgE,ZgK T A hAT]
  let P:=(A.subtype fun x=>x∈(T:Set V)).erase r
  have him : ((Zcj (G.induce (T:Set V)) P).image (lift T))=Zcj G (lift T P):=by
    ext S
    rw [Finset.mem_image,Zhn]
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      obtain ⟨hZP,hne,hc⟩:=(Zhn _).mp hZ
      refine ⟨Finset.map_subset_map.mpr hZP,Finset.card_pos.mp (by rw [ZgD]; exact Finset.card_pos.mpr hne),(Zfs G T Z).mp hc⟩
    · rintro ⟨hSP,hne,hc⟩
      let Z:=S.subtype fun x=>x∈(T:Set V)
      have heZ : lift T Z=S:=ZgK T S (hSP.trans (ZgI T P))
      have hZP : Z⊆P:=by
        intro z hz
        exact (Zhs z).mp (hSP (heZ ▸ (Zhs z).mpr hz))
      refine ⟨Z,(Zhn _).mpr ⟨hZP,Finset.card_pos.mp (by rw [←ZgD T Z,heZ]; exact Finset.card_pos.mpr hne),?_⟩,heZ⟩
      exact (Zfs G T Z).mpr (heZ.symm ▸ hc)
  rw [←he]
  change (Zcj (G.induce (T:Set V)) P).card=(Zcj G (lift T P)).card
  rw [←him,Finset.card_image_of_injOn (ZgF T).injOn]
set_option maxHeartbeats 1500000 in
theorem ZfI (T A : Finset V) (hAT : A⊆T) (r : ↥(T:Set V)) :
    (Zlx (G.induce (T:Set V)) (A.subtype fun x=>x∈(T:Set V)) r).card=(Zlx G A r.val).card:=by
  let P:=A.subtype fun x=>x∈(T:Set V)
  have he : lift T P=A:=ZgK T A hAT
  have him : ((Zlx (G.induce (T:Set V)) P r).image (lift T))=Zlx G A r.val:=by
    ext S
    rw [Finset.mem_image,Zhx]
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      obtain ⟨⟨hZP,hne,hc⟩,hrZ⟩:=(Zhx _).mp hZ
      refine ⟨⟨?_,Finset.card_pos.mp (by rw [ZgD]; exact Finset.card_pos.mpr hne),(Zfs G T Z).mp hc⟩,(Zhs r).mpr hrZ⟩
      rw [←he]
      exact Finset.map_subset_map.mpr hZP
    · rintro ⟨⟨hSA,hne,hc⟩,hrS⟩
      let Z:=S.subtype fun x=>x∈(T:Set V)
      have heZ : lift T Z=S:=ZgK T S (hSA.trans hAT)
      have hZP : Z⊆P:=by
        intro z hz
        exact (Zhs z).mp (he.symm ▸ hSA (heZ ▸ (Zhs z).mpr hz))
      have hrZ : r∈Z:=(Zhs r).mp (heZ.symm ▸ hrS)
      exact ⟨Z,(Zhx _).mpr ⟨⟨hZP,⟨r,hrZ⟩,(Zfs G T Z).mpr (heZ.symm ▸ hc)⟩,hrZ⟩,heZ⟩
  rw [←him,Finset.card_image_of_injOn (ZgF T).injOn]
theorem Zav.ZcQ {T A B : Finset V} {r : V} (h : Zav G T A B r) :
    (Zcj G T).card=(ZaY G A r).card+(ZaY G B r).card+
      (Zlx G A r).card*(Zlx G B r).card:=by
  have hh:=(ZmO G h).ZcQ (G.induce (T:Set V))
  rw [Zfv G T,Zft G T A (h.ZgA G),Zft G T B (h.ZkD G),
    ZfI G T A (h.ZgA G),ZfI G T B (h.ZkD G)] at hh
  exact hh
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem ZfA (T A : Finset V) (hAT : A⊆T) (x : ↥(T:Set V)) :
    x∈ZcR (G.induce (T:Set V)) (A.subtype fun x=>x∈(T:Set V)) ↔ x.val∈ZcR G A:=by
  simp only [ZcR,Finset.mem_filter,Finset.mem_subtype]
  rw [Zfs G T ((A.subtype fun x=>x∈(T:Set V)).erase x),ZgE,ZgK T A hAT]
set_option maxHeartbeats 1000000 in
theorem Zav.ZcW {T A B : Finset V} {r x : V}
    (h : Zav G T A B r) (hx : x∈A) (hne : x≠r) (hB : (G.induce (B:Set V)).Connected) :
    x∈ZcR G T ↔ x∈ZcR G A:=by
  let K:=G.induce (T:Set V)
  let rT : ↥(T:Set V):=⟨r,h.ZgA G (h.ZlL G)⟩
  let xT : ↥(T:Set V):=⟨x,h.ZgA G hx⟩
  let A':=A.subtype fun x=>x∈(T:Set V)
  let B':=B.subtype fun x=>x∈(T:Set V)
  have hB' : (K.induce (B':Set ↥(T:Set V))).Connected:=by
    apply (Zfs G T B').mpr
    rw [ZgK T B (h.ZkD G)]
    exact hB
  have h₁:=(ZmO G h).ZcW K (show xT∈A' from Finset.mem_subtype.mpr hx) (fun he=>hne (congrArg Subtype.val he)) hB'
  have h₂:=ZfA G T A (h.ZgA G) xT
  have h₃:=ZfA G T T Finset.Subset.rfl xT
  have he : T.subtype (fun x=>x∈(T:Set V))=Finset.univ:=by ext z; simp [z.property]
  rw [he] at h₃
  exact h₃.symm.trans (h₁.trans h₂)
theorem Zav.ZcX {T A B : Finset V} {r x : V}
    (h : Zav G T A B r) (hx : x∈B) (hne : x≠r) (hA : (G.induce (A:Set V)).Connected) :
    x∈ZcR G T ↔ x∈ZcR G B :=
  (h.symm G).ZcW G hx hne hA
theorem Zav.ZlH {T A B : Finset V} {r : V} (h : Zav G T A B r) :
    (Zlx G T r).card=(Zlx G A r).card*(Zlx G B r).card:=by
  have hh:=(ZmO G h).ZlD (G.induce (T:Set V))
  rw [ZfG G T,ZfI G T A (h.ZgA G),ZfI G T B (h.ZkD G)] at hh
  exact hh
set_option maxHeartbeats 1000000 in
theorem Zav.Zbb {T A B : Finset V} {r : V} (h : Zav G T A B r) :
    (ZaY G T r).card=(ZaY G A r).card+(ZaY G B r).card:=by
  have hT:=ZbN G T r
  have hA:=ZbN G A r
  have hB:=ZbN G B r
  have hh:=h.ZcQ G
  have hr:=h.ZlH G
  omega
theorem Zav.Zmb {T A B : Finset V} {r : V} (h : Zav G T A B r) :
    A.card+B.card=T.card+1:=by
  have hh:=Finset.card_union_add_card_inter A B
  rw [h.cover,h.inter,Finset.card_singleton] at hh
  exact hh.symm
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
theorem ZgV (A : Finset V) (r : V) :
    mapSet e (A.erase r)=(mapSet e A).erase (e r) :=
  Finset.map_erase _ _ _
theorem ZgU (A : Finset V) (r : V) :
    e r∈ZcR H (mapSet e A) ↔ r∈ZcR G A:=by
  simp only [ZcR,Finset.mem_filter,ZgY]
  rw [←ZgV e A r,←ZgS e (A.erase r)]
theorem ZgT (A : Finset V) :
    mapSet e (ZcR G A)=ZcR H (mapSet e A):=by
  ext w
  obtain ⟨r,rfl⟩:=e.toEquiv.surjective w
  change e r∈mapSet e (ZcR G A) ↔ e r∈ZcR H (mapSet e A)
  rw [ZgY,ZgU]
theorem ZfW (e : G ≃g H) : (ZcR H Finset.univ).card=(ZcR G Finset.univ).card:=by
  rw [←Zhc e,←ZgT]
  exact Finset.card_map _
theorem ZfX (r : V) :
    ((ZcR H Finset.univ).erase (e r)).card=((ZcR G Finset.univ).erase r).card:=by
  rw [←Zhc e,←ZgT,←ZgV]
  exact Finset.card_map _
theorem ZfT (r : V) :
    (ZaY H Finset.univ (e r)).card=(ZaY G Finset.univ r).card:=by
  have h₁:=ZbN H Finset.univ (e r)
  have h₂:=ZbN G Finset.univ r
  rw [ZfU e,ZfZ e] at h₁
  omega
set_option maxHeartbeats 1000000 in
theorem ZfY (r s : V) : (Zge H Finset.univ (e r) (e s)).card=(Zge G Finset.univ r s).card:=by
  have hh : mapSet e '' (Zge G Finset.univ r s:Set (Finset V)) = (Zge H Finset.univ (e r) (e s):Set (Finset W)):=by
    ext S
    constructor
    · rintro ⟨P,hP,rfl⟩
      obtain ⟨hr,hs⟩:=(Zhq G).mp hP
      apply (Zhq H).mpr
      exact ⟨by rw [←Zhc e]; exact (Zha e).mpr hr,(ZgY e).mpr hs⟩
    · intro hS
      obtain ⟨hr,hs⟩:=(Zhq H).mp hS
      let P:=mapSet e.symm S
      have he : mapSet e P=S:=ZgX e.symm S
      refine ⟨P,(Zhq G).mpr ⟨(Zha e).mp (by rw [he,Zhc]; exact hr),(ZgY e).mp (by rwa [he])⟩,he⟩
  have he : (Zge G Finset.univ r s).image (mapSet e)=Zge H Finset.univ (e r) (e s):=by
    apply Finset.coe_injective
    rwa [Finset.coe_image]
  rw [←he,Finset.card_image_of_injOn (ZgW e).injOn]
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
set_option maxHeartbeats 2000000 in
def ZeT (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W)) : SimpleGraph (V⊕W) where
  Adj
    | Sum.inl x,Sum.inl y => G.Adj x y
    | Sum.inr x,Sum.inr y => H.Adj (some x) (some y)
    | Sum.inl x,Sum.inr y => x=r ∧ H.Adj none (some y)
    | Sum.inr x,Sum.inl y => y=r ∧ H.Adj (some x) none
  symm:=⟨by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact h.symm
    · exact ⟨h.1,h.2.symm⟩
    · exact ⟨h.1,h.2.symm⟩
    · exact h.symm⟩
  loopless:=⟨by intro x; rcases x with x|x; exact G.loopless.irrefl _; exact H.loopless.irrefl _⟩
def ZeW : Finset (V⊕W):=Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩
def Zfd (r : V) : Finset (V⊕W):=insert (Sum.inl r) (Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩)
theorem Zfb (x : V) : Sum.inl x∈(ZeW:Finset (V⊕W)):=Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
theorem Zfj (r : V) (x : W) : Sum.inr x∈(Zfd r:Finset (V⊕W)):=Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩)
theorem Zfc (x : W) : Sum.inr x∉(ZeW:Finset (V⊕W)):=by
  intro h; obtain ⟨a,ha,he⟩:=Finset.mem_map.mp h; cases he
theorem Zfi (r x : V) : (Sum.inl x:V⊕W)∈Zfd r ↔ x=r:=by
  unfold Zfd
  simp
theorem Zfa : (ZeW:Finset (V⊕W)).card=Fintype.card V:=by simp [ZeW]
theorem Zfh (r : V) : (Zfd r:Finset (V⊕W)).card=Fintype.card W+1:=by
  unfold Zfd
  rw [Finset.card_insert_of_notMem]
  · simp
  · intro hm; obtain ⟨y,hy,he⟩:=Finset.mem_map.mp hm; cases he
set_option maxHeartbeats 2000000 in
theorem Zfp (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W)) :
    Split (ZeT G r H) ZeW (Zfd r) (Sum.inl r):=by
  refine ⟨?_,?_,?_⟩
  · ext x; rcases x with x|x
    · exact iff_of_true (Finset.mem_union_left _ (Zfb x)) (Finset.mem_univ _)
    · exact iff_of_true (Finset.mem_union_right _ (Zfj r x)) (Finset.mem_univ _)
  · ext x; rcases x with x|x
    · rw [Finset.mem_inter,Zfi,Finset.mem_singleton,Sum.inl.injEq]
      exact ⟨fun h=>h.2,fun h=>⟨Zfb x,h⟩⟩
    · simp [Zfc]
  · intro x hx y hy hxr hyr ha
    rcases x with x|x <;> rcases y with y|y
    · exact hyr (congrArg Sum.inl ((Zfi r y).mp hy))
    · exact hxr (congrArg Sum.inl ha.1)
    · exact Zfc x hx
    · exact Zfc x hx
def ZeY (x : V) : ↥((ZeW:Finset (V⊕W)):Set (V⊕W)) :=
  ⟨Sum.inl x,Zfb x⟩
set_option maxHeartbeats 2000000 in
def ZeX : V≃↥((ZeW:Finset (V⊕W)):Set (V⊕W)) :=
  Equiv.ofBijective ZeY ⟨by
    intro x y h
    exact Sum.inl.inj (congrArg Subtype.val h),by
    intro x
    rcases x with ⟨x,hx⟩
    rcases x with x|x
    · exact ⟨x,Subtype.ext rfl⟩
    · exact (Zfc x hx).elim⟩
def Zff (r : V) : Option W→↥((Zfd r:Finset (V⊕W)):Set (V⊕W))
  | none => ⟨Sum.inl r,(Zfi r r).mpr rfl⟩
  | some y => ⟨Sum.inr y,Zfj r y⟩
set_option maxHeartbeats 2000000 in
def Zfe (r : V) : Option W≃↥((Zfd r:Finset (V⊕W)):Set (V⊕W)) :=
  Equiv.ofBijective (Zff r) ⟨by
    intro x y h
    rcases x with _|x <;> rcases y with _|y
    · rfl
    · have hh:=congrArg Subtype.val h; cases hh
    · have hh:=congrArg Subtype.val h; cases hh
    · exact congrArg some (Sum.inr.inj (congrArg Subtype.val h)),by
    intro x
    rcases x with ⟨x,hx⟩
    rcases x with x|x
    · exact ⟨none,Subtype.ext (congrArg Sum.inl ((Zfi r x).mp hx).symm)⟩
    · exact ⟨some x,Subtype.ext rfl⟩⟩
def ZeZ (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W)) :
    G ≃g (ZeT G r H).induce ((ZeW:Finset (V⊕W)):Set (V⊕W)) where
  toEquiv:=ZeX
  map_rel_iff':=Iff.rfl
set_option maxHeartbeats 2000000 in
def Zfg (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W)) :
    H ≃g (ZeT G r H).induce ((Zfd r:Finset (V⊕W)):Set (V⊕W)) where
  toEquiv:=Zfe r
  map_rel_iff':=by
    intro x y
    rcases x with _|x <;> rcases y with _|y
    · change G.Adj r r ↔ H.Adj none none; simp
    · change r=r ∧ H.Adj none (some y) ↔ H.Adj none (some y); simp
    · change r=r ∧ H.Adj (some x) none ↔ H.Adj (some x) none; simp
    · rfl
set_option maxHeartbeats 2000000 in
theorem Zfk (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W))
    (hG : G.Connected) (hH : H.Connected) : (ZeT G r H).Connected:=by
  let K:=ZeT G r H
  let A : Finset (V⊕W):=ZeW
  let B : Finset (V⊕W):=Zfd r
  have hs:=Zfp G r H
  have hA:=(ZeZ G r H).connected_iff.mp hG
  have hB:=(Zfg G r H).connected_iff.mp hH
  have h:=K.induce_union_connected hA.preconnected hB.preconnected ⟨Sum.inl r,hs.ZlL K,hs.ZlT K⟩
  rw [←Finset.coe_union,hs.cover,Finset.coe_univ] at h
  exact (SimpleGraph.induceUnivIso K).connected_iff.mp h
set_option maxHeartbeats 2000000 in
theorem Zfl (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W)) :
    (Zcj (ZeT G r H) Finset.univ).card =
      (ZaY G Finset.univ r).card+(ZaY H Finset.univ none).card+
      (Zlx G Finset.univ r).card*(Zlx H Finset.univ none).card:=by
  let K:=ZeT G r H
  let A : Finset (V⊕W):=ZeW
  let B : Finset (V⊕W):=Zfd r
  have h:=(Zfp G r H).ZcQ K
  have hA : (Zlx K A (Sum.inl r)).card=(Zlx G Finset.univ r).card:=by
    rw [←ZfG K A ⟨Sum.inl r,Zfb r⟩]
    exact ZfZ (ZeZ G r H) r
  have hB : (Zlx K B (Sum.inl r)).card=(Zlx H Finset.univ none).card:=by
    rw [←ZfG K B ⟨Sum.inl r,(Zfi r r).mpr rfl⟩]
    exact ZfZ (Zfg G r H) none
  have hNA : (Zcj K A).card=(Zcj G Finset.univ).card:=by
    rw [←Zfv K A]
    exact ZfU (ZeZ G r H)
  have hNB : (Zcj K B).card=(Zcj H Finset.univ).card:=by
    rw [←Zfv K B]
    exact ZfU (Zfg G r H)
  have hcA:=ZbN K A (Sum.inl r)
  have hcB:=ZbN K B (Sum.inl r)
  have hcg:=ZbN G Finset.univ r
  have hch:=ZbN H Finset.univ none
  have hSA : (ZaY K A (Sum.inl r)).card=(ZaY G Finset.univ r).card:=by omega
  have hSB : (ZaY K B (Sum.inl r)).card=(ZaY H Finset.univ none).card:=by omega
  rw [hA,hB,hSA,hSB] at h
  exact h
set_option maxHeartbeats 2000000 in
theorem Zfm (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W))
    (hG : G.Connected) (hH : H.Connected) (hG2 : 2≤ Fintype.card V) (hH2 : 1≤ Fintype.card W) :
    (ZcR (ZeT G r H) Finset.univ).card =
      ((ZcR G Finset.univ).erase r).card+((ZcR H Finset.univ).erase none).card+1:=by
  let K:=ZeT G r H
  let A : Finset (V⊕W):=ZeW
  let B : Finset (V⊕W):=Zfd r
  have hA:=(ZeZ G r H).connected_iff.mp hG
  have hB:=(Zfg G r H).connected_iff.mp hH
  have h:=(Zfp G r H).ZcT K hA hB (by rw [Zfa]; exact hG2) (by rw [Zfh]; omega)
  have hcA : ((ZcR K A).erase (Sum.inl r)).card=((ZcR G Finset.univ).erase r).card:=by
    rw [←Zfy K A ⟨Sum.inl r,Zfb r⟩]
    exact ZfX (ZeZ G r H) r
  have hcB : ((ZcR K B).erase (Sum.inl r)).card=((ZcR H Finset.univ).erase none).card:=by
    rw [←Zfy K B ⟨Sum.inl r,(Zfi r r).mpr rfl⟩]
    exact ZfX (Zfg G r H) none
  rwa [hcA,hcB] at h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem ZlW {T P Q : Finset V} {r : V}
    (hT : (G.induce (T:Set V)).Connected) (hr : r∈T)
    (he : (Zlx G T r).card=T.card)
    (hP : P∈Zlx G T r) (hQ : Q∈Zlx G T r)
    (hs : P.card=Q.card) : P=Q:=by
  by_contra hne
  have hh:=ZlF G hT hr hP hQ hne hs
  omega
set_option maxHeartbeats 2000000 in
theorem ZlV (hG : G.Connected) (r : V)
    (he : (Zlx G Finset.univ r).card=Fintype.card V) :
    ∃ i : pathGraph (Fintype.card V) ≃g G, i ⟨0,Fintype.card_pos_iff.mpr ⟨r⟩⟩=r:=by
  let n:=Fintype.card V
  let U : Finset V:=Finset.univ
  have hn : 0< n:=Fintype.card_pos_iff.mpr ⟨r⟩
  have hU : (G.induce (U:Set V)).Connected:=by
    change (G.induce ((Finset.univ:Finset V):Set V)).Connected
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  have hu : U.card=n:=Finset.card_univ
  have hru : r∈U:=Finset.mem_univ _
  have hUnique {P Q : Finset V} (hP : P∈Zlx G U r) (hQ : Q∈Zlx G U r)
      (hc : P.card=Q.card) : P=Q:=ZlW G hU hru (he.trans hu.symm) hP hQ hc
  have hchoose (k : ℕ) : ∃ S : Finset V, k≤ n →
      S.card=k ∧ (k=0 ∨ S∈Zlx G U r):=by
    by_cases hk : k≤ n
    · by_cases hk0 : k=0
      · exact ⟨∅,fun _=>⟨by simp [hk0],Or.inl hk0⟩⟩
      · obtain ⟨S,hSU,hrS,hSk,hSc⟩:=Zdk G hU hru k (by omega) (by omega)
        exact ⟨S,fun _=>⟨hSk,Or.inr ((Zhx G).mpr ⟨⟨hSU,⟨r,hrS⟩,hSc⟩,hrS⟩)⟩⟩
    · exact ⟨∅,fun h => (hk h).elim⟩
  choose S hS using hchoose
  have hcard (k : ℕ) (hk : k≤ n):=(hS k hk).1
  have hroot (k : ℕ) (hk : k≤ n) (hk0 : 0< k) : S k∈Zlx G U r :=
    (hS k hk).2.resolve_left (by omega)
  have hmono {a b : ℕ} (hab : a≤ b) (hb : b≤ n) : S a⊆S b:=by
    by_cases ha : a=0
    · have he : S a=∅:=Finset.card_eq_zero.mp (by simpa [ha] using hcard a (by omega))
      rw [he]; exact Finset.empty_subset _
    · have hB:=(Zhx G).mp (hroot b hb (by omega))
      obtain ⟨P,hPB,hrP,hPa,hPc⟩:=Zdk G hB.1.2.2 hB.2 a (by omega) (by rw [hcard b hb]; exact hab)
      have hP : P∈Zlx G U r:=(Zhx G).mpr ⟨⟨Finset.subset_univ _,⟨r,hrP⟩,hPc⟩,hrP⟩
      have he:=hUnique (hroot a (by omega) (by omega)) hP (by rw [hcard a (by omega),hPa])
      rwa [he]
  have hchoose' (i : Fin n) : ∃ x : V, x∈S (i.val+1) ∧ x∉S i.val:=by
    apply Finset.not_subset.mp
    intro h
    have hh:=Finset.card_le_card h
    rw [hcard _ (by omega),hcard _ (by omega)] at hh
    omega
  choose f hf using hchoose'
  have hmem (i : Fin n) (k : ℕ) (hk : k≤ n) : f i∈S k ↔ i.val< k:=by
    constructor
    · intro h
      by_contra hn
      exact (hf i).2 (hmono (by omega) (by omega) h)
    · intro h
      exact hmono (by omega) hk (hf i).1
  have hinj : Function.Injective f:=by
    intro i j heq
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have hh:=(hmem i j.val (by omega)).mpr hlt
      rw [heq] at hh
      exact (hf j).2 hh
    · have hh:=(hmem j i.val (by omega)).mpr hlt
      rw [←heq] at hh
      exact (hf i).2 hh
  have hbij : Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,by simp [n]⟩
  let e:=Equiv.ofBijective f hbij
  have hskip (i j : Fin n) (hij : i.val+1< j.val) (ha : G.Adj (f i) (f j)) : False:=by
    have hrS:=(Zhx G).mp (hroot (i.val+1) (by omega) (by omega))
    have hnS : f j∉S (i.val+1):=by
      intro h
      have hjlt:=(hmem j (i.val+1) (by omega)).mp h
      omega
    have hc:=Zcr G hrS.1.2.2 (hf i).1 ha
    have hP : insert (f j) (S (i.val+1))∈Zlx G U r :=
      (Zhx G).mpr ⟨⟨Finset.subset_univ _,⟨r,Finset.mem_insert_of_mem hrS.2⟩,hc⟩,Finset.mem_insert_of_mem hrS.2⟩
    have he:=hUnique hP (hroot (i.val+2) (by omega) (by omega)) (by rw [Finset.card_insert_of_notMem hnS,hcard _ (by omega),hcard _ (by omega)])
    have hj : f j∈S (i.val+2):=by rw [←he]; simp
    have hlt:=(hmem j _ (by omega)).mp hj
    omega
  have hadj (i j : Fin n) (ha : G.Adj (f i) (f j)) : i.val+1=j.val ∨ j.val+1=i.val:=by
    have hij : i.val≠j.val:=fun h => ha.ne (congrArg f (Fin.ext h))
    by_contra! h
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact hskip i j (by omega) ha
    · exact hskip j i (by omega) ha.symm
  have hconsec (i j : Fin n) (hij : i.val+1=j.val) : G.Adj (f i) (f j):=by
    have hJ:=(Zhx G).mp (hroot (j.val+1) (by omega) (by omega))
    let B : Set (S (j.val+1):Set V):={x|x.val∈S j.val}
    have hB : B.Nonempty:=by
      refine ⟨⟨f i,(hmem i _ (by omega)).mpr (by omega)⟩,?_⟩
      exact (hmem i _ (by omega)).mpr (by omega)
    have hBc : Bᶜ.Nonempty:=⟨⟨f j,(hf j).1⟩,(hf j).2⟩
    obtain ⟨x,hx,y,hy,ha⟩:=Zcq (G.induce (S (j.val+1):Set V)) hJ.1.2.2 B hB hBc
    obtain ⟨a,ha'⟩:=hbij.2 x.val
    obtain ⟨b,hb'⟩:=hbij.2 y.val
    change x.val∈S j.val at hx
    change y.val∉S j.val at hy
    have hx' : a.val< j.val:=(hmem a _ (by omega)).mp (by rw [ha']; exact hx)
    have hy' : b.val≤ j.val:=by
      have hh:=(hmem b (j.val+1) (by omega)).mp (by rw [hb']; exact y.property)
      omega
    have hy'' : j.val≤ b.val:=by
      by_contra hn
      exact hy (by rw [←hb']; exact (hmem b _ (by omega)).mpr (by omega))
    have hbJ : b=j:=Fin.ext (by omega)
    have hAdj : G.Adj (f a) (f b):=by rw [ha',hb']; exact ha
    have hneighbor:=hadj a b hAdj
    have haI : a=i:=Fin.ext (by rcases hneighbor with h|h <;> have hbj:=congrArg Fin.val hbJ <;> omega)
    simpa [haI,hbJ] using hAdj
  let hIso : pathGraph n ≃g G :=
    { toEquiv:=e
      map_rel_iff':=by
        intro i j
        change G.Adj (f i) (f j) ↔ _
        rw [pathGraph_adj]
        constructor
        · exact hadj i j
        · rintro (h|h)
          · exact hconsec i j h
          · exact (hconsec j i h).symm }
  refine ⟨hIso,?_⟩
  change f ⟨0,hn⟩=r
  have hs1:=(Zhx G).mp (hroot 1 (by omega) (by decide))
  have hm : f ⟨0,hn⟩∈S 1:=(hf ⟨0,hn⟩).1
  have hc : (S 1).card=1:=hcard 1 (by omega)
  exact Finset.card_le_one.mp (by omega : (S 1).card≤ 1) _ hm _ hs1.2
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1000000 in
theorem ZiV (hG : G.Connected)
    (he : Fintype.card V*(Fintype.card V+1)=2*(Zcj G Finset.univ).card) :
    Nonempty (pathGraph (Fintype.card V) ≃g G):=by
  by_cases hn : 2≤ Fintype.card V
  · have hh:=Zia G hG hn
    obtain ⟨r,hr⟩:=Finset.card_pos.mp (by omega : 0<(ZhR G Finset.univ).card)
    have hdel:=(Zht G).mp hr
    have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
      rw [Finset.coe_univ]
      exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
    have hh:=ZiU G hU (Finset.mem_univ r) hdel.2 (by simpa using he)
    rw [Finset.card_univ] at hh
    obtain ⟨iso,_⟩:=ZlV G hG r hh.1
    exact ⟨iso⟩
  · obtain ⟨r⟩:=hG.nonempty
    have hpos : 0< Fintype.card V:=Fintype.card_pos_iff.mpr ⟨r⟩
    have hcard : Fintype.card V=1:=by omega
    have hle : (Zlx G Finset.univ r).card≤(Zcj G Finset.univ).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
      rw [Finset.coe_univ]
      exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
    have hge:=ZlE G hU (Finset.mem_univ r)
    rw [Finset.card_univ] at hge
    have hroot : (Zlx G Finset.univ r).card=Fintype.card V:=by rw [hcard] at he hge ⊢; omega
    obtain ⟨iso,_⟩:=ZlV G hG r hroot
    exact ⟨iso⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zax.Zni (hG : Zax G) (hn : 2≤ Fintype.card V) (r : V) :
    Fintype.card V*(Fintype.card V-1)+1≤(Zcj G Finset.univ).card:=by
  have hroot:=hG.ZlH G hn r
  have he : (((Finset.univ:Finset V).erase r):Set V)={r}ᶜ:=by ext x; simp
  have ha:=Zcn G (Finset.univ.erase r) (by rw [he]; exact hG.2 r)
  rw [Finset.card_erase_of_mem (Finset.mem_univ r),Finset.card_univ] at ha
  have hh:=ZbN G Finset.univ r
  rw [Zbe] at hh
  have hsub : Fintype.card V-1+1=Fintype.card V:=by omega
  rw [hsub] at ha
  nlinarith
set_option maxHeartbeats 2000000 in
theorem Zax.ZmZ (hG : Zax G) (hn : 2≤ Fintype.card V) (r : V)
    (heq : (Zcj G Finset.univ).card=Fintype.card V*(Fintype.card V-1)+1) :
    Nonempty (pathGraph (Fintype.card V-1) ≃g G.induce (((Finset.univ:Finset V).erase r):Set V)):=by
  let A : Finset V:=Finset.univ.erase r
  let n:=Fintype.card V-1
  have hA : A.card=n:=by simp [A,n,Finset.card_erase_of_mem]
  have hAcard : Fintype.card ↥(A:Set V)=n:=(Fintype.card_coe A).trans hA
  have he : (A:Set V)={r}ᶜ:=by ext x; simp [A]
  have hc : (G.induce (A:Set V)).Connected:=by rw [he]; exact hG.2 r
  have ha:=Zcn G A hc
  have hr:=hG.ZlH G hn r
  have hh:=ZbN G Finset.univ r
  rw [Zbe] at hh
  change (Zcj G Finset.univ).card=(Zcj G A).card+(Zlx G Finset.univ r).card at hh
  have hn' : n+1=Fintype.card V:=by dsimp [n]; omega
  have heA : A.card*(A.card+1)=2*(Zcj G A).card:=by
    rw [hA,hn'] at ha ⊢
    change Fintype.card V*n+2≤ 2*(Zlx G Finset.univ r).card at hr
    change (Zcj G Finset.univ).card=Fintype.card V*n+1 at heq
    nlinarith
  have he' : Fintype.card ↥(A:Set V)*(Fintype.card ↥(A:Set V)+1)=
      2*(Zcj (G.induce (A:Set V)) Finset.univ).card:=by
    rw [hAcard,Zfv G A]
    rwa [hA] at heA
  have hiso:=ZiV _ hc he'
  rwa [hAcard] at hiso
set_option maxHeartbeats 2000000 in
theorem ZmY {n : ℕ} (hG : Zax G) (hn : 2≤ n)
    (r : V) (e : pathGraph n ≃g G.induce (((Finset.univ:Finset V).erase r):Set V))
    (i j : Fin n) (hij : i≠j)
    (hend : ∀ k : Fin n, (pathGraph n).Adj i k → k=j) :
    G.Adj r (e i).val:=by
  let a:=(e i).val
  let b:=(e j).val
  have har : a≠r:=(Finset.mem_erase.mp (e i).property).1
  have hbr : b≠r:=(Finset.mem_erase.mp (e j).property).1
  have hab : a≠b:=fun h => hij (e.toEquiv.injective (Subtype.ext h))
  by_contra hno
  let K:=G.induce ({b}ᶜ:Set V)
  let P : Set ↥({b}ᶜ:Set V):={x|x.val=a}
  have hP : P.Nonempty:=⟨⟨a,hab⟩,rfl⟩
  have hPc : Pᶜ.Nonempty:=⟨⟨r,hbr.symm⟩,har.symm⟩
  obtain ⟨x,hx,y,hy,hadj⟩:=Zcq K (hG.2 b) P hP hPc
  change x.val=a at hx
  change y.val≠a at hy
  change G.Adj x.val y.val at hadj
  rw [hx] at hadj
  by_cases hyr : y.val=r
  · rw [hyr] at hadj; exact hno hadj.symm
  · let z : ↥(((Finset.univ:Finset V).erase r):Set V):=⟨y.val,Finset.mem_erase.mpr ⟨hyr,Finset.mem_univ _⟩⟩
    let k:=e.symm z
    have hek : e k=z:=e.toEquiv.apply_symm_apply z
    have hadj' : (pathGraph n).Adj i k:=by
      apply e.map_rel_iff.mp
      rw [hek]
      exact hadj
    have hkj:=hend k hadj'
    have hzb : y.val=b:=congrArg Subtype.val (hek.symm.trans (congrArg e hkj))
    exact y.property hzb
set_option maxHeartbeats 2000000 in
def Zdt {n : ℕ} (r : V) (hcard : Fintype.card V=n+1)
    (e : Fin n ≃ ↥(((Finset.univ:Finset V).erase r):Set V)) : Fin (n+1) ≃ V:=by
  let f : Fin (n+1) → V:=fun i =>
    if h : i.val=0 then r else (e ⟨i.val-1,by have hi:=i.isLt; omega⟩).val
  have hf : Function.Injective f:=by
    intro i j he
    apply Fin.ext
    by_cases hi : i.val=0 <;> by_cases hj : j.val=0
    · omega
    · simp only [f,hi,hj,dif_pos,dif_neg] at he
      have hne:=(Finset.mem_erase.mp (e ⟨j.val-1,by have hh:=j.isLt; omega⟩).property).1
      exact (hne he.symm).elim
    · simp only [f,hi,hj,dif_pos,dif_neg] at he
      have hne:=(Finset.mem_erase.mp (e ⟨i.val-1,by have hh:=i.isLt; omega⟩).property).1
      exact (hne he).elim
    · simp only [f,hi,hj,dif_neg] at he
      have h:=e.injective (Subtype.ext he)
      have hh:=congrArg Fin.val h
      simp only [Fin.val_mk] at hh
      omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simpa using hcard.symm⟩)
theorem Zdv {n : ℕ} (r : V) (hcard : Fintype.card V=n+1)
    (e : Fin n ≃ ↥(((Finset.univ:Finset V).erase r):Set V)) :
    Zdt r hcard e ⟨0,by omega⟩=r:=by simp [Zdt]
theorem Zdu {n : ℕ} (r : V) (hcard : Fintype.card V=n+1)
    (e : Fin n ≃ ↥(((Finset.univ:Finset V).erase r):Set V)) (i : Fin (n+1)) (hi : 0 < i.val) :
    Zdt r hcard e i=(e ⟨i.val-1,by have h:=i.isLt; omega⟩).val:=by
  unfold Zdt
  simp only [Equiv.ofBijective_apply, dif_neg (show i.val≠0 by omega)]
set_option maxHeartbeats 2000000 in
theorem Zax.ZkV {n : ℕ} (hG : Zax G) (hn : 2≤ n)
    (hcard : Fintype.card V=n+1)
    (heq : (Zcj G Finset.univ).card=n*(n+1)+1) (r : V) :
    ∃ e : ZkJ (n+1) ≃g G, e ⟨0,by omega⟩=r:=by
  have heq' : (Zcj G Finset.univ).card=Fintype.card V*(Fintype.card V-1)+1:=by rw [hcard,Nat.add_sub_cancel,mul_comm]; exact heq
  have htail:=hG.ZmZ G (by omega) r heq'
  rw [hcard,Nat.add_sub_cancel] at htail
  obtain ⟨e⟩:=htail
  let E:=Zdt r hcard e.toEquiv
  have hzero : E ⟨0,by omega⟩=r:=Zdv r hcard _
  have hpos (i : Fin (n+1)) (hi : 0 < i.val) :
      E i=(e ⟨i.val-1,by have h:=i.isLt; omega⟩).val:=Zdu r hcard _ i hi
  have hfirst : G.Adj r (e ⟨0,by omega⟩).val:=by
    apply ZmY G hG hn r e ⟨0,by omega⟩ ⟨1,by omega⟩ (by intro h; have hh:=congrArg Fin.val h; simp only [Fin.val_mk] at hh; omega)
    intro k hk
    rw [pathGraph_adj] at hk
    apply Fin.ext
    simp only [Fin.val_mk] at hk ⊢
    omega
  have hlast : G.Adj r (e ⟨n-1,by omega⟩).val:=by
    apply ZmY G hG hn r e ⟨n-1,by omega⟩ ⟨n-2,by omega⟩ (by intro h; have hh:=congrArg Fin.val h; simp only [Fin.val_mk] at hh; omega)
    intro k hk
    rw [pathGraph_adj] at hk
    have hlt:=k.isLt
    apply Fin.ext
    simp only [Fin.val_mk] at hk ⊢
    omega
  have hRoot (j : Fin (n+1)) (hj : j.val=1 ∨ j.val=n) : G.Adj (E ⟨0,by omega⟩) (E j):=by
    rw [hzero,hpos j (by omega)]
    rcases hj with h|h
    · have he : (⟨j.val-1,by have hh:=j.isLt; omega⟩:Fin n)=⟨0,by omega⟩:=Fin.ext (by simp only [Fin.val_mk]; omega)
      rwa [he]
    · have he : (⟨j.val-1,by have hh:=j.isLt; omega⟩:Fin n)=⟨n-1,by omega⟩:=Fin.ext (by simp only [Fin.val_mk]; omega)
      rwa [he]
  have hAdj (i j : Fin (n+1)) (h : (ZkJ (n+1)).Adj i j) : G.Adj (E i) (E j):=by
    by_cases hi : i.val=0
    · have hi' : i=(⟨0,by omega⟩:Fin (n+1)):=Fin.ext hi
      rw [hi'] at h ⊢
      apply hRoot
      rw [ZkQ] at h
      simp only [Fin.val_mk] at h
      rcases h with h|h|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
    · by_cases hj : j.val=0
      · have hj' : j=(⟨0,by omega⟩:Fin (n+1)):=Fin.ext hj
        rw [hj'] at h ⊢
        apply (hRoot i _).symm
        rw [ZkQ] at h
        simp only [Fin.val_mk] at h
        rcases h with h|h|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
      · rw [hpos i (by omega),hpos j (by omega)]
        apply e.map_rel_iff.mpr
        rw [pathGraph_adj]
        rw [ZkQ] at h
        simp only [Fin.val_mk]
        rcases h with h|h|⟨h,_,_⟩|⟨h,_,_⟩ <;> omega
  let K:=(ZkJ (n+1)).map E
  let I:=SimpleGraph.Iso.map E (ZkJ (n+1))
  have hKG : K≤ G:=by
    intro x y hxy
    obtain ⟨i,rfl⟩:=E.surjective x
    obtain ⟨j,rfl⟩:=E.surjective y
    exact hAdj i j (I.map_rel_iff.mp hxy)
  have hN : (Zcj K Finset.univ).card=(Zcj G Finset.univ).card:=by
    rw [ZfU I,ZkS,heq]
  have hEq : K=G:=by
    ext x y
    constructor
    · intro hh; exact hKG hh
    · intro ha
      by_contra hne
      have hh:=Zcl hKG (Finset.mem_univ x) (Finset.mem_univ y) ha hne
      rw [hN] at hh
      exact (lt_irrefl _) hh
  let J : ZkJ (n+1) ≃g G:={toEquiv:=E,map_rel_iff':=by intro i j; rw [←hEq]; exact I.map_rel_iff}
  exact ⟨J,hzero⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem ZfD (A : Finset V) (r u : ↥(A:Set V)) :
    ((Zge (G.induce (A:Set V)) Finset.univ r u).image (lift A)) =
      Zge G A r.val u.val:=by
  ext S
  rw [Finset.mem_image,Zhq]
  constructor
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨hr,hu⟩:=(Zhq _).mp hP
    have h₁ : lift A P∈Zlx G A r.val:=by
      rw [←ZfJ]
      exact Finset.mem_image.mpr ⟨P,hr,rfl⟩
    exact ⟨h₁,(Zhs u).mpr hu⟩
  · rintro ⟨hr,hu⟩
    rw [←ZfJ] at hr
    obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hr
    exact ⟨P,(Zhq _).mpr ⟨hP,(Zhs u).mp hu⟩,rfl⟩
theorem ZfB (A : Finset V) (r u : ↥(A:Set V)) :
    (Zge (G.induce (A:Set V)) Finset.univ r u).card=(Zge G A r.val u.val).card:=by
  rw [←ZfD G A r u,Finset.card_image_of_injOn (ZgF A).injOn]
theorem Zay.ZlH {A : Finset V} (hA : Zay G A) (ha : 2≤ A.card) {r : V} (hr : r∈A) :
    A.card*(A.card-1)+2≤ 2*(Zlx G A r).card:=by
  have he : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  have h:=((Znp G A).mp hA).ZlH (G.induce (A:Set V)) (by rwa [he]) ⟨r,hr⟩
  rwa [he,ZfG] at h
theorem Zay.Zgf {A : Finset V} (hA : Zay G A) (ha : 2≤ A.card) {r u : V} (hr : r∈A) (hu : u∈A) (hru : r≠u) :
    1+(A.card-1)^2/4≤(Zge G A r u).card:=by
  have he : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  have h:=((Znp G A).mp hA).Zgf (G.induce (A:Set V)) (by rwa [he]) (s:=⟨r,hr⟩) (u:=⟨u,hu⟩) (fun h=>hru (congrArg Subtype.val h))
  rwa [he,ZfB] at h
theorem ZcB {A : Finset V} {r : V} : Zcx G A {r}=Zlx G A r:=by
  ext S
  rw [Zho,Zhx,Zhn,Finset.singleton_subset_iff]
theorem ZcA {A : Finset V} {r u : V} : Zcx G A {r,u}=Zge G A r u:=by
  ext S
  rw [Zho,Zhq,Zhx,Zhn,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  tauto
set_option maxHeartbeats 2000000 in
theorem Zay.Zcy {A R : Finset V} (hA : Zay G A) (hR : R⊆A) :
    (A\R).card+1≤(Zcx G A R).card:=by
  let D:=A\R
  let F:=D.image fun x=>A.erase x
  have hD (x : V) (hx : x∈D) : x∈A ∧ x∉R:=Finset.mem_sdiff.mp hx
  have hInj : Set.InjOn (fun x : V=>A.erase x) (D:Set V):=by
    intro x hx y hy he
    by_contra hn
    have hm : x∈A.erase y:=Finset.mem_erase.mpr ⟨hn,(hD x hx).1⟩
    change A.erase x=A.erase y at he
    rw [←he] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  have hnot : A∉F:=by
    intro h
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
    have hm : x∈A.erase x:=he.symm ▸ (hD x hx).1
    exact (Finset.mem_erase.mp hm).1 rfl
  have hsubset : insert A F⊆Zcx G A R:=by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl|hS
    · obtain ⟨x⟩:=hA.1.nonempty
      exact (Zho G).mpr ⟨(Zhn G).mpr ⟨Finset.Subset.rfl,⟨x.val,x.property⟩,hA.1⟩,hR⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hS
      have hc:=hA.2 x (hD x hx).1
      obtain ⟨y⟩:=hc.nonempty
      exact (Zho G).mpr ⟨(Zhn G).mpr ⟨Finset.erase_subset _ _,⟨y.val,y.property⟩,hc⟩,
        fun z hz=>Finset.mem_erase.mpr ⟨fun he=>(hD x hx).2 (he ▸ hz),hR hz⟩⟩
  have h:=Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hnot] at h
  change (D.image (fun x=>A.erase x)).card+1≤ _ at h
  rwa [Finset.card_image_of_injOn hInj] at h
theorem Zay.Zni {B : Finset V} (hB : Zay G B) (hB2 : 2≤ B.card) (r : V) (hr : r∈B) :
    B.card*(B.card-1)+1≤(Zcj G B).card:=by
  have hcard : Fintype.card ↥(B:Set V)=B.card:=Fintype.card_coe B
  have h:=((Znp G B).mp hB).Zni (G.induce (B:Set V)) (by rwa [hcard]) ⟨r,hr⟩
  rwa [hcard,Zfv] at h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
set_option maxHeartbeats 1000000 in
theorem Zgj (G : SimpleGraph V) (A : Finset V) (r : V) :
    Zge G A r r=Zlx G A r:=by
  ext S
  rw [Zhq]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,(Zhx G).mp h |>.2⟩
set_option maxHeartbeats 1000000 in
theorem Zfn (G : SimpleGraph V) (r u : V) (H : SimpleGraph (Option W)) :
    (Zlx (ZeT G r H) Finset.univ (Sum.inl u)).card+(Zge G Finset.univ u r).card =
      (Zlx G Finset.univ u).card+(Zge G Finset.univ u r).card*(Zlx H Finset.univ none).card:=by
  let K:=ZeT G r H
  let A : Finset (V⊕W):=ZeW
  let B : Finset (V⊕W):=Zfd r
  have hA : (Zlx K A (Sum.inl u)).card=(Zlx G Finset.univ u).card:=by
    rw [←ZfG K A ⟨Sum.inl u,Zfb u⟩]
    exact ZfZ (ZeZ G r H) u
  have hB : (Zlx K B (Sum.inl r)).card=(Zlx H Finset.univ none).card:=by
    rw [←ZfG K B ⟨Sum.inl r,(Zfi r r).mpr rfl⟩]
    exact ZfZ (Zfg G r H) none
  by_cases hur : u=r
  · subst u
    rw [Zgj G]
    have hh:=(Zfp G r H).ZlD K
    rw [hA,hB] at hh
    change (Zlx (ZeT G r H) Finset.univ (Sum.inl r)).card = (Zlx G Finset.univ r).card*(Zlx H Finset.univ none).card at hh
    omega
  · have h:=(Zfp G r H).Ziq K (Zfb u) (fun he=>hur (Sum.inl.inj he))
    have hj : (Zge K A (Sum.inl u) (Sum.inl r)).card=(Zge G Finset.univ u r).card:=by
      rw [←ZfB K A ⟨Sum.inl u,Zfb u⟩ ⟨Sum.inl r,Zfb r⟩]
      exact ZfY (ZeZ G r H) u r
    rwa [hA,hB,hj] at h
theorem Zfo (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option W)) :
    (Zlx (ZeT G r H) Finset.univ (Sum.inl r)).card=
      (Zlx G Finset.univ r).card*(Zlx H Finset.univ none).card:=by
  have h:=Zfn G r r H
  rw [Zgj G] at h
  omega
set_option maxHeartbeats 1000000 in
theorem ZiS {n : ℕ} (hn : 0< n) :
    (Zge (pathGraph n) Finset.univ (⟨n-1,by omega⟩:Fin n) ⟨0,hn⟩).card=1:=by
  have he : Zge (pathGraph n) Finset.univ (⟨n-1,by omega⟩:Fin n) ⟨0,hn⟩={Finset.univ}:=by
    ext S
    rw [Zhq,Zhx,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_,hne,hc⟩,hr⟩,hs⟩
      apply Finset.eq_univ_of_forall
      intro x
      exact ZiW hc hs hr (by change 0≤ x.val; omega) (by change x.val≤ n-1; omega)
    · rintro rfl
      have hc : ((pathGraph n).induce ((Finset.univ:Finset (Fin n)):Set (Fin n))).Connected:=by
        rw [Finset.coe_univ]
        apply (SimpleGraph.induceUnivIso _).connected_iff.mpr
        have he : n=n-1+1:=by omega
        rw [he]; exact pathGraph_connected _
      exact ⟨⟨⟨Finset.subset_univ _,⟨⟨0,hn⟩,Finset.mem_univ _⟩,hc⟩,Finset.mem_univ _⟩,Finset.mem_univ _⟩
  rw [he,Finset.card_singleton]
set_option maxHeartbeats 1000000 in
def ZiJ (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv:={
    toFun:=fun i=>⟨n-1-i.val,by have h:=i.isLt; omega⟩
    invFun:=fun i=>⟨n-1-i.val,by have h:=i.isLt; omega⟩
    left_inv:=by intro i; apply Fin.ext; have h:=i.isLt; simp only [Fin.val_mk]; omega
    right_inv:=by intro i; apply Fin.ext; have h:=i.isLt; simp only [Fin.val_mk]; omega
  }
  map_rel_iff':=by
    intro i j
    rw [pathGraph_adj,pathGraph_adj]
    change (n-1-i.val+1=n-1-j.val ∨ n-1-j.val+1=n-1-i.val) ↔ _
    have hi:=i.isLt
    have hj:=j.isLt
    omega
theorem ZlS {n : ℕ} (hn : 0< n) :
    (Zlx (pathGraph n) Finset.univ (⟨n-1,by omega⟩:Fin n)).card=n:=by
  have h:=ZfZ (ZiJ n) (⟨0,hn⟩:Fin n)
  change (Zlx (pathGraph n) Finset.univ (⟨n-1-0,_⟩:Fin n)).card= _ at h
  rw [ZlQ n hn] at h
  exact h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
def Zew (a : ℕ) (u v : Option (Fin (a - 1))) : Prop :=
  if a ≤ 3 then (u = none ∧ v ≠ none) else
    (u = none ∧ ∃ k : Fin (a - 1), v = some k ∧ (k.val = 0 ∨ k.val = a - 2)) ∨
      ∃ k l : Fin (a - 1), u = some k ∧ v = some l ∧ l.val = k.val + 1
def Zen (a : ℕ) : SimpleGraph (Option (Fin (a-1))):=SimpleGraph.fromRel (Zew a)
def ZmC (W : Type*) : SimpleGraph (Option W) :=
  SimpleGraph.fromRel fun u v=>u=none ∧ v≠none
theorem ZmD (W : Type*) (x : W) : (ZmC W).Adj none (some x):=by simp [ZmC]
theorem ZmK (W : Type*) (x y : W) : ¬(ZmC W).Adj (some x) (some y):=by simp [ZmC]
variable {W : Type*} [Fintype W] [DecidableEq W]
set_option maxHeartbeats 2000000 in
theorem ZmL {S : Finset (Option W)} (hr : none∈S) :
    ((ZmC W).induce (S:Set (Option W))).Connected:=by
  let r : ↥(S:Set (Option W)):=⟨none,hr⟩
  have hreach (x : ↥(S:Set (Option W))) : ((ZmC W).induce (S:Set (Option W))).Reachable r x:=by
    rcases x with ⟨x,hx⟩
    rcases x with _|w
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G:=(ZmC W).induce (S:Set (Option W))) (u:=r) (v:=⟨some w,hx⟩) (ZmD W w)
  letI : Nonempty ↥(S:Set (Option W)):=⟨r⟩
  exact ⟨fun x y=>(hreach x).symm.trans (hreach y)⟩
theorem ZmH : (ZmC W).Connected:=by
  have h:=ZmL (W:=W) (S:=Finset.univ) (Finset.mem_univ _)
  rw [Finset.coe_univ] at h
  exact (SimpleGraph.induceUnivIso _).connected_iff.mp h
set_option maxHeartbeats 2000000 in
theorem ZmN :
    Zlx (ZmC W) Finset.univ none=
      (((Finset.univ:Finset (Option W)).erase none).powerset).image (insert none):=by
  ext S
  constructor
  · intro hS
    have hr:=(Zhx _).mp hS
    refine Finset.mem_image.mpr ⟨S.erase none,Finset.mem_powerset.mpr ?_,Finset.insert_erase hr.2⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,Finset.mem_univ _⟩
  · intro hS
    obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hS
    exact (Zhx _).mpr ⟨⟨Finset.subset_univ _,⟨none,Finset.mem_insert_self _ _⟩,ZmL (Finset.mem_insert_self _ _)⟩,Finset.mem_insert_self _ _⟩
set_option maxHeartbeats 2000000 in
theorem ZmM : (Zlx (ZmC W) Finset.univ none).card=2^(Fintype.card W):=by
  rw [ZmN,Finset.card_image_of_injOn,Finset.card_powerset,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  · simp
  · intro P hP Q hQ he
    have hnp : none∉P:=fun h=>(Finset.mem_erase.mp (Finset.mem_powerset.mp hP h)).1 rfl
    have hnq : none∉Q:=fun h=>(Finset.mem_erase.mp (Finset.mem_powerset.mp hQ h)).1 rfl
    have hh:=congrArg (fun S : Finset (Option W)=>S.erase none) he
    simpa [hnp,hnq] using hh
set_option maxHeartbeats 2000000 in
theorem ZmF :
    ZaY (ZmC W) Finset.univ none=
      ((Finset.univ:Finset (Option W)).erase none).image (fun x=>{x}):=by
  ext S
  constructor
  · intro hS
    obtain ⟨hS,hr⟩:=Finset.mem_filter.mp hS
    obtain ⟨_,hne,hc⟩:=(Zhn _).mp hS
    obtain ⟨x,hx⟩:=hne
    have hxn : x≠none:=fun h=>hr (h ▸ hx)
    have hEq : S={x}:=by
      apply Finset.eq_of_subset_of_card_le (s:=S) (t:={x}) ?_ (by simp; exact ⟨x,hx⟩)
      intro y hy
      apply Finset.mem_singleton.mpr
      by_contra hne
      let P : Set ↥(S:Set (Option W)):={z|z.val=x}
      have hP : P.Nonempty:=⟨⟨x,hx⟩,rfl⟩
      have hPc : Pᶜ.Nonempty:=⟨⟨y,hy⟩,hne⟩
      obtain ⟨a,ha,b,hb,hadj⟩:=Zcq ((ZmC W).induce (S:Set (Option W))) hc P hP hPc
      have han : a.val≠none:=fun he=>hr (he ▸ a.property)
      have hbn : b.val≠none:=fun he=>hr (he ▸ b.property)
      change (ZmC W).Adj a.val b.val at hadj
      simp [ZmC,han,hbn] at hadj
    exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hxn,Finset.mem_univ _⟩,hEq.symm⟩
  · intro hS
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hS
    refine Finset.mem_filter.mpr ⟨(Zhn _).mpr ⟨Finset.subset_univ _,Finset.singleton_nonempty _,?_⟩,?_⟩
    · rw [Finset.coe_singleton]; exact Zmf _ _
    · simpa using (Finset.mem_erase.mp hx).1.symm
theorem ZmE : (ZaY (ZmC W) Finset.univ none).card=Fintype.card W:=by
  rw [ZmF,Finset.card_image_of_injOn,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  · simp
  · intro x hx y hy he; exact Finset.singleton_injective he
theorem ZmI : ((ZcR (ZmC W) Finset.univ).erase none).card=0:=by
  apply Finset.card_eq_zero.mpr
  ext x
  simp only [Finset.mem_erase,ZcR,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_and]
  intro h
  exact fun hn=>hn (ZmL (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩))
theorem ZeG {a : ℕ} (ha : a≤ 3) : Zen a=ZmC (Fin (a-1)):=by
  unfold Zen ZmC
  congr 1
  funext u v
  simp [Zew,ha]
def Zem (a : ℕ) (ha : 0< a) : Option (Fin (a-1))→Fin a
  | none => ⟨0,ha⟩
  | some x => ⟨x.val+1,by have h:=x.isLt; omega⟩
set_option maxHeartbeats 2000000 in
def Zel (a : ℕ) (ha : 0< a) : Option (Fin (a-1))≃Fin a :=
  Equiv.ofBijective (Zem a ha) ⟨by
    intro x y h
    rcases x with _|x <;> rcases y with _|y
    · rfl
    · have hh:=congrArg Fin.val h; simp [Zem] at hh
    · have hh:=congrArg Fin.val h; simp [Zem] at hh
    · have hh:=congrArg Fin.val h
      change x.val+1=y.val+1 at hh
      exact congrArg some (Fin.ext (by omega)),by
    intro i
    by_cases hi : i.val=0
    · exact ⟨none,Fin.ext hi.symm⟩
    · refine ⟨some ⟨i.val-1,by have h:=i.isLt; omega⟩,Fin.ext ?_⟩
      change i.val-1+1=i.val; omega⟩
set_option maxHeartbeats 2000000 in
def Zey (a : ℕ) (ha : 4≤ a) : Zen a ≃g ZkJ a where
  toEquiv:=Zel a (by omega)
  map_rel_iff':=by
    intro u v
    rcases u with _|u <;> rcases v with _|v
    · change (ZkJ a).Adj ⟨0,_⟩ ⟨0,_⟩ ↔ _
      simp
    · change (ZkJ a).Adj ⟨0,_⟩ ⟨v.val+1,_⟩ ↔ _
      rw [ZkQ]
      simp [Zen,Zew,show ¬a≤ 3 by omega]
      constructor <;> intro h <;> omega
    · change (ZkJ a).Adj ⟨u.val+1,_⟩ ⟨0,_⟩ ↔ _
      rw [ZkQ]
      simp [Zen,Zew,show ¬a≤ 3 by omega]
      constructor <;> intro h <;> omega
    · change (ZkJ a).Adj ⟨u.val+1,_⟩ ⟨v.val+1,_⟩ ↔ _
      rw [ZkQ]
      simp [Zen,Zew,show ¬a≤ 3 by omega]
      have hn : u.val+1=v.val ∨ v.val+1=u.val → u≠v:=by
        intro h he
        subst v; omega
      constructor
      · intro h
        have hh : u.val+1=v.val ∨ v.val+1=u.val:=by omega
        exact ⟨hn hh,by omega⟩
      · rintro ⟨_,h⟩
        omega
set_option maxHeartbeats 2000000 in
theorem Zlf (n : ℕ) (hn : 1≤ n) : Zax (ZkJ (n+1)):=by
  refine ⟨ZkT (by omega),fun v=>?_⟩
  have he : (((Finset.univ:Finset (Fin (n+1))).erase v):Set (Fin (n+1)))={v}ᶜ:=by ext x; simp
  rw [←he]
  by_cases hv : v.val=0
  · have hV : v=(⟨0,by omega⟩:Fin (n+1)):=Fin.ext hv
    rw [hV]
    have hp : (pathGraph n).Connected:=by
      have he : n=n-1+1:=by omega
      rw [he]; exact pathGraph_connected _
    exact (ZkP n).connected_iff.mp hp
  · let p : Σ _ : ℕ, ℕ:=⟨v.val-1,n-v.val⟩
    have hp : p∈tri ((n+1)-1):=Zhy.mpr (by dsimp [p]; have hvn:=v.isLt; omega)
    have hh : ZkE (n+1) p=Finset.univ.erase v:=by
      ext x
      rw [Zhw,Finset.mem_erase]
      simp only [Finset.mem_univ,and_true]
      dsimp [p]
      have hx:=x.isLt
      have hvn:=v.isLt
      constructor
      · intro h he; subst x; omega
      · intro h
        have h' : x.val≠v.val:=fun he=>h (Fin.ext he)
        omega
    rw [←hh]
    exact ZkF hp
theorem ZeC {a : ℕ} (ha : 1≤ a) : (Zen a).Connected:=by
  by_cases hs : a≤ 3
  · rw [ZeG hs]; exact ZmH
  · exact (Zey a (by omega)).connected_iff.mpr (ZkT (by omega))
set_option maxHeartbeats 2000000 in
theorem ZeE {a : ℕ} (ha : 1≤ a) :
    2*(Zlx (Zen a) Finset.univ none).card=a*(a-1)+2:=by
  by_cases hs : a≤ 3
  · rw [ZeG hs,ZmM]
    simp only [Fintype.card_fin]
    interval_cases a <;> decide
  · have h:=ZfZ (Zey a (by omega)) none
    change (Zlx (ZkJ a) Finset.univ ⟨0,by omega⟩).card=(Zlx (Zen a) Finset.univ none).card at h
    rw [←h]; exact Zlc (by omega)
set_option maxHeartbeats 2000000 in
theorem ZeA {a : ℕ} (ha : 1≤ a) :
    2*(ZaY (Zen a) Finset.univ none).card=a*(a-1)-2*(if a=3 then 1 else 0):=by
  by_cases hs : a≤ 3
  · rw [ZeG hs,ZmE]
    simp only [Fintype.card_fin]
    interval_cases a <;> decide
  · have h:=ZfT (Zey a (by omega)) none
    change (ZaY (ZkJ a) Finset.univ ⟨0,by omega⟩).card=(ZaY (Zen a) Finset.univ none).card at h
    rw [←h,if_neg (by omega),mul_zero,Nat.sub_zero]
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    simpa [Nat.mul_comm] using ZkR n
set_option maxHeartbeats 2000000 in
theorem ZeD {a : ℕ} (ha : 1≤ a) :
    ((ZcR (Zen a) Finset.univ).erase none).card=0:=by
  by_cases hs : a≤ 3
  · rw [ZeG hs,ZmI]
  · have h:=ZfX (Zey a (by omega)) none
    change ((ZcR (ZkJ a) Finset.univ).erase ⟨0,by omega⟩).card=((ZcR (Zen a) Finset.univ).erase none).card at h
    rw [←h]
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    have hc:=Zlf n (by omega)
    have he : ZcR (ZkJ (n+1)) Finset.univ=∅:=by
      ext x
      have hh : (((Finset.univ:Finset (Fin (n+1))).erase x):Set (Fin (n+1)))={x}ᶜ:=by ext y; simp
      simp only [ZcR,Finset.mem_filter,Finset.mem_univ,true_and,hh,Finset.notMem_empty,iff_false,not_not]
      rw [hh]
      exact hc.2 x
    simp [he]
end
end CutGraph
namespace CutArithmetic
noncomputable section
open BigOperators
variable {α : Type}
def sm (l : List α) (f : α → ℝ) : ℝ:=(l.map f).sum
def ps (l : List α) (f : α → α → ℝ) : ℝ :=
  match l with
  | [] => 0
  | x :: xs => sm xs (f x) + ps xs f
def qs (l : List α) (f : α → α → α → ℝ) : ℝ :=
  match l with
  | [] => 0
  | x :: xs => ps xs (f x) + qs xs f
@[simp] theorem sm_nil (f : α → ℝ) : sm [] f = 0:=rfl
@[simp] theorem Zmi (x : α) (l : List α) (f : α → ℝ) :
    sm (x::l) f = f x + sm l f:=rfl
@[simp] theorem ps_nil (f : α → α → ℝ) : ps [] f = 0:=rfl
@[simp] theorem ZjE (x : α) (l : List α) (f : α → α → ℝ) :
    ps (x::l) f = sm l (f x) + ps l f:=rfl
@[simp] theorem qs_nil (f : α → α → α → ℝ) : qs [] f = 0:=rfl
@[simp] theorem ZjP (x : α) (l : List α) (f : α → α → α → ℝ) :
    qs (x::l) f = ps l (f x) + qs l f:=rfl
theorem Zmh (l : List α) {f g : α → ℝ}
    (h : ∀ x ∈ l, f x = g x) : sm l f = sm l g:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [Zmi]
    rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]
theorem Zmm (l : List α) {f g : α → ℝ}
    (h : ∀ x ∈ l, f x ≤ g x) : sm l f ≤ sm l g:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [Zmi]
    exact add_le_add (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))
set_option maxHeartbeats 1000000 in
theorem ZjG (l : List α) {f g : α → α → ℝ}
    (h : ∀ x ∈ l, ∀ y ∈ l, f x y ≤ g x y) : ps l f ≤ ps l g:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [ZjE]
    apply add_le_add
    · apply Zmm
      intro y hy
      exact h x (by simp) y (by simp [hy])
    · exact ih (by intro u hu v hv; exact h u (by simp [hu]) v (by simp [hv]))
set_option maxHeartbeats 1000000 in
theorem ZjR (l : List α) {f g : α → α → α → ℝ}
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, f x y z ≤ g x y z) :
    qs l f ≤ qs l g:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [ZjP]
    apply add_le_add
    · apply ZjG
      intro y hy z hz
      exact h x (by simp) y (by simp [hy]) z (by simp [hz])
    · exact ih (by intro u hu v hv w hw; exact h u (by simp [hu]) v (by simp [hv]) w (by simp [hw]))
@[simp] theorem Zmr (l : List α) : sm l (fun _ => 0) = 0:=by
  induction l <;> simp [*]
theorem Zmp (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sm l f:=by
  rw [← Zmr l]
  exact Zmm l h
@[simp] theorem ZjM (l : List α) : ps l (fun _ _ => 0) = 0:=by
  induction l <;> simp [*]
@[simp] theorem ZjW (l : List α) : qs l (fun _ _ _ => 0) = 0:=by
  induction l <;> simp [*]
theorem ZjL (l : List α) (f : α → α → ℝ)
    (h : ∀ x ∈ l, ∀ y ∈ l, 0 ≤ f x y) : 0 ≤ ps l f:=by
  rw [← ZjM l]; exact ZjG l h
theorem ZjV (l : List α) (f : α → α → α → ℝ)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, 0 ≤ f x y z) : 0 ≤ qs l f:=by
  rw [← ZjW l]; exact ZjR l h
@[simp] theorem Zmj (l : List α) (a : ℝ) : sm l (fun _ => a) = (l.length : ℝ)*a:=by
  induction l <;> simp [*, Nat.cast_succ] <;> ring
@[simp] theorem sm_add (l : List α) (f g : α → ℝ) :
    sm l (fun x => f x+g x) = sm l f+sm l g:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem sm_sub (l : List α) (f g : α → ℝ) :
    sm l (fun x => f x-g x) = sm l f-sm l g:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem Zmn (l : List α) (a : ℝ) (f : α → ℝ) :
    sm l (fun x => a*f x) = a*sm l f:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem Zmo (l : List α) (a : ℝ) (f : α → ℝ) :
    sm l (fun x => f x*a) = sm l f*a:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem sm_neg (l : List α) (f : α → ℝ) :
    sm l (fun x => -f x) = -sm l f:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem ps_add (l : List α) (f g : α → α → ℝ) :
    ps l (fun x y => f x y+g x y) = ps l f+ps l g:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem ZjI (l : List α) (a : ℝ) (f : α → α → ℝ) :
    ps l (fun x y => a*f x y) = a*ps l f:=by
  induction l <;> simp [*] <;> ring
@[simp] theorem ZjK (l : List α) (a : ℝ) (f : α → α → ℝ) :
    ps l (fun x y => f x y*a) = ps l f*a:=by
  induction l <;> simp [*] <;> ring
def pprod (l : List α) (f : α → ℝ) : ℝ:=ps l (fun x y => f x*f y)
def qprod (l : List α) (f : α → ℝ) : ℝ:=qs l (fun x y z => f x*f y*f z)
@[simp] theorem Zjl (f : α → ℝ) : pprod [] f = 0:=rfl
@[simp] theorem Zjk (l : List α) (x : α) (f : α → ℝ) :
    pprod (x::l) f = f x*sm l f+pprod l f:=by
  simp [pprod]
@[simp] theorem ZjO (f : α → ℝ) : qprod [] f = 0:=rfl
@[simp] theorem ZjN (l : List α) (x : α) (f : α → ℝ) :
    qprod (x::l) f = f x*pprod l f+qprod l f:=by
  unfold qprod
  simp only [ZjP]
  rw [show (fun y z => f x*f y*f z) = (fun y z => f x*(f y*f z)) by funext y z; ring, ZjI]
  rfl
theorem Zjm (l : List α) (f : α → ℝ) :
    2*pprod l f = (sm l f)^2-sm l (fun x => (f x)^2):=by
  induction l with
  | nil => simp
  | cons x l ih => simp only [Zjk, Zmi]; nlinarith
theorem ZmV (l : List α) (f : α → ℝ) :
    ps l (fun x y => f x+f y) = ((l.length:ℝ)-1)*sm l f:=by
  induction l with
  | nil => simp
  | cons x l ih => simp only [ZjE, sm_add, Zmj, ih, List.length_cons, Nat.cast_succ, Zmi]; ring
theorem ZnR (l : List α) (d u : α → ℝ) :
    ps l (fun x y => d x*u y+d y*u x) =
      sm l d*sm l u-sm l (fun x => d x*u x):=by
  induction l with
  | nil => simp
  | cons x l ih => simp only [ZjE, sm_add, Zmn, Zmo, ih, Zmi]; ring
@[simp] theorem ps_sub (l : List α) (f g : α → α → ℝ) :
    ps l (fun x y => f x y-g x y) = ps l f-ps l g:=by
  induction l <;> simp [*] <;> ring
set_option maxHeartbeats 1000000 in
theorem ZnT (l : List α) (d u : α → ℝ) :
    qs l (fun x y z => d x*u y*u z+d y*u x*u z+d z*u x*u y) =
    sm l d*pprod l u-sm l u*sm l (fun x => d x*u x)+sm l (fun x => d x*(u x)^2):=by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [ZjP, ih, Zmi, Zjk]
    rw [show (fun y z => d x*u y*u z+d y*u x*u z+d z*u x*u y) =
          (fun y z => d x*(u y*u z)+u x*(d y*u z+d z*u y)) by funext y z; ring]
    rw [ps_add, ZjI, ZjI, ZnR]
    unfold pprod
    ring
set_option maxHeartbeats 1000000 in
theorem ZnS (l : List α) (d u : α → ℝ) :
    ps l (fun x y => (d x+d y)*(u x+u y-1)*(u x+u y-2)) =
    ((l.length:ℝ)-1)*sm l (fun x => d x*((u x-1)*(u x-2))) +
    (sm l d*sm l (fun x => (u x-1)*(u x-2))-
      sm l (fun x => d x*((u x-1)*(u x-2))))+
    2*(sm l (fun x => d x*u x)*sm l u-sm l (fun x => (d x*u x)*u x))-
    2*(((l.length:ℝ)-1)*sm l d):=by
  let f:=fun x => (u x-1)*(u x-2)
  have he : (fun x y => (d x+d y)*(u x+u y-1)*(u x+u y-2)) =
      (fun x y => (d x*f x+d y*f y)+(d x*f y+d y*f x)+
        2*((d x*u x)*u y+(d y*u y)*u x)-2*(d x+d y)):=by
    funext x y; dsimp [f]; ring
  rw [he]
  rw [ps_sub, ps_add, ps_add, ZjI, ZjI]
  rw [ZmV l (fun x => d x*f x), ZnR l d f, ZnR l (fun x => d x*u x) u, ZmV l d]
set_option maxHeartbeats 1000000 in
theorem ZnO (l : List α) (d u : α → ℝ) :
    sm l d*(sm l u-1)*(sm l u-2) =
      ps l (fun x y => (d x+d y)*(u x+u y-1)*(u x+u y-2))+
      2*qs l (fun x y z => d x*u y*u z+d y*u x*u z+d z*u x*u y)-
      ((l.length:ℝ)-2)*sm l (fun x => d x*((u x-1)*(u x-2))):=by
  rw [ZnS, ZnT]
  have hq : sm l (fun x => (u x-1)*(u x-2)) =
      sm l (fun x => (u x)^2)-3*sm l u+2*(l.length:ℝ):=by
    rw [show (fun x => (u x-1)*(u x-2)) = (fun x => (u x)^2-3*u x+2) by funext x; ring]
    simp only [sm_add, sm_sub, Zmn, Zmj]
    ring
  rw [hq]
  rw [show (fun x => (d x*u x)*u x) = (fun x => d x*(u x)^2) by funext x; ring]
  have h:=Zjm l u
  nlinarith [congrArg (fun z : ℝ => sm l d*z) h]
theorem sm_T (l : List α) (u : α → ℝ) :
    T (sm l u) = sm l (fun x => T (u x))+pprod l u:=by
  induction l with
  | nil => simp [T]
  | cons x l ih => simp only [Zmi, Zjk]; unfold T at *; nlinarith
theorem ZnB (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, 1 ≤ f x) :
    ((l.length:ℝ)-1)*sm l f ≤ 2*pprod l f:=by
  rw [← ZmV l f, pprod, ← ZjI]
  apply ZjG
  intro x hx y hy
  have h1:=mul_nonneg (sub_nonneg.mpr (hf x hx)) (sub_nonneg.mpr (hf y hy))
  nlinarith [hf x hx, hf y hy]
structure Branch where
  u : ℕ
  d : ℕ
def Branch.uR (b : Branch) : ℝ:=b.u
def Branch.dR (b : Branch) : ℝ:=b.d
def Branch.y (b : Branch) : ℝ:=b.dR+T b.uR-1
set_option maxHeartbeats 1000000 in
theorem ZbH (b : Branch) (hu : 1 ≤ b.u) (hd : 1 ≤ b.d) :
    1 ≤ b.uR ∧ 1 ≤ b.dR ∧ b.uR ≤ T b.uR ∧ T b.uR ≤ b.y ∧ b.dR ≤ b.y:=by
  have huR : 1 ≤ b.uR:=by unfold Branch.uR; exact_mod_cast hu
  have hdR : 1 ≤ b.dR:=by unfold Branch.dR; exact_mod_cast hd
  have ht : b.uR ≤ T b.uR:=by
    unfold T
    nlinarith [mul_nonneg (show 0 ≤ b.uR by linarith) (sub_nonneg.mpr huR)]
  refine ⟨huR,hdR,ht,?_,?_⟩ <;> dsimp [Branch.y] <;> linarith
set_option maxHeartbeats 1000000 in
theorem ZbI (a b : Branch) (H : ℝ)
    (ha : 1 ≤ a.u ∧ 1 ≤ a.d ∧ a.y+1 ≤ H)
    (hb : 1 ≤ b.u ∧ 1 ≤ b.d ∧ b.y+1 ≤ H) :
    (a.dR+b.dR)*(a.uR+b.uR-1)*(a.uR+b.uR-2) ≤ H*a.y*b.y:=by
  have haT:=(ZbH a ha.1 ha.2.1).2.2.2.1
  have hbT:=(ZbH b hb.1 hb.2.1).2.2.2.1
  by_cases h : b.y ≤ a.y
  · have hh:=Zit a.u b.u a.y b.y H ha.1 hb.1 h haT hbT ha.2.2
    change (a.y+b.y+2-T a.uR-T b.uR)*(a.uR+b.uR-1)*(a.uR+b.uR-2) ≤ _ at hh
    rw [show a.y+b.y+2-T a.uR-T b.uR = a.dR+b.dR by unfold Branch.y; ring] at hh
    exact hh
  · have hh:=Zit b.u a.u b.y a.y H hb.1 ha.1 (le_of_not_ge h) hbT haT hb.2.2
    change (b.y+a.y+2-T b.uR-T a.uR)*(b.uR+a.uR-1)*(b.uR+a.uR-2) ≤ _ at hh
    rw [show b.y+a.y+2-T b.uR-T a.uR = b.dR+a.dR by unfold Branch.y; ring] at hh
    convert hh using 1 <;> ring
def Good (H : ℝ) (l : List Branch) : Prop:=∀ b ∈ l, 1 ≤ b.u ∧ 1 ≤ b.d ∧ b.y+1 ≤ H
theorem good_y (l : List Branch) (H : ℝ) (h : Good H l) :
    ∀ b ∈ l, 1 ≤ b.y:=by
  intro b hb
  have h':=h b hb
  have h'':=ZbH b h'.1 h'.2.1
  linarith [h''.1,h''.2.2.1,h''.2.2.2.1]
set_option maxHeartbeats 1000000 in
theorem ZeM (l : List Branch) (H : ℝ) (h : Good H l) :
    (l.length:ℝ) ≤ sm l Branch.uR ∧ sm l Branch.uR ≤ sm l Branch.y ∧
      (l.length:ℝ) ≤ sm l Branch.dR ∧ sm l Branch.dR ≤ sm l Branch.y:=by
  have hu : ∀ b ∈ l, 1 ≤ b.uR:=by
    intro b hb
    exact (ZbH b (h b hb).1 (h b hb).2.1).1
  have hd : ∀ b ∈ l, 1 ≤ b.dR:=by
    intro b hb
    exact (ZbH b (h b hb).1 (h b hb).2.1).2.1
  have huy : ∀ b ∈ l, b.uR ≤ b.y:=by
    intro b hb
    have h':=ZbH b (h b hb).1 (h b hb).2.1
    exact le_trans h'.2.2.1 h'.2.2.2.1
  have hdy : ∀ b ∈ l, b.dR ≤ b.y:=by
    intro b hb
    exact (ZbH b (h b hb).1 (h b hb).2.1).2.2.2.2
  refine ⟨?_,Zmm l huy,?_,Zmm l hdy⟩
  · simpa using (Zmm l hu)
  · simpa using (Zmm l hd)
set_option maxHeartbeats 1000000 in
theorem ZeL (l : List Branch) (H : ℝ) (h : Good H l) :
    ps l (fun a b => (a.dR+b.dR)*(a.uR+b.uR-1)*(a.uR+b.uR-2)) ≤
      H*pprod l Branch.y:=by
  rw [pprod, ← ZjI]
  apply ZjG
  intro x hx y hy
  have hp:=ZbI x y H (h x hx) (h y hy)
  simpa only [mul_assoc] using hp
@[simp] theorem ZjT (l : List α) (a : ℝ) (f : α → α → α → ℝ) :
    qs l (fun x y z => a*f x y z) = a*qs l f:=by
  induction l <;> simp [*] <;> ring
theorem ZhI {a b c x y z : ℝ} (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z)
    (h0b : 0 ≤ b) (h0c : 0 ≤ c) (h0x : 0 ≤ x) (h0y : 0 ≤ y) :
    a*b*c ≤ x*y*z:=by
  exact mul_le_mul (mul_le_mul ha hb h0b h0x) hc h0c (mul_nonneg h0x h0y)
set_option maxHeartbeats 1000000 in
theorem ZeN (l : List Branch) (H : ℝ) (h : Good H l) :
    qs l (fun a b c => a.dR*b.uR*c.uR+b.dR*a.uR*c.uR+c.dR*a.uR*b.uR) ≤
      3*qprod l Branch.y:=by
  have hn (b : Branch) (hb : b ∈ l):=ZbH b (h b hb).1 (h b hb).2.1
  have hy:=good_y l H h
  have hu (b : Branch) (hb : b ∈ l):=le_trans (hn b hb).2.2.1 (hn b hb).2.2.2.1
  have hd (b : Branch) (hb : b ∈ l):=(hn b hb).2.2.2.2
  have hu0 (b : Branch) (hb : b ∈ l) : 0 ≤ b.uR:=by linarith [(hn b hb).1]
  have hd0 (b : Branch) (hb : b ∈ l) : 0 ≤ b.dR:=by linarith [(hn b hb).2.1]
  have hy0 (b : Branch) (hb : b ∈ l) : 0 ≤ b.y:=by linarith [hy b hb]
  have hq : 3*qprod l Branch.y = qs l (fun a b c => 3*(a.y*b.y*c.y)):=by
    unfold qprod
    rw [ZjT]
  rw [hq]
  apply ZjR
  intro a ha b hb c hc
  have h1 : a.dR*b.uR*c.uR ≤ a.y*b.y*c.y:=ZhI (hd a ha) (hu b hb) (hu c hc) (hu0 b hb) (hu0 c hc) (hy0 a ha) (hy0 b hb)
  have h2 : b.dR*a.uR*c.uR ≤ b.y*a.y*c.y:=ZhI (hd b hb) (hu a ha) (hu c hc) (hu0 a ha) (hu0 c hc) (hy0 b hb) (hy0 a ha)
  have h3 : c.dR*a.uR*b.uR ≤ c.y*a.y*b.y:=ZhI (hd c hc) (hu a ha) (hu b hb) (hu0 a ha) (hu0 b hb) (hy0 c hc) (hy0 a ha)
  linarith [show b.y*a.y*c.y = a.y*b.y*c.y by ring, show c.y*a.y*b.y = a.y*b.y*c.y by ring]
def Q (k : ℕ) : ℕ:=1+(k-1)^2/4
def E0 (l : List Branch) : ℝ :=
  X l.length+((Q (l.length+1):ℝ)-1)*sm l Branch.y+
    ((l.length:ℝ)-1)*pprod l Branch.y-pprod l Branch.uR+
    ((l.length:ℝ)-2)*qprod l Branch.y
def F (r e : ℝ) : ℝ:=(e-1)*r+X (e-1)
theorem ZhN (u : ℕ) (h : 1 ≤ u) :
    0 ≤ ((u:ℝ)-1)*((u:ℝ)-2):=by
  by_cases hu : u = 1
  · simp [hu]
  · have hh : 2 ≤ u:=by omega
    have hr : (2:ℝ) ≤ u:=by exact_mod_cast hh
    exact mul_nonneg (by linarith) (by linarith)
set_option maxHeartbeats 1000000 in
theorem ZeQ (l : List Branch) (H : ℝ) (h : Good H l)
    (hm : 2 ≤ l.length) :
    sm l Branch.dR*(sm l Branch.uR-1)*(sm l Branch.uR-2) ≤
    ps l (fun a b => (a.dR+b.dR)*(a.uR+b.uR-1)*(a.uR+b.uR-2))+
      2*qs l (fun a b c => a.dR*b.uR*c.uR+b.dR*a.uR*c.uR+c.dR*a.uR*b.uR):=by
  rw [← sub_nonneg]
  have hi:=ZnO l Branch.dR Branch.uR
  have hc : 0 ≤ (l.length:ℝ)-2:=by
    have hh : (2:ℝ) ≤ l.length:=by exact_mod_cast hm
    linarith
  have hsm : 0 ≤ sm l (fun x => x.dR*((x.uR-1)*(x.uR-2))):=by
    apply Zmp
    intro x hx
    have h':=h x hx
    exact mul_nonneg (by linarith [(ZbH x h'.1 h'.2.1).2.1])
      (ZhN x.u h'.1)
  linarith [mul_nonneg hc hsm]
set_option maxHeartbeats 1000000 in
theorem ZeJ (l : List Branch) (H : ℝ) (h : Good H l)
    (hm : 3 ≤ l.length) :
    ((l.length:ℝ)-2)*(pprod l Branch.y+qprod l Branch.y) ≤ E0 l-sm l Branch.dR:=by
  have hs:=ZeM l H h
  have hy:=good_y l H h
  have hu : ∀ b ∈ l, b.uR ≤ b.y:=by
    intro b hb
    have h':=ZbH b (h b hb).1 (h b hb).2.1
    exact le_trans h'.2.2.1 h'.2.2.2.1
  have hu0 : ∀ b ∈ l, 0 ≤ b.uR:=by
    intro b hb
    linarith [(ZbH b (h b hb).1 (h b hb).2.1).1]
  have hy0 : ∀ b ∈ l, 0 ≤ b.y:=by intro b hb; linarith [hy b hb]
  have hp : pprod l Branch.uR ≤ pprod l Branch.y:=by
    unfold pprod
    apply ZjG
    intro x hx y hy'
    exact mul_le_mul (hu x hx) (hu y hy') (hu0 y hy') (hy0 x hx)
  have hQ : (2:ℝ) ≤ Q (l.length+1):=by
    have hn : 2 ≤ Q (l.length+1):=by
      unfold Q
      have hs : 4 ≤ (l.length+1-1)^2:=by
        have h : 2 ≤ l.length+1-1:=by omega
        nlinarith
      omega
    exact_mod_cast hn
  have hX : 0 ≤ X (l.length : ℝ):=by
    unfold X
    have hh : (1:ℝ) ≤ l.length:=by exact_mod_cast (show 1 ≤ l.length by omega)
    positivity
  have hySum : 0 ≤ sm l Branch.y:=by linarith [hs.1,hs.2.1]
  have hprod:=mul_nonneg (show 0 ≤ (Q (l.length+1):ℝ)-2 by linarith) hySum
  unfold E0
  nlinarith
set_option maxHeartbeats 1000000 in
theorem ZgP {α : Type} (l : List α) (h : l.length = 2) :
    ∃ a b, l = [a,b]:=by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => exact ⟨a,b,rfl⟩
      | cons c l => simp at h
set_option maxHeartbeats 1000000 in
theorem ZgO {α : Type} (l : List α) (h : l.length = 3) :
    ∃ a b c, l = [a,b,c]:=by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d l => simp at h
set_option maxHeartbeats 1000000 in
theorem Zah (l : List Branch) (H : ℝ) (h : Good H l)
    (hm : l.length = 2) :
    sm l Branch.dR*(sm l Branch.uR-1)*(sm l Branch.uR-2) ≤ H*(E0 l-sm l Branch.dR):=by
  obtain ⟨a,b,rfl⟩:=ZgP l hm
  have ha:=h a (by simp)
  have hb:=h b (by simp)
  have hh:=ZbI a b H ha hb
  have ha':=ZbH a ha.1 ha.2.1
  have hb':=ZbH b hb.1 hb.2.1
  have hH : 0 ≤ H:=by linarith [ha.2.2,ha'.1,ha'.2.2.1,ha'.2.2.2.1]
  have Hdiff : 0 ≤ T a.uR+T b.uR-a.uR*b.uR-1:=by
    unfold T
    nlinarith [sq_nonneg (a.uR-b.uR),ha'.1,hb'.1]
  have he : E0 [a,b]-sm [a,b] Branch.dR = a.y*b.y+(T a.uR+T b.uR-a.uR*b.uR-1):=by
    simp [E0,Q,X]
    unfold Branch.y
    ring
  calc
    _ ≤ H*a.y*b.y:=by simpa using hh
    _ ≤ H*(E0 [a,b]-sm [a,b] Branch.dR):=by
      rw [he]
      nlinarith [mul_nonneg hH Hdiff]
theorem ZeK (l : List Branch) (H : ℝ) (h : Good H l) :
    0 ≤ pprod l Branch.y ∧ 0 ≤ qprod l Branch.y:=by
  have hy (a : Branch) (ha : a ∈ l) : 0 ≤ a.y:=by linarith [good_y l H h a ha]
  unfold pprod qprod
  exact ⟨ZjL l _ (by intro a ha b hb; exact mul_nonneg (hy a ha) (hy b hb)),
    ZjV l _ (by intro a ha b hb c hc; exact mul_nonneg (mul_nonneg (hy a ha) (hy b hb)) (hy c hc))⟩
theorem ZeP (a : Branch) (H : ℝ) (hH : H ≤ 5)
    (ha : 1 ≤ a.u ∧ 1 ≤ a.d ∧ a.y+1 ≤ H) : a.u ≤ 2:=by
  have ha':=ZbH a ha.1 ha.2.1
  by_contra! hu
  have hru : (3:ℝ) ≤ a.uR:=by unfold Branch.uR; exact_mod_cast hu
  unfold T at ha'
  nlinarith [mul_nonneg (sub_nonneg.mpr hru) (show 0 ≤ a.uR+4 by linarith)]
set_option maxHeartbeats 1000000 in
theorem Zms (a b c : Branch) (H : ℝ) (hH : H ≤ 5)
    (ha : 1 ≤ a.u ∧ 1 ≤ a.d ∧ a.y+1 ≤ H)
    (hb : 1 ≤ b.u ∧ 1 ≤ b.d ∧ b.y+1 ≤ H)
    (hc : 1 ≤ c.u ∧ 1 ≤ c.d ∧ c.y+1 ≤ H)
    (hu : a.u = 2) :
    2*(a.dR*b.uR*c.uR+b.dR*a.uR*c.uR+c.dR*a.uR*b.uR) ≤ H*(a.y*b.y*c.y):=by
  have ha':=ZbH a ha.1 ha.2.1
  have hb':=ZbH b hb.1 hb.2.1
  have hc':=ZbH c hc.1 hc.2.1
  have hau : a.uR = 2:=by simp [Branch.uR,hu]
  have hay : a.y = a.dR+2:=by unfold Branch.y; rw [hau]; norm_num [T]; ring
  have ha3 : 3 ≤ a.y:=by linarith [ha'.2.1]
  have hHA : 4 ≤ H:=by linarith [ha.2.2]
  have haD : a.dR ≤ a.y/2:=by linarith [ha.2.2]
  have haU : a.uR ≤ (2/3)*a.y:=by linarith
  have hbU:=le_trans hb'.2.2.1 hb'.2.2.2.1
  have hcU:=le_trans hc'.2.2.1 hc'.2.2.2.1
  have hbD:=hb'.2.2.2.2
  have hcD:=hc'.2.2.2.2
  have ha0 : 0 ≤ a.y:=by linarith
  have hb0 : 0 ≤ b.y:=by linarith [hb'.1,hbU]
  have hc0 : 0 ≤ c.y:=by linarith [hc'.1,hcU]
  have h1:=ZhI haD hbU hcU (by linarith [hb'.1]) (by linarith [hc'.1]) (by positivity) hb0
  have h2:=ZhI hbD haU hcU (by linarith [ha'.1]) (by linarith [hc'.1]) hb0 (by positivity)
  have h3:=ZhI hcD haU hbU (by linarith [ha'.1]) (by linarith [hb'.1]) hc0 (by positivity)
  have hprod:=mul_nonneg (mul_nonneg ha0 hb0) hc0
  nlinarith [mul_nonneg (show 0 ≤ H-4 by linarith) hprod]
set_option maxHeartbeats 1000000 in
theorem Zag (l : List Branch) (H : ℕ) (h : Good (H:ℝ) l)
    (hm : 3 ≤ l.length) (hH : 2 ≤ H) :
    sm l Branch.dR*(sm l Branch.uR-1)*(sm l Branch.uR-2) ≤
      (H:ℝ)*(E0 l-sm l Branch.dR):=by
  have hs:=ZeM l H h
  have hpq:=ZeK l H h
  have hEl:=ZeJ l H h hm
  have hW:=ZeQ l H h (by omega)
  have hP:=ZeL l H h
  have hQ:=ZeN l H h
  have h2 : (2:ℝ) ≤ H:=by exact_mod_cast hH
  have h3 : (3:ℝ) ≤ l.length:=by exact_mod_cast hm
  have hY : 0 ≤ sm l Branch.y:=by linarith [hs.1,hs.2.1]
  have hD : 0 ≤ sm l Branch.dR:=by linarith [hs.2.2.1]
  have hpp:=ZnB l Branch.y (good_y l H h)
  have hPY : sm l Branch.y ≤ pprod l Branch.y:=by
    nlinarith [mul_nonneg (show 0 ≤ (l.length:ℝ)-3 by linarith) hY]
  by_cases hh : 6 ≤ H
  · have hh' : (6:ℝ) ≤ H:=by exact_mod_cast hh
    nlinarith [mul_nonneg (show 0 ≤ (H:ℝ) by linarith) (sub_nonneg.mpr hEl),
      mul_nonneg (show 0 ≤ (l.length:ℝ)-3 by linarith) (show 0 ≤ pprod l Branch.y+qprod l Branch.y by linarith),
      mul_nonneg (show 0 ≤ (H:ℝ)*((l.length:ℝ)-3) by positivity) (show 0 ≤ pprod l Branch.y+qprod l Branch.y by linarith),
      mul_nonneg (show 0 ≤ (H:ℝ)-6 by linarith) hpq.2]
  · by_cases hm4 : 4 ≤ l.length
    · by_cases hH3 : 3 ≤ H
      · have hh3 : (3:ℝ) ≤ H:=by exact_mod_cast hH3
        have hm4' : (4:ℝ) ≤ l.length:=by exact_mod_cast hm4
        have hmul : (6:ℝ) ≤ H*((l.length:ℝ)-2):=by
          nlinarith [mul_nonneg (show 0 ≤ (H:ℝ)-3 by linarith) (show 0 ≤ (l.length:ℝ)-4 by linarith)]
        nlinarith [mul_nonneg (show 0 ≤ (H:ℝ) by linarith) (sub_nonneg.mpr hEl),
          mul_nonneg (show 0 ≤ (H:ℝ)*((l.length:ℝ)-3) by positivity) hpq.1,
          mul_nonneg (show 0 ≤ (H:ℝ)*((l.length:ℝ)-2)-6 by linarith) hpq.2]
      · have hH2 : H=2:=by omega
        subst H
        have hu1 : ∀ b ∈ l, b.u=1:=by
          intro b hb
          have h':=h b hb
          have h'':=ZbH b h'.1 h'.2.1
          by_contra hne
          have hh : 2 ≤ b.u:=by omega
          have hf : (2:ℝ) ≤ b.uR:=by unfold Branch.uR; exact_mod_cast hh
          have ht:=h''.2.2.2.1
          have hupper:=h'.2.2
          norm_num at hupper
          unfold T at ht
          nlinarith [sq_nonneg (b.uR-2),hf]
        have hd1 : ∀ b ∈ l, b.d=1:=by
          intro b hb
          have h':=h b hb
          have hf : (b.d:ℝ) ≤ 1:=by
            have h'':=ZbH b h'.1 h'.2.1
            have hv:=h''.2.2.2.2
            change (b.d:ℝ) ≤ b.y at hv
            have hupper:=h'.2.2
            norm_num at hupper
            linarith
          have hd : b.d ≤ 1:=by exact_mod_cast hf
          omega
        have huS : sm l Branch.uR = l.length:=by
          rw [Zmh l (g:=fun _ => 1) (by intro b hb; simp [Branch.uR,hu1 b hb])]
          simp
        have hdS : sm l Branch.dR = l.length:=by
          rw [Zmh l (g:=fun _ => 1) (by intro b hb; simp [Branch.dR,hd1 b hb])]
          simp
        have hyS : sm l Branch.y = l.length:=by
          rw [Zmh l (g:=fun _ => 1) (by intro b hb; norm_num [Branch.y,Branch.uR,Branch.dR,hu1 b hb,hd1 b hb,T])]
          simp
        have hpp' : ((l.length:ℝ)-1)*(l.length:ℝ) ≤ 2*pprod l Branch.y:=by rwa [hyS] at hpp
        have hm0 : 0 ≤ (l.length:ℝ)-2:=by linarith
        have hpp2:=mul_le_mul_of_nonneg_right hpp' hm0
        have hEl2:=hEl
        rw [hdS] at hEl2
        rw [huS,hdS]
        norm_num
        nlinarith [mul_nonneg hm0 hpq.2]
    · have hm3 : l.length=3:=by omega
      obtain ⟨a,b,c,rfl⟩:=ZgO l hm3
      have ha:=h a (by simp)
      have hb:=h b (by simp)
      have hc:=h c (by simp)
      have h5 : (H:ℝ) ≤ 5:=by exact_mod_cast (show H ≤ 5 by omega)
      have ha2:=ZeP a H h5 ha
      have hb2:=ZeP b H h5 hb
      have hc2:=ZeP c H h5 hc
      by_cases hu : a.u=1 ∧ b.u=1 ∧ c.u=1
      · rcases hu with ⟨hau,hbu,hcu⟩
        have hus : sm [a,b,c] Branch.uR = 3:=by norm_num [Branch.uR,hau,hbu,hcu]
        rw [hus]
        norm_num only [show (3:ℝ)-1=2 by norm_num,show (3:ℝ)-2=1 by norm_num,mul_one]
        change ((3:ℝ)-2)*(pprod [a,b,c] Branch.y+qprod [a,b,c] Branch.y) ≤
          E0 [a,b,c]-sm [a,b,c] Branch.dR at hEl
        rw [show (3:ℝ)-2=1 by norm_num,one_mul] at hEl
        have hhD:=le_trans hs.2.2.2 hPY
        nlinarith [mul_nonneg (show 0 ≤ (H:ℝ)-2 by linarith) hD,
          mul_nonneg (show 0 ≤ (H:ℝ) by linarith) (show 0 ≤ E0 [a,b,c]-sm [a,b,c] Branch.dR-pprod [a,b,c] Branch.y by linarith)]
      · have hu2 : a.u=2 ∨ b.u=2 ∨ c.u=2:=by omega
        have htri : 2*(qs [a,b,c] (fun a b c => a.dR*b.uR*c.uR+b.dR*a.uR*c.uR+c.dR*a.uR*b.uR)) ≤
            H*qprod [a,b,c] Branch.y:=by
          rcases hu2 with h2a | h2b | h2c
          · simpa [qprod] using Zms a b c H h5 ha hb hc h2a
          · have hh:=Zms b a c H h5 hb ha hc h2b
            simp [qprod] at ⊢
            convert hh using 1 <;> ring
          · have hh:=Zms c a b H h5 hc ha hb h2c
            simp [qprod] at ⊢
            convert hh using 1 <;> ring
        change ((3:ℝ)-2)*(pprod [a,b,c] Branch.y+qprod [a,b,c] Branch.y) ≤
          E0 [a,b,c]-sm [a,b,c] Branch.dR at hEl
        rw [show (3:ℝ)-2=1 by norm_num,one_mul] at hEl
        nlinarith [mul_nonneg (show 0 ≤ (H:ℝ) by linarith) (sub_nonneg.mpr hEl)]
theorem Zmq (l : List Branch) : sm l Branch.uR = ((l.map Branch.u).sum:ℝ):=by
  induction l with
  | nil => simp
  | cons x l ih => simp only [Zmi,List.map_cons,List.sum_cons,Nat.cast_add,ih,Branch.uR]
set_option maxHeartbeats 1000000 in
theorem Zaf (l : List Branch) (H r : ℕ) (h : Good (H:ℝ) l)
    (hm : 2 ≤ l.length) (hr : 1 ≤ r) (hHr : 1+T (r:ℝ) ≤ H) :
    sm l Branch.dR*F (r:ℝ) (sm l Branch.uR) < (H:ℝ)*E0 l:=by
  have hTr : (r:ℝ) ≤ T r:=by
    have h1 : (1:ℝ) ≤ r:=by exact_mod_cast hr
    unfold T
    nlinarith
  have hH : 2 ≤ H:=by
    exact_mod_cast (show (2:ℝ) ≤ H by linarith [show (1:ℝ) ≤ r by exact_mod_cast hr])
  have hb : sm l Branch.dR*(sm l Branch.uR-1)*(sm l Branch.uR-2) ≤
      (H:ℝ)*(E0 l-sm l Branch.dR):=by
    by_cases hm2 : l.length=2
    · exact Zah l H h hm2
    · exact Zag l H h (by omega) hH
  let U:=(l.map Branch.u).sum
  have hU : sm l Branch.uR = (U:ℝ):=Zmq l
  have h2z : 0 ≤ ((r:ℝ)-U+1)*((r:ℝ)-U+2):=by
    by_cases hz : U ≤ r+1
    · have hh : (U:ℝ) ≤ (r:ℝ)+1:=by exact_mod_cast hz
      exact mul_nonneg (by linarith) (by linarith)
    · have hh : (r:ℝ)+2 ≤ U:=by exact_mod_cast (show r+2≤ U by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hyoung : (r:ℝ)*((U:ℝ)-1) ≤ T r+X ((U:ℝ)-1):=by
    unfold T X; nlinarith
  have hF : F (r:ℝ) (sm l Branch.uR) ≤ (H:ℝ)-1+(sm l Branch.uR-1)*(sm l Branch.uR-2):=by
    rw [hU]
    unfold F
    unfold X at *
    nlinarith
  have hs:=ZeM l H h
  have hD : 0 < sm l Branch.dR:=by
    have hh : (2:ℝ) ≤ l.length:=by exact_mod_cast hm
    linarith [hs.2.2.1]
  have hf:=mul_le_mul_of_nonneg_left hF (le_of_lt hD)
  nlinarith
theorem Zaw (u : ℕ) (hu : 1 ≤ u) : (2:ℝ)*u ≤ 1+T (u:ℝ):=by
  unfold T
  nlinarith [ZhN u hu]
set_option maxHeartbeats 1000000 in
theorem ZeO (l : List Branch) (H : ℝ) (h : Good H l) :
    ∀ b ∈ l, 2*b.uR ≤ H:=by
  intro b hb
  have h':=h b hb
  have h'':=ZbH b h'.1 h'.2.1
  have ht:=Zaw b.u h'.1
  change 2*b.uR ≤ 1+T b.uR at ht
  linarith [h'.2.2,h''.2.2.2.1]
set_option maxHeartbeats 1000000 in
theorem ZgN (l : List Branch) (H r : ℕ) (h : Good (H:ℝ) l)
    (hm : 2 ≤ l.length) (hH : 2 ≤ H) (hr : 1 ≤ r) (hHr : 1+T (r:ℝ) ≤ H) :
    (H:ℝ)*((l.length:ℝ)-sm l Branch.uR+
      (l.length:ℝ)/2*sm l Branch.y+pprod l Branch.y+qprod l Branch.y) ≥
      sm l Branch.dR*((r:ℝ)+sm l Branch.uR-1):=by
  have hs:=ZeM l H h
  have hpq:=ZeK l H h
  have h2 : (2:ℝ) ≤ H:=by exact_mod_cast hH
  have hm2 : (2:ℝ) ≤ l.length:=by exact_mod_cast hm
  have hr2 : 2*(r:ℝ) ≤ H:=le_trans (Zaw r hr) hHr
  have hU : sm l Branch.uR ≤ (l.length:ℝ)*H/2:=by
    have h':=Zmm l (f:=Branch.uR) (g:=fun _ => (H:ℝ)/2) (by
      intro b hb; linarith [ZeO l H h b hb])
    simpa [div_eq_mul_inv,mul_assoc] using h'
  have hy:=good_y l H h
  have hY : 0 ≤ sm l Branch.y:=by linarith [hs.1,hs.2.1]
  have hD : 0 ≤ sm l Branch.dR:=by linarith [hs.2.2.1]
  have hP:=ZnB l Branch.y hy
  let L:=(l.length:ℝ)-sm l Branch.uR+
      (l.length:ℝ)/2*sm l Branch.y+pprod l Branch.y+qprod l Branch.y
  change (H:ℝ)*L ≥ _
  have helper (a : ℝ) (ha : 0 ≤ a) (hL : a*sm l Branch.y ≤ L)
      (hR : (r:ℝ)+sm l Branch.uR-1 ≤ a*H) :
      sm l Branch.dR*((r:ℝ)+sm l Branch.uR-1) ≤ (H:ℝ)*L:=by
    calc
      _ ≤ sm l Branch.dR*(a*H):=mul_le_mul_of_nonneg_left hR hD
      _ ≤ sm l Branch.y*(a*H):=mul_le_mul_of_nonneg_right hs.2.2.2 (by positivity)
      _ = (H:ℝ)*(a*sm l Branch.y):=by ring
      _ ≤ (H:ℝ)*L:=mul_le_mul_of_nonneg_left hL (by positivity)
  by_cases hm4 : 4 ≤ l.length
  · have hm4' : (4:ℝ) ≤ l.length:=by exact_mod_cast hm4
    apply helper (((l.length:ℝ)+1)/2) (by positivity)
    · dsimp [L]
      nlinarith [mul_nonneg (show 0 ≤ (l.length:ℝ)-4 by linarith) hY, hs.2.1]
    · linarith
  · by_cases hm3 : l.length=3
    · obtain ⟨a,b,c,rfl⟩:=ZgO l hm3
      have ha:=h a (by simp)
      have hb:=h b (by simp)
      have hc:=h c (by simp)
      have ha1:=hy a (by simp)
      have hb1:=hy b (by simp)
      have hc1:=hy c (by simp)
      have hS : 3*sm [a,b,c] Branch.y-5 ≤ pprod [a,b,c] Branch.y+qprod [a,b,c] Branch.y:=by
        simp
        nlinarith [mul_nonneg (show 0 ≤ a.y-1 by linarith) (show 0 ≤ b.y-1 by linarith),
          mul_nonneg (show 0 ≤ a.y-1 by linarith) (show 0 ≤ c.y-1 by linarith),
          mul_nonneg (show 0 ≤ b.y-1 by linarith) (show 0 ≤ c.y-1 by linarith),
          mul_nonneg (mul_nonneg (show 0 ≤ a.y-1 by linarith) (show 0 ≤ b.y-1 by linarith)) (show 0 ≤ c.y-1 by linarith)]
      apply helper 2 (by norm_num)
      · dsimp [L]
        change 2*sm [a,b,c] Branch.y ≤ 3-sm [a,b,c] Branch.uR+
          3/2*sm [a,b,c] Branch.y+pprod [a,b,c] Branch.y+qprod [a,b,c] Branch.y
        have hY3 : 3 ≤ sm [a,b,c] Branch.y:=by simpa using le_trans hs.1 hs.2.1
        linarith [hs.2.1]
      · change sm [a,b,c] Branch.uR ≤ 3*(H:ℝ)/2 at hU
        linarith
    · have hm' : l.length=2:=by omega
      obtain ⟨a,b,rfl⟩:=ZgP l hm'
      have ha:=h a (by simp)
      have hb:=h b (by simp)
      have ha':=ZbH a ha.1 ha.2.1
      have hb':=ZbH b hb.1 hb.2.1
      have hua:=le_trans ha'.2.2.1 ha'.2.2.2.1
      have hub:=le_trans hb'.2.2.1 hb'.2.2.2.1
      have hHa:=ZeO [a,b] H h a (by simp)
      have hHb:=ZeO [a,b] H h b (by simp)
      by_cases hu1 : a.u=1 ∨ b.u=1
      · apply helper 1 (by norm_num)
        · simp [L]
          have hh : 0 ≤ (a.uR-1)*(b.uR-1):=mul_nonneg (by linarith [ha'.1]) (by linarith [hb'.1])
          have hp : a.uR*b.uR ≤ a.y*b.y:=mul_le_mul hua hub (by linarith [hb'.1]) (by linarith [ha'.1,hua])
          nlinarith
        · rcases hu1 with hu|hu
          · simp [Branch.uR,hu] at ⊢
            unfold Branch.uR at hHb
            linarith
          · simp [Branch.uR,hu] at ⊢
            unfold Branch.uR at hHa
            linarith
      · have h2a : 2 ≤ a.u:=by omega
        have h2b : 2 ≤ b.u:=by omega
        have ha2 : (2:ℝ) ≤ a.uR:=by unfold Branch.uR; exact_mod_cast h2a
        have hb2 : (2:ℝ) ≤ b.uR:=by unfold Branch.uR; exact_mod_cast h2b
        have hay : 3 ≤ a.y:=by unfold T at ha'; nlinarith [ha'.2.2.2.1,sq_nonneg (a.uR-2)]
        have hby : 3 ≤ b.y:=by unfold T at hb'; nlinarith [hb'.2.2.2.1,sq_nonneg (b.uR-2)]
        apply helper (3/2) (by norm_num)
        · simp [L]
          nlinarith [mul_nonneg (show 0 ≤ a.y by linarith) (show 0 ≤ b.y-3 by linarith),
            mul_nonneg (show 0 ≤ b.y by linarith) (show 0 ≤ a.y-3 by linarith)]
        · simp
          linarith
def q (x : ℕ) : ℕ:=1+x^2/4
theorem q_even (z : ℕ) : q (2*z)=1+z^2:=by
  unfold q
  rw [show (2*z)^2=z^2*4 by ring,Nat.mul_div_cancel _ (by decide : 0< 4)]
theorem q_odd (z : ℕ) : q (2*z+1)=1+z*(z+1):=by
  unfold q
  rw [show (2*z+1)^2=1+4*(z*(z+1)) by ring,Nat.add_mul_div_left _ _ (by decide : 0< 4)]
  omega
set_option maxHeartbeats 1000000 in
theorem q_succ (x : ℕ) : q (x+1)=q x+(x+1)/2:=by
  have hx : x=2*(x/2) ∨ x=2*(x/2)+1:=by omega
  generalize hz : x/2=z at hx
  rcases hx with hx|hx
  · rw [hx,q_odd,q_even]
    rw [show 2*z+1=1+2*z by omega,Nat.add_mul_div_left _ _ (by decide : 0< 2)]
    norm_num; ring
  · rw [hx,q_odd,show 2*z+1+1=2*(z+1) by omega,q_even,Nat.mul_div_cancel_left _ (by decide : 0< 2)]
    ring
theorem Q_q (x : ℕ) : Q (x+1) = q x:=by simp [Q,q]
def E (l : List Branch) (t : ℕ) : ℝ :=
  E0 l + (t:ℝ)*((l.length:ℝ)-sm l Branch.uR+pprod l Branch.y+qprod l Branch.y) +
    ((q (t+l.length):ℝ)-q l.length)*sm l Branch.y
theorem E_zero (l : List Branch) : E l 0 = E0 l:=by simp [E]
set_option maxHeartbeats 1000000 in
theorem Zai (l : List Branch) (t : ℕ) :
    E l t = X ((t:ℝ)+(l.length:ℝ)+1)+(Q (t+l.length+1):ℝ)*sm l Branch.y+
      ((t:ℝ)+(l.length:ℝ)-1)*pprod l Branch.y+
      ((t:ℝ)+(l.length:ℝ)-2)*qprod l Branch.y-
      T ((t:ℝ)+sm l Branch.uR)-sm l Branch.dR:=by
  have hy : sm l Branch.y = sm l Branch.dR+sm l (fun x => T x.uR)-l.length:=by
    unfold Branch.y
    simp
  have hT:=sm_T l Branch.uR
  unfold E E0
  rw [Q_q,Q_q]
  have hTadd : T ((t:ℝ)+sm l Branch.uR) = T t+T (sm l Branch.uR)+(t:ℝ)*sm l Branch.uR:=by unfold T; ring
  rw [hTadd,hT]
  unfold X T at *
  linarith [show (sm l Branch.y)*((q (t+l.length):ℝ)-q l.length) =
    (q (t+l.length):ℝ)*sm l Branch.y-(q l.length:ℝ)*sm l Branch.y by ring]
set_option maxHeartbeats 1000000 in
theorem E_step (l : List Branch) (t : ℕ) :
    E l (t+1)-E l t =
      (l.length:ℝ)-sm l Branch.uR+pprod l Branch.y+qprod l Branch.y+
        (((t+l.length+1)/2:ℕ):ℝ)*sm l Branch.y:=by
  unfold E
  rw [show t+1+l.length=t+l.length+1 by omega,q_succ]
  push_cast
  ring
set_option maxHeartbeats 1000000 in
theorem ZaL (l : List Branch) (H r : ℕ) (h : Good (H:ℝ) l)
    (hm : 2 ≤ l.length) (hr : 1 ≤ r) (hHr : 1+T (r:ℝ) ≤ H) (t : ℕ) :
    sm l Branch.dR*F (r:ℝ) ((t:ℝ)+sm l Branch.uR) < (H:ℝ)*E l t:=by
  have hTr:=Zaw r hr
  have hH : 2 ≤ H:=by
    exact_mod_cast (show (2:ℝ) ≤ H by linarith [show (1:ℝ) ≤ r by exact_mod_cast hr])
  have hH2 : (2:ℝ) ≤ H:=by exact_mod_cast hH
  have hs:=ZeM l H h
  have hY : 0 ≤ sm l Branch.y:=by linarith [hs.1,hs.2.1]
  have hD : 0 ≤ sm l Branch.dR:=by linarith [hs.2.2.1]
  have hlin:=ZgN l H r h hm hH hr hHr
  induction t with
  | zero => simpa [E_zero] using Zaf l H r h hm hr hHr
  | succ t ih =>
    have hfloor : ((l.length:ℝ)+(t:ℝ))/2 ≤ (((t+l.length+1)/2:ℕ):ℝ):=by
      have hh : t+l.length≤ 2*((t+l.length+1)/2):=by omega
      have hh' : (t:ℝ)+(l.length:ℝ) ≤ 2*(((t+l.length+1)/2:ℕ):ℝ):=by exact_mod_cast hh
      linarith
    have hE:=E_step l t
    have h1:=mul_le_mul_of_nonneg_right hfloor hY
    have h2 : sm l Branch.dR*t ≤ (H:ℝ)*((t:ℝ)/2*sm l Branch.y):=by
      have hh:=mul_nonneg (show 0 ≤ (H:ℝ)-2 by linarith) hY
      have hh' : sm l Branch.dR ≤ (H:ℝ)/2*sm l Branch.y:=by nlinarith [hs.2.2.2]
      nlinarith [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg t)]
    have hE' : (H:ℝ)*(E l (t+1)-E l t) ≥
        sm l Branch.dR*((r:ℝ)+(t:ℝ)+sm l Branch.uR-1):=by
      have hh : (l.length:ℝ)-sm l Branch.uR+(l.length:ℝ)/2*sm l Branch.y+
          pprod l Branch.y+qprod l Branch.y+(t:ℝ)/2*sm l Branch.y ≤ E l (t+1)-E l t:=by
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (H:ℝ) by positivity)]
    have hF : F (r:ℝ) ((t+1:ℕ)+sm l Branch.uR)-F (r:ℝ) ((t:ℝ)+sm l Branch.uR) =
        (r:ℝ)+(t:ℝ)+sm l Branch.uR-1:=by
      push_cast
      unfold F X
      ring
    push_cast at hF ⊢
    nlinarith [congrArg (fun z : ℝ => sm l Branch.dR*z) hF]
end
end CutArithmetic
namespace CutArithmetic
noncomputable section
def delta (a : ℝ) : ℝ:=if a=3 then 1 else 0
def ZbV (c a b : ℝ) : ℝ :=
  T c+(c+1)*(X a+X b)+X a*X b-delta a-delta b
theorem ZbW (c d a b : ℝ) :
    ZbV (c+d) a b-ZbV c a b =
      T d+d*(c+X a+X b):=by
  unfold ZbV
  unfold T
  ring
set_option maxHeartbeats 1000000 in
theorem ZbX (c d a b D : ℝ)
    (hd : 0≤ d) (ha : 2≤ a) (hb : 2≤ b) (hD : a+b=D+2) :
    ZbV (c+d) a b-ZbV c a b ≤ T d+d*(c+1+T (D-1)):=by
  rw [ZbW]
  have hnon : 0≤(a-2)*(b-2):=mul_nonneg (by linarith) (by linarith)
  have hh : X a+X b≤ 1+T (D-1):=by
    have he : D=a+b-2:=by linarith
    rw [he]
    unfold X T
    nlinarith
  have hh' : c+X a+X b≤ c+1+T (D-1):=by linarith
  nlinarith [mul_le_mul_of_nonneg_left hh' hd]
set_option maxHeartbeats 1000000 in
theorem ZnI (l : List Branch) (H r t : ℕ) (c R S : ℝ)
    (good : Good (H:ℝ) l) (hm : 2≤ l.length) (hr : 1≤ r)
    (hc : 1≤ c) (hH : c+T (r:ℝ)≤ H)
    (hR : 1+T ((t:ℝ)+sm l Branch.uR)+sm l Branch.dR+E l t≤ R)
    (hS : T (sm l Branch.dR+(t:ℝ)+sm l Branch.uR)≤ S) :
    T (sm l Branch.dR)+sm l Branch.dR*(c+1+T ((r:ℝ)+t+sm l Branch.uR-1)) <
      S-T ((t:ℝ)+sm l Branch.uR)+(H:ℝ)*(R-(1+T ((t:ℝ)+sm l Branch.uR))):=by
  have hHr : 1+T (r:ℝ)≤ H:=by linarith
  have hg:=ZaL l H r good hm hr hHr t
  have hs:=ZeM l H good
  have hd : 0≤ sm l Branch.dR:=by linarith [hs.2.2.1]
  have hhn : 0≤(H:ℝ):=by positivity
  let e : ℝ:=(t:ℝ)+sm l Branch.uR
  let d : ℝ:=sm l Branch.dR
  change d*F (r:ℝ) e < (H:ℝ)*E l t at hg
  change 1+T e+d+E l t≤ R at hR
  have hS' : T (d+e)≤ S:=by simpa [d,e,add_assoc] using hS
  have hhR:=mul_le_mul_of_nonneg_left hR hhn
  have hhH:=mul_le_mul_of_nonneg_left hH hd
  have hT : T (d+e)-T e=T d+d*e:=by unfold T; ring
  have hF : e+T (r:ℝ)+F (r:ℝ) e=1+T ((r:ℝ)+e-1):=by unfold F X T; ring
  rw [show (r:ℝ)+t+sm l Branch.uR-1=(r:ℝ)+e-1 by dsimp [e]; ring]
  change T d+d*(c+1+T ((r:ℝ)+e-1)) < S-T e+(H:ℝ)*(R-(1+T e))
  calc
    T d+d*(c+1+T ((r:ℝ)+e-1)) = T d+d*(c+e+T (r:ℝ)+F (r:ℝ) e):=by nlinarith [congrArg (fun x : ℝ => d*x) hF]
    _ < T d+d*e+(H:ℝ)*d+(H:ℝ)*E l t:=by nlinarith
    _ ≤ S-T e+(H:ℝ)*(R-(1+T e)):=by nlinarith
end
end CutArithmetic
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
def Zgy {a b c : ℕ} (hc : 0 < c) : Option (Fin (a - 1)) → Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))
  | none => Sum.inl ⟨0, hc⟩
  | some k => Sum.inr (Sum.inl k)
def ZkC {a b c : ℕ} (hc : 0 < c) : Option (Fin (b - 1)) → Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))
  | none => Sum.inl ⟨c - 1, Nat.sub_lt hc Nat.one_pos⟩
  | some k => Sum.inr (Sum.inr k)
def ZbT (a c b : ℕ) (hc : 0 < c) : SimpleGraph (Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))) :=
  SimpleGraph.fromRel fun u v =>
    (∃ i j : Fin c, u = Sum.inl i ∧ v = Sum.inl j ∧ j.val = i.val + 1) ∨
      (∃ p q, Zew a p q ∧ u = Zgy (b:=b) hc p ∧ v = Zgy (b:=b) hc q) ∨
      ∃ p q, Zew b p q ∧ u = ZkC (a:=a) hc p ∧ v = ZkC (a:=a) hc q
def ZbR (a c b : ℕ) (hc : 0< c) : SimpleGraph ((Fin c⊕Fin (a-1))⊕Fin (b-1)) :=
  ZeT (ZeT (pathGraph c) ⟨0,hc⟩ (Zen a)) (Sum.inl ⟨c-1,by omega⟩) (Zen b)
set_option maxHeartbeats 2000000 in
theorem Zii {W : Type*} {p : Option W→Prop} :
    (∃ x,p x) ↔ p none ∨ ∃ y,p (some y):=by
  constructor
  · rintro ⟨(_|y),hy⟩
    · exact Or.inl hy
    · exact Or.inr ⟨y,hy⟩
  · rintro (h|⟨y,hy⟩)
    · exact ⟨none,h⟩
    · exact ⟨some y,hy⟩
theorem Zex (a : ℕ) : ¬Zew a none none:=by unfold Zew; split <;> simp
set_option maxHeartbeats 2000000 in
def ZbP {X Y Z : Type*} : (X⊕Y)⊕Z≃X⊕(Y⊕Z) where
  toFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr y) => Sum.inr (Sum.inl y)
    | Sum.inr z => Sum.inr (Sum.inr z)
  invFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr (Sum.inl y) => Sum.inl (Sum.inr y)
    | Sum.inr (Sum.inr z) => Sum.inr z
  left_inv:=by rintro ((x|y)|z) <;> rfl
  right_inv:=by rintro (x|(y|z)) <;> rfl
def ZbQ (a c b : ℕ) (hc : 0< c) : ZbR a c b hc ≃g ZbT a c b hc where
  toEquiv:=ZbP
  map_rel_iff':=by
    rintro ((x|x)|x) ((y|y)|y)
    all_goals simp [ZbP,ZbR,ZeT,ZbT,Zen,pathGraph_adj,Zii,Zgy,ZkC,Zex]
    all_goals first | tauto | (constructor <;> intro h <;> aesop)
theorem ZeF {a : ℕ} (ha : 1≤ a) :
    ((Zlx (Zen a) Finset.univ none).card:ℝ)=1+X (a:ℝ):=by
  have h:=ZeE ha
  have hh : 2*((Zlx (Zen a) Finset.univ none).card:ℝ)=(a:ℝ)*((a-1:ℕ):ℝ)+2:=by exact_mod_cast h
  rw [Nat.cast_sub ha,Nat.cast_one] at hh
  unfold X; linarith
set_option maxHeartbeats 2000000 in
theorem ZeB {a : ℕ} (ha : 1≤ a) :
    ((ZaY (Zen a) Finset.univ none).card:ℝ)=X (a:ℝ)-delta (a:ℝ):=by
  have h:=ZeA ha
  have hd : 2*(if a=3 then 1 else 0)≤ a*(a-1):=by
    by_cases he : a=3
    · subst a; decide
    · rw [if_neg he]; omega
  have hh : 2*((ZaY (Zen a) Finset.univ none).card:ℝ)=
      ((a*(a-1)-2*(if a=3 then 1 else 0):ℕ):ℝ):=by exact_mod_cast h
  rw [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_one,Nat.cast_mul] at hh
  unfold X delta
  by_cases he : a=3
  · subst a
    norm_num at hh ⊢
    linarith
  · have he' : (a:ℝ)≠3:=by exact_mod_cast he
    simp [he,he'] at hh ⊢
    linarith
theorem ZiN (c : ℕ) :
    ((Zcj (pathGraph c) Finset.univ).card:ℝ)=T (c:ℝ):=by
  have h:=ZiK c
  have hh : 2*((Zcj (pathGraph c) Finset.univ).card:ℝ)=(c:ℝ)*(c+1):=by exact_mod_cast h
  unfold T; linarith
set_option maxHeartbeats 2000000 in
theorem ZbS (a c b : ℕ) (hc : 0< c) (ha : 1≤ a) (hb : 1≤ b) :
    ((Zcj (ZbR a c b hc) Finset.univ).card:ℝ)=ZbV (c:ℝ) (a:ℝ) (b:ℝ):=by
  let P:=pathGraph c
  let E:=Zen a
  let F:=Zen b
  let r : Fin c:=⟨0,hc⟩
  let s : Fin c:=⟨c-1,by omega⟩
  let K:=ZeT P r E
  have hK:=Zfl P r E
  have hroot:=Zfn P r s E
  have hrP : (Zlx P Finset.univ r).card=c:=ZlQ c hc
  have hsP : (Zlx P Finset.univ s).card=c:=ZlS hc
  have hjP : (Zge P Finset.univ s r).card=1:=ZiS hc
  rw [hsP,hjP,one_mul] at hroot
  change (Zlx K Finset.univ (Sum.inl s)).card+1=c+(Zlx E Finset.univ none).card at hroot
  have hK':=Zfl K (Sum.inl s) F
  have hp:=ZbN P Finset.univ r
  have hk:=ZbN K Finset.univ (Sum.inl s)
  have hKr : ((Zlx K Finset.univ (Sum.inl s)).card:ℝ)=(c:ℝ)+X (a:ℝ):=by
    have hh : ((Zlx K Finset.univ (Sum.inl s)).card:ℝ)+1=(c:ℝ)+((Zlx E Finset.univ none).card:ℝ):=by exact_mod_cast hroot
    change _=_+((Zlx (Zen a) Finset.univ none).card:ℝ) at hh
    rw [ZeF ha] at hh
    linarith
  have hPavoid : ((ZaY P Finset.univ r).card:ℝ)=T (c:ℝ)-c:=by
    have hh : ((Zcj P Finset.univ).card:ℝ)=((ZaY P Finset.univ r).card:ℝ)+c:=by rw [hrP] at hp; exact_mod_cast hp
    change ((Zcj (pathGraph c) Finset.univ).card:ℝ)=_ at hh
    rw [ZiN] at hh
    linarith
  have hKN : ((Zcj K Finset.univ).card:ℝ)=T (c:ℝ)-c+X (a:ℝ)-delta (a:ℝ)+(c:ℝ)*(1+X (a:ℝ)):=by
    have hh : ((Zcj K Finset.univ).card:ℝ)=((ZaY P Finset.univ r).card:ℝ)+((ZaY E Finset.univ none).card:ℝ)+((Zlx P Finset.univ r).card:ℝ)*((Zlx E Finset.univ none).card:ℝ):=by dsimp [K]; exact_mod_cast hK
    rw [hPavoid,hrP] at hh
    change _=_+((ZaY (Zen a) Finset.univ none).card:ℝ)+_ * ((Zlx (Zen a) Finset.univ none).card:ℝ) at hh
    rw [ZeB ha,ZeF ha] at hh
    linarith
  have hKS : ((ZaY K Finset.univ (Sum.inl s)).card:ℝ)=((Zcj K Finset.univ).card:ℝ)-((Zlx K Finset.univ (Sum.inl s)).card:ℝ):=by
    have hh : ((Zcj K Finset.univ).card:ℝ)=((ZaY K Finset.univ (Sum.inl s)).card:ℝ)+((Zlx K Finset.univ (Sum.inl s)).card:ℝ):=by exact_mod_cast hk
    linarith
  have hfinal : ((Zcj (ZbR a c b hc) Finset.univ).card:ℝ)=
      ((ZaY K Finset.univ (Sum.inl s)).card:ℝ)+((ZaY F Finset.univ none).card:ℝ)+
      ((Zlx K Finset.univ (Sum.inl s)).card:ℝ)*((Zlx F Finset.univ none).card:ℝ):=by exact_mod_cast hK'
  rw [hKS,hKN,hKr] at hfinal
  change _=_+((ZaY (Zen b) Finset.univ none).card:ℝ)+_ * ((Zlx (Zen b) Finset.univ none).card:ℝ) at hfinal
  rw [ZeB hb,ZeF hb] at hfinal
  unfold ZbV
  nlinarith
theorem ZbZ (a c b : ℕ) (hc : 0< c) (ha : 1≤ a) (hb : 1≤ b) :
    ((Zcj (ZbT a c b hc) Finset.univ).card:ℝ)=ZbV (c:ℝ) (a:ℝ) (b:ℝ):=by
  rw [ZfU (ZbQ a c b hc),ZbS a c b hc ha hb]
end
end CutGraph
namespace CutArithmetic
noncomputable section
open BigOperators
def Zeo (a : ℝ) : ℝ:=1+X a
def Zez (a : ℝ) : ℝ:=X a-delta a
theorem Zdb (a : ℝ) : 0≤ delta a ∧ delta a≤ 1:=by unfold delta; split <;> norm_num
def prefH (a l : ℝ) : ℝ:=Zeo a+l
def prefS (a l : ℝ) : ℝ:=Zez a+l*Zeo a+X l
def beadH (a l p q : ℝ) : ℝ:=p+q*prefH a l
def beadS (a l p q : ℝ) : ℝ:=prefS a l+(q-1)+p*prefH a l
theorem ZjA (a l : ℝ) :
    prefH a (l+1)=1+prefH a l ∧ prefS a (l+1)=prefS a l+prefH a l:=by
  unfold prefH prefS X
  constructor <;> ring
theorem Zbm (a l t p q R : ℝ) :
    beadS a l p q+R*beadH a l p q-(prefS (a+t) (l+1)+R*prefH (a+t) (l+1)) =
      (beadS a 0 p q+R*beadH a 0 p q-(prefS (a+t) 1+R*prefH (a+t) 1))+
      l*(p-1-(X (a+t)-X a)+R*(q-1)):=by
  unfold beadS beadH prefS prefH Zez Zeo X
  ring
set_option maxHeartbeats 1000000 in
theorem Zbk (a t p q R : ℝ)
    (ha : 2≤ a) (ht : 1≤ t) (hR : 3≤ R)
    (hpq : p+q-2=X t+2*t) (hq : t≤ q-1) :
    prefS (a+t) 1+R*prefH (a+t) 1 < beadS a 0 p q+R*beadH a 0 p q:=by
  have hXa : 1≤ X a:=by unfold X; nlinarith
  have hA : 1≤ X a-a+2:=by unfold X; nlinarith [mul_nonneg (show 0≤ a-2 by linarith) (show 0≤ a-1 by linarith)]
  have hXt : 0≤ X t:=by unfold X; positivity
  have hd : 0≤ delta a ∧ delta a≤ 1:=Zdb a
  have hd2:=(Zdb (a+t)).1
  have h₁ : beadH a 0 p q-prefH (a+t) 1=(q-1)*X a-(a-2)*t:=by
    unfold beadH prefH Zeo
    have he : X (a+t)=X a+X t+a*t:=by unfold X; ring
    rw [he]
    nlinarith
  have h₂ : beadS a 0 p q-prefS (a+t) 1=X a*(p-1)-X t-2*t*(a-1)-delta a+delta (a+t):=by
    unfold beadS prefS prefH Zez Zeo
    have he : X (a+t)=X a+X t+a*t:=by unfold X; ring
    have h01 : X 0=0:=by norm_num [X]
    have h11 : X 1=0:=by norm_num [X]
    rw [he,h01,h11]
    nlinarith
  have hh : t≤ beadH a 0 p q-prefH (a+t) 1:=by
    rw [h₁]
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0≤ X a by linarith),mul_le_mul_of_nonneg_right hA (show 0≤ t by linarith)]
  have hpq' : X t+4*t≤ p+3*q-4:=by linarith
  have hc : 2≤ 4*X a-5*a+8:=by unfold X; nlinarith [mul_nonneg (show 0≤ a-2 by linarith) (show 0≤ 2*a-3 by linarith)]
  have hbase : 1≤ beadS a 0 p q-prefS (a+t) 1+3*(beadH a 0 p q-prefH (a+t) 1):=by
    rw [h₁,h₂]
    nlinarith [mul_le_mul_of_nonneg_right hpq' (show 0≤ X a by linarith),mul_nonneg (show 0≤ X a-1 by linarith) hXt,mul_le_mul_of_nonneg_right hc (show 0≤ t by linarith)]
  nlinarith [mul_nonneg (show 0≤ R-3 by linarith) (show 0≤ beadH a 0 p q-prefH (a+t) 1 by linarith)]
set_option maxHeartbeats 1000000 in
theorem Zbq (a l t p q R : ℝ)
    (ha : 2≤ a) (hl : 0≤ l) (ht : 1≤ t) (hR : 3≤ R) (hRa : a≤ R)
    (hpq : p+q-2=X t+2*t) (hq : t≤ q-1) :
    prefS (a+t) (l+1)+R*prefH (a+t) (l+1) < beadS a l p q+R*beadH a l p q:=by
  have hbase:=Zbk a t p q R ha ht hR hpq hq
  have hdiff:=Zbm a l t p q R
  have he : p-1-(X (a+t)-X a)+R*(q-1)=(2-a)*t+(R-1)*(q-1):=by
    have h : X (a+t)=X a+X t+a*t:=by unfold X; ring
    rw [h]; nlinarith
  have hc : 0≤ p-1-(X (a+t)-X a)+R*(q-1):=by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hq (show 0≤ R-1 by linarith),mul_nonneg (show 0≤ R-a+1 by linarith) (show 0≤ t by linarith)]
  nlinarith [mul_nonneg hl hc]
set_option maxHeartbeats 1000000 in
theorem ZbL (a l r R : ℝ) :
    prefS a l+Zez (r+1)+R*prefH a l*Zeo (r+1)-
      (prefS (a+r) l+R*prefH (a+r) l) =
    (prefS a 1+Zez (r+1)+R*prefH a 1*Zeo (r+1)-
      (prefS (a+r) 1+R*prefH (a+r) 1))+
    (l-1)*((R-1)*X r+(R-a)*r):=by
  unfold prefS prefH Zez Zeo X
  ring
set_option maxHeartbeats 1000000 in
theorem ZbK (a r : ℕ) (R : ℝ)
    (ha : 2≤ a) (hr : 1≤ r) (hR : 3≤ R) (hRa : Zeo (a:ℝ)≤ R) :
    prefS ((a:ℝ)+r) 1+R*prefH ((a:ℝ)+r) 1 <
      prefS (a:ℝ) 1+Zez ((r:ℝ)+1)+R*prefH (a:ℝ) 1*Zeo ((r:ℝ)+1):=by
  let A : ℝ:=a
  let B : ℝ:=r
  have hA : 2≤ A:=by dsimp [A]; exact_mod_cast ha
  have hB : 1≤ B:=by dsimp [B]; exact_mod_cast hr
  have hX : 0≤ X B:=by unfold X; positivity
  have hE : 1≤ X B*(1+X A)+B*(2+X A-A):=by
    have h1 : 1≤ 2+X A-A:=by unfold X; nlinarith [mul_nonneg (show 0≤ A-2 by linarith) (show 0≤ A-1 by linarith)]
    have h2 : 0≤ 1+X A:=by unfold X; nlinarith [mul_nonneg (show 0≤ A by linarith) (show 0≤ A-1 by linarith)]
    nlinarith [mul_nonneg hX h2,mul_le_mul_of_nonneg_left h1 (show 0≤ B by linarith)]
  have he :
    prefS A 1+Zez (B+1)+R*prefH A 1*Zeo (B+1)-
      (prefS (A+B) 1+R*prefH (A+B) 1) =
    (R-3)*(X B*(1+X A)+B*(2+X A-A))+
      X B*(2+3*X A)+B*(3*A-7)*(A-2)/2-delta A+delta (A+B)-delta (B+1):=by
    unfold prefS prefH Zez Zeo X
    ring
  have hδ:=Zdb A
  have hδ':=Zdb (B+1)
  have hδ'':=Zdb (A+B)
  change Zeo A≤ R at hRa
  change prefS (A+B) 1+R*prefH (A+B) 1 <
    prefS A 1+Zez (B+1)+R*prefH A 1*Zeo (B+1)
  by_cases ha2 : a=2
  · have hA2 : A=2:=by dsimp [A]; exact_mod_cast ha2
    rw [hA2] at he hE hδ ⊢
    have hΛ : 0< X B*(2+3*X 2)+B*(3*2-7)*(2-2)/2-delta 2+delta (2+B)-delta (B+1):=by
      by_cases hr1 : r=1
      · have hB1 : B=1:=by dsimp [B]; exact_mod_cast hr1
        norm_num [hB1,X,delta]
      · have hB2 : 2≤ B:=by dsimp [B]; exact_mod_cast (show 2≤ r by omega)
        have hx : 1≤ X B:=by unfold X; nlinarith
        have hδ₁:=(Zdb (2+B)).1
        have hδ₂:=(Zdb (B+1)).2
        have hd2 : delta 2=0:=by norm_num [delta]
        have hx2 : X 2=1:=by norm_num [X]
        rw [hd2,hx2]
        nlinarith
    nlinarith [mul_nonneg (show 0≤ R-3 by linarith) (show 0≤ X B*(1+X 2)+B*(2+X 2-2) by linarith)]
  · by_cases ha3 : a=3
    · have hA3 : A=3:=by dsimp [A]; exact_mod_cast ha3
      have hR4 : 4≤ R:=by norm_num [hA3,Zeo,X] at hRa; exact hRa
      rw [hA3] at he hE hδ ⊢
      have hΛ : 0≤ X B*(2+3*X 3)+B*(3*3-7)*(3-2)/2-delta 3+delta (3+B)-delta (B+1):=by
        by_cases hr1 : r=1
        · have hB1 : B=1:=by dsimp [B]; exact_mod_cast hr1
          norm_num [hB1,X,delta]
        · have hB2 : 2≤ B:=by dsimp [B]; exact_mod_cast (show 2≤ r by omega)
          have hx : 1≤ X B:=by unfold X; nlinarith
          have hδ₁:=(Zdb (3+B)).1
          have hδ₂:=(Zdb (B+1)).2
          have hd3 : delta 3=1:=by norm_num [delta]
          have hx3 : X 3=3:=by norm_num [X]
          rw [hd3,hx3]
          nlinarith
      nlinarith [mul_le_mul (show 1≤ R-3 by linarith) hE (by norm_num) (by linarith)]
    · have hA4 : 4≤ A:=by dsimp [A]; exact_mod_cast (show 4≤ a by omega)
      have hΛ : 0< X B*(2+3*X A)+B*(3*A-7)*(A-2)/2-delta A+delta (A+B)-delta (B+1):=by
        have hx : 0≤ 2+3*X A:=by unfold X; nlinarith [mul_nonneg (show 0≤ A by linarith) (show 0≤ A-1 by linarith)]
        have hprod : 10≤(3*A-7)*(A-2):=by nlinarith [mul_nonneg (show 0≤ A-4 by linarith) (show 0≤ 3*A-1 by linarith)]
        nlinarith [mul_nonneg hX hx,mul_le_mul_of_nonneg_left hprod (show 0≤ B by linarith)]
      nlinarith [mul_nonneg (show 0≤ R-3 by linarith) (show 0≤ X B*(1+X A)+B*(2+X A-A) by linarith)]
set_option maxHeartbeats 1000000 in
theorem ZbM (a r : ℕ) (l R : ℝ)
    (ha : 2≤ a) (hr : 1≤ r) (hl : 1≤ l) (hR : 3≤ R) (hRa : Zeo (a:ℝ)≤ R) :
    prefS ((a:ℝ)+r) l+R*prefH ((a:ℝ)+r) l <
      prefS (a:ℝ) l+Zez ((r:ℝ)+1)+R*prefH (a:ℝ) l*Zeo ((r:ℝ)+1):=by
  have hb:=ZbK a r R ha hr hR hRa
  have hd:=ZbL (a:ℝ) l r R
  have hA : (2:ℝ)≤ a:=by exact_mod_cast ha
  have hB : (1:ℝ)≤ r:=by exact_mod_cast hr
  have hx : 0≤ X (r:ℝ):=by unfold X; positivity
  have hRa' : (a:ℝ)≤ R:=by
    unfold Zeo X at hRa
    nlinarith [mul_nonneg (show 0≤(a:ℝ)-2 by linarith) (show 0≤(a:ℝ)-1 by linarith)]
  have hc : 0≤(R-1)*X (r:ℝ)+(R-a)*r:=add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg (by linarith) (by positivity))
  nlinarith [mul_nonneg (show 0≤ l-1 by linarith) hc]
end
end CutArithmetic
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
theorem ZiQ {n : ℕ} (hn : 2≤ n) (x : Fin n) (hx : x.val=0 ∨ x.val=n-1) :
    ((pathGraph n).induce ((Finset.univ.erase x : Finset (Fin n)):Set (Fin n))).Connected:=by
  rcases hx with hx|hx
  · let a : Fin n:=⟨1,by omega⟩
    let b : Fin n:=⟨n-1,by omega⟩
    have hE : Finset.univ.erase x=ZiI a b:=by
      ext y
      simp only [Finset.mem_erase,Finset.mem_univ,and_true,Zhv]
      change y≠x ↔ 1≤ y.val ∧ y.val≤ n-1
      have hy:=y.isLt
      have he : y≠x ↔ y.val≠x.val:=⟨fun h e=>h (Fin.ext e),fun h e=>h (congrArg Fin.val e)⟩
      rw [he]; omega
    rw [hE]; exact ZiR (by change 1≤ n-1; omega)
  · let a : Fin n:=⟨0,by omega⟩
    let b : Fin n:=⟨n-2,by omega⟩
    have hE : Finset.univ.erase x=ZiI a b:=by
      ext y
      simp only [Finset.mem_erase,Finset.mem_univ,and_true,Zhv]
      change y≠x ↔ 0≤ y.val ∧ y.val≤ n-2
      have hy:=y.isLt
      have he : y≠x ↔ y.val≠x.val:=⟨fun h e=>h (Fin.ext e),fun h e=>h (congrArg Fin.val e)⟩
      rw [he]; omega
    rw [hE]; exact ZiR (by change 0≤ n-2; omega)
set_option maxHeartbeats 2000000 in
theorem ZiP {n : ℕ} (hn : 2≤ n) (x : Fin n) :
    x∈ZcR (pathGraph n) Finset.univ ↔ 0< x.val ∧ x.val< n-1:=by
  rw [ZcR,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  constructor
  · intro hx
    by_contra hn'
    exact hx (ZiQ hn x (by omega))
  · rintro ⟨hx,hx'⟩ hconn
    let a : Fin n:=⟨0,by omega⟩
    let b : Fin n:=⟨n-1,by omega⟩
    have ha : a∈Finset.univ.erase x:=Finset.mem_erase.mpr ⟨fun h=>by have hh:=congrArg Fin.val h; change 0=x.val at hh; omega,Finset.mem_univ _⟩
    have hb : b∈Finset.univ.erase x:=Finset.mem_erase.mpr ⟨fun h=>by have hh:=congrArg Fin.val h; change n-1=x.val at hh; omega,Finset.mem_univ _⟩
    exact (Finset.notMem_erase x _) (ZiW hconn ha hb (by change 0≤ x.val; omega) (by change x.val≤ n-1; omega))
set_option maxHeartbeats 2000000 in
theorem ZiO {n : ℕ} (hn : 2≤ n) : (ZcR (pathGraph n) Finset.univ).card=n-2:=by
  let f : Fin (n-2)→Fin n:=fun i=>⟨i.val+1,by have h:=i.isLt; omega⟩
  have hf : Function.Injective f:=by
    intro i j he
    apply Fin.ext
    have hh:=congrArg Fin.val he
    change i.val+1=j.val+1 at hh
    omega
  have he : Finset.univ.image f=ZcR (pathGraph n) Finset.univ:=by
    ext x
    rw [Finset.mem_image,ZiP hn]
    constructor
    · rintro ⟨i,_,rfl⟩
      have hi:=i.isLt
      change 0 < i.val+1 ∧ i.val+1 < n-1
      omega
    · rintro ⟨hx,hx'⟩
      refine ⟨⟨x.val-1,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      change x.val-1+1=x.val; omega
  rw [←he,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
def Zjn (a l : ℕ) : SimpleGraph (Fin (l+1)⊕Fin (a-1)) :=
  ZeT (pathGraph (l+1)) ⟨0,by omega⟩ (Zen a)
def Zjo (a l : ℕ) : Fin (l+1)⊕Fin (a-1):=Sum.inl ⟨l,by omega⟩
theorem Zjr {a l : ℕ} (ha : 1≤ a) : (Zjn a l).Connected :=
  Zfk _ _ _ (pathGraph_connected _) (ZeC ha)
theorem Zjz {a l : ℕ} (ha : 1≤ a) : Fintype.card (Fin (l+1)⊕Fin (a-1))=a+l:=by simp; omega
set_option maxHeartbeats 2000000 in
theorem ZjC {a l : ℕ} (ha : 1≤ a) :
    ((Zlx (Zjn a l) Finset.univ (Zjo a l)).card:ℝ)=prefH (a:ℝ) (l:ℝ):=by
  let P:=pathGraph (l+1)
  let r : Fin (l+1):=⟨0,by omega⟩
  let s : Fin (l+1):=⟨l,by omega⟩
  have hh:=Zfn P r s (Zen a)
  have hJ : (Zge P Finset.univ s r).card=1:=ZiS (by omega)
  have hR : (Zlx P Finset.univ s).card=l+1:=ZlS (by omega)
  rw [hJ,hR,one_mul] at hh
  have hh' : ((Zlx (Zjn a l) Finset.univ (Zjo a l)).card:ℝ)+1=
      (l:ℝ)+1+((Zlx (Zen a) Finset.univ none).card:ℝ):=by exact_mod_cast hh
  rw [ZeF ha] at hh'
  unfold prefH Zeo; linarith
set_option maxHeartbeats 2000000 in
theorem Zjq {a l : ℕ} (ha : 1≤ a) :
    ((ZaY (Zjn a l) Finset.univ (Zjo a l)).card:ℝ)=prefS (a:ℝ) (l:ℝ):=by
  let P:=pathGraph (l+1)
  let r : Fin (l+1):=⟨0,by omega⟩
  have hR:=ZlQ (l+1) (by omega)
  have hP:=ZbN P Finset.univ r
  have hP' : ((Zcj P Finset.univ).card:ℝ)=((ZaY P Finset.univ r).card:ℝ)+(l:ℝ)+1:=by
    change (Zlx P Finset.univ r).card=l+1 at hR
    rw [hR] at hP
    exact_mod_cast hP
  have hPC : ((Zcj P Finset.univ).card:ℝ)=T ((l:ℝ)+1):=by dsimp [P]; rw [ZiN,Nat.cast_add,Nat.cast_one]
  have hG:=Zfl P r (Zen a)
  have hG' : ((Zcj (Zjn a l) Finset.univ).card:ℝ)=
      ((ZaY P Finset.univ r).card:ℝ)+((ZaY (Zen a) Finset.univ none).card:ℝ)+
      ((l:ℝ)+1)*((Zlx (Zen a) Finset.univ none).card:ℝ):=by
    rw [show (Zlx P Finset.univ r).card=l+1 from hR] at hG
    exact_mod_cast hG
  rw [ZeF ha,ZeB ha] at hG'
  have hc:=ZbN (Zjn a l) Finset.univ (Zjo a l)
  have hc' : ((Zcj (Zjn a l) Finset.univ).card:ℝ)=
      ((ZaY (Zjn a l) Finset.univ (Zjo a l)).card:ℝ)+
      ((Zlx (Zjn a l) Finset.univ (Zjo a l)).card:ℝ):=by exact_mod_cast hc
  rw [ZjC ha] at hc'
  unfold prefS prefH Zez Zeo X T at *
  nlinarith
set_option maxHeartbeats 2000000 in
theorem Zjs {a l : ℕ} (ha : 2≤ a) (hl : 1≤ l) :
    ((ZcR (Zjn a l) Finset.univ).erase (Zjo a l)).card=l:=by
  let P:=pathGraph (l+1)
  let r : Fin (l+1):=⟨0,by omega⟩
  let s : Fin (l+1):=⟨l,by omega⟩
  let Q:=Zen a
  have hP : P.Connected:=pathGraph_connected _
  have hQ : Q.Connected:=ZeC (by omega)
  have hnr : r∉ZcR P Finset.univ:=by
    rw [ZiP (by omega)]
    change ¬(0< 0∧0< l+1-1); omega
  have hns : s∉ZcR P Finset.univ:=by
    rw [ZiP (by omega)]
    change ¬(0< l∧l< l+1-1); omega
  have hcut:=Zfm P r Q hP hQ (by simp; omega) (by simp; omega)
  rw [Finset.erase_eq_of_notMem hnr,ZiO (by omega),ZeD (by omega)] at hcut
  have hne : s≠r:=fun h=>by have hh:=congrArg Fin.val h; change l=0 at hh; omega
  have hnot : (Sum.inl s:Fin (l+1)⊕Fin (a-1))∉ZcR (Zjn a l) Finset.univ:=by
    have hs:=Zfp P r Q
    have hB:=(Zfg P r Q).connected_iff.mp hQ
    have hside:=hs.ZcW (Zjn a l) (Zfb s) (fun h=>hne (Sum.inl.inj h)) hB
    intro hcs
    have hh:=hside.mp hcs
    let A : Finset (Fin (l+1)⊕Fin (a-1)):=ZeW
    let x : ↥(A:Set (Fin (l+1)⊕Fin (a-1))):=⟨Sum.inl s,Zfb s⟩
    have hmap:=ZfA (Zjn a l) A A Finset.Subset.rfl x
    have hAA : A.subtype (fun x=>x∈(A:Set _))=Finset.univ:=by ext y; simp [y.property]
    rw [hAA] at hmap
    have hx:=hmap.mpr hh
    let hiso:=ZeZ P r Q
    have hnon:=ZgU hiso Finset.univ s
    rw [Zhc] at hnon
    apply hns
    apply hnon.mp
    have he : hiso s=x:=by apply Subtype.ext; simp [hiso,ZeZ,ZeX,Equiv.ofBijective_apply,ZeY,x]; rfl
    rw [he]
    exact hx
  change ((ZcR (Zjn a l) Finset.univ).erase (Sum.inl s)).card=l
  rw [Finset.erase_eq_of_notMem hnot]
  change (ZcR (Zjn a l) Finset.univ).card=_ at hcut
  omega
end
end CutGraph
namespace CutArithmetic
noncomputable section
open scoped Classical BigOperators
variable {α : Type} [DecidableEq α]
set_option maxHeartbeats 2000000 in
theorem Zmk (l : List α) (hn : l.Nodup) (f : α→ℝ) :
    sm l f=∑ x∈l.toFinset,f x:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn'⟩:=List.nodup_cons.mp hn
    have hxt : x∉l.toFinset:=by simpa using hx
    simp only [Zmi,List.toFinset_cons,Finset.sum_insert hxt,ih hn']
theorem Zml (l : List α) {β : Type} (g : α→β) (f : β→ℝ) :
    sm (l.map g) f=sm l (f∘g):=by induction l <;> simp [*]
theorem ZjF (l : List α) {β : Type} (g : α→β) (f : β→β→ℝ) :
    ps (l.map g) f=ps l (fun x y=>f (g x) (g y)):=by
  induction l with
  | nil => simp
  | cons x l ih => simp [Zml,ih,Function.comp_def]
theorem ZjQ (l : List α) {β : Type} (g : α→β) (f : β→β→β→ℝ) :
    qs (l.map g) f=qs l (fun x y z=>f (g x) (g y) (g z)):=by
  induction l with
  | nil => simp
  | cons x l ih => simp [ZjF,ih]
set_option maxHeartbeats 2000000 in
theorem ZjH (l : List α) (hn : l.Nodup) {f g : α→α→ℝ}
    (h : ∀ x∈l, ∀ y∈l, x≠y → f x y≤ g x y) : ps l f≤ ps l g:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn'⟩:=List.nodup_cons.mp hn
    simp only [ZjE]
    apply add_le_add
    · apply Zmm
      intro y hy
      exact h x (by simp) y (by simp [hy]) (fun he=>hx (he.symm ▸ hy))
    · exact ih hn' (fun a ha b hb hab=>h a (by simp [ha]) b (by simp [hb]) hab)
set_option maxHeartbeats 2000000 in
theorem ZjS (l : List α) (hn : l.Nodup) {f g : α→α→α→ℝ}
    (h : ∀ x∈l, ∀ y∈l, ∀ z∈l, x≠y → x≠z → y≠z → f x y z≤ g x y z) : qs l f≤ qs l g:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn'⟩:=List.nodup_cons.mp hn
    simp only [ZjP]
    apply add_le_add
    · apply ZjH l hn'
      intro y hy z hz hyz
      exact h x (by simp) y (by simp [hy]) z (by simp [hz]) (fun he=>hx (he.symm ▸ hy)) (fun he=>hx (he.symm ▸ hz)) hyz
    · exact ih hn' (fun a ha b hb c hc han hcn hbc=>h a (by simp [ha]) b (by simp [hb]) c (by simp [hc]) han hcn hbc)
theorem Zjg (l : List α) (f : Finset α→ℝ) (hf : ∀ J,0≤ f J) :
    f ∅≤∑ J∈l.toFinset.powerset,f J:=by
  exact Finset.single_le_sum (fun J _=>hf J) (Finset.mem_powerset.mpr (Finset.empty_subset _))
set_option maxHeartbeats 2000000 in
theorem Zjh (l : List α) (hn : l.Nodup) (f : Finset α→ℝ) (hf : ∀ J,0≤ f J) :
    f ∅+sm l (fun x=>f {x})≤∑ J∈l.toFinset.powerset,f J:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn'⟩:=List.nodup_cons.mp hn
    have h₁:=ih hn'
    have h₂:=Zjg l (fun J=>f (insert x J)) (fun J=>hf _)
    rw [List.toFinset_cons,Finset.sum_powerset_insert (by simpa using hx)]
    simp only [Zmi,show insert x (∅:Finset α)={x} from rfl] at *
    linarith
set_option maxHeartbeats 2000000 in
theorem Zji (l : List α) (hn : l.Nodup) (f : Finset α→ℝ) (hf : ∀ J,0≤ f J) :
    f ∅+sm l (fun x=>f {x})+ps l (fun x y=>f {x,y})≤∑ J∈l.toFinset.powerset,f J:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn'⟩:=List.nodup_cons.mp hn
    have h₁:=ih hn'
    have h₂:=Zjh l hn' (fun J=>f (insert x J)) (fun J=>hf _)
    rw [List.toFinset_cons,Finset.sum_powerset_insert (by simpa using hx)]
    simp only [Zmi,ZjE,show insert x (∅:Finset α)={x} from rfl] at *
    linarith
set_option maxHeartbeats 2000000 in
theorem Zjj (l : List α) (hn : l.Nodup) (f : Finset α→ℝ) (hf : ∀ J,0≤ f J) :
    f ∅+sm l (fun x=>f {x})+ps l (fun x y=>f {x,y})+qs l (fun x y z=>f {x,y,z})≤∑ J∈l.toFinset.powerset,f J:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn'⟩:=List.nodup_cons.mp hn
    have h₁:=ih hn'
    have h₂:=Zji l hn' (fun J=>f (insert x J)) (fun J=>hf _)
    rw [List.toFinset_cons,Finset.sum_powerset_insert (by simpa using hx)]
    simp only [Zmi,ZjE,ZjP,show insert x (∅:Finset α)={x} from rfl] at *
    linarith
theorem ZjJ (l : List α) (c : ℝ) (f : α→α→ℝ) :
    ps l (fun x y=>c*f x y)=c*ps l f:=by
  induction l with
  | nil => simp
  | cons x l ih => simp only [ZjE,Zmn,ih]; ring
theorem ZjU (l : List α) (c : ℝ) (f : α→α→α→ℝ) :
    qs l (fun x y z=>c*f x y z)=c*qs l f:=by
  induction l with
  | nil => simp
  | cons x l ih => simp only [ZjP,ZjJ,ih]; ring
end
end CutArithmetic
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical BigOperators
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zac.Ziz {T B : Finset V} (C : Zac G T B) (b : V) : Branch :=
  ⟨(C.ZbE G b).card,(C.ZbB G b).card+1⟩
set_option maxHeartbeats 2000000 in
theorem Zac.ZlM {T B : Finset V} (C : Zac G T B) {b : V} (hb : b∈B) :
    (C.Ziz G b).y+1≤((Zlx G (C.sets b) b).card:ℝ):=by
  let A:=C.sets b
  let r : ↥(A:Set V):=⟨b,C.root_mem b hb⟩
  have h:=Zlk G A r (ZnD (G.induce (A:Set V)) (C.connected b hb) r)
  unfold Zat at h
  change (A.card:ℝ)+X ((C.ZbE G b).card:ℝ)≤((Zlx G A b).card:ℝ) at h
  have hc:=ZhT G A b (C.root_mem b hb)
  have hpos : 0< A.card:=Finset.card_pos.mpr ⟨b,C.root_mem b hb⟩
  have he : (C.ZbB G b).card+(C.ZbE G b).card+1=A.card:=by
    change ((ZcR G A).erase b).card+(ZhP G A b).card+1=A.card
    omega
  have he' : ((C.ZbB G b).card:ℝ)+((C.ZbE G b).card:ℝ)+1=A.card:=by exact_mod_cast he
  unfold Zac.Ziz Branch.y Branch.dR Branch.uR CutArithmetic.T
  simp only [Nat.cast_add,Nat.cast_one]
  unfold X at h
  nlinarith
theorem Zac.Ziy {T B : Finset V} (C : Zac G T B)
    {b : V} (hb : b∈C.active G) (H : ℝ) (hH : ((Zlx G (C.sets b) b).card:ℝ)≤ H) :
    1≤(C.Ziz G b).u ∧ 1≤(C.Ziz G b).d ∧ (C.Ziz G b).y+1≤ H :=
  ⟨C.ZhZ G hb,by simp [Zac.Ziz],(C.ZlM G (C.ZaC G hb)).trans hH⟩
set_option maxHeartbeats 2000000 in
theorem Zac.Zcf {T B : Finset V} (C : Zac G T B) {b : V} (hb : b∈C.active G) :
    0≤(C.Ziz G b).y ∧ (C.Ziz G b).y≤((C.Zci G b).card:ℝ):=by
  have h₁:=C.ZlM G (C.ZaC G hb)
  have hroot : 1≤(Zlx G (C.sets b) b).card:=by
    have hc:=ZlE G (C.connected b (C.ZaC G hb)) (C.root_mem b (C.ZaC G hb))
    have hpos : 0<(C.sets b).card:=Finset.card_pos.mpr ⟨b,C.root_mem b (C.ZaC G hb)⟩
    omega
  have h₂:=ZbH (C.Ziz G b) (C.ZhZ G hb) (by simp [Zac.Ziz])
  have h₃:=C.Zce G (C.ZaC G hb)
  refine ⟨by linarith [h₂.2.2.2.2,h₂.2.1],?_⟩
  rw [h₃,Nat.cast_sub hroot,Nat.cast_one]
  linarith
set_option maxHeartbeats 2000000 in
theorem Zac.ZnQ {U B : Finset V} (C : Zac G U B)
    (hB : Zay G B) (hB3 : 3≤ B.card) (r : V) (hr : r∈B)
    (l : List V) (hl : l.Nodup) (hD : l.toFinset⊆(C.active G).erase r) :
    1+X (B.card:ℝ)+(Q B.card:ℝ)*sm l (fun b=>(C.Ziz G b).y)+
      ((B.card:ℝ)-2)*pprod l (fun b=>(C.Ziz G b).y)+
      ((B.card:ℝ)-3)*qprod l (fun b=>(C.Ziz G b).y) ≤
        ((Zlx G (C.rest G r) r).card:ℝ):=by
  let y:=fun b=>(C.Ziz G b).y
  let R : ℝ:=(Zlx G (C.rest G r) r).card
  let f : Finset V→ℝ:=fun J=>((Zcx G B (insert r J)).card:ℝ)*∏ b∈J,((C.Zci G b).card:ℝ)
  have hf : ∀ J,0≤ f J:=by intro J; dsimp [f]; positivity
  have hD' : l.toFinset⊆B.erase r:=by
    intro b hb
    obtain ⟨hne,hba⟩:=Finset.mem_erase.mp (hD hb)
    exact Finset.mem_erase.mpr ⟨hne,C.ZaC G hba⟩
  have hmem (b : V) (hb : b∈l) : b≠r ∧ b∈C.active G ∧ b∈B:=by
    obtain ⟨hne,hba⟩:=Finset.mem_erase.mp (hD (List.mem_toFinset.mpr hb))
    exact ⟨hne,hba,C.ZaC G hba⟩
  have hY (b : V) (hb : b∈l) : 0≤ y b ∧ y b≤((C.Zci G b).card:ℝ):=C.Zcf G (hmem b hb).2.1
  have hn : (3:ℝ)≤ B.card:=by exact_mod_cast hB3
  have hweighted : ∑ J∈l.toFinset.powerset,f J≤ R:=by
    have h:=C.ZnP G r l.toFinset hD'
    have hh : ((∑ J∈l.toFinset.powerset,(Zcx G B (insert r J)).card*∏ b∈J,(C.Zci G b).card:ℕ):ℝ)≤ R:=by dsimp [R]; exact_mod_cast h
    push_cast at hh
    exact hh
  have hsum:=Zjj l hl f hf
  have h0 : 1+X (B.card:ℝ)≤ f ∅:=by
    have hrB:=hB.ZlH G (by omega) hr
    have hh : (B.card:ℝ)*((B.card:ℕ)-1:ℕ)+2≤ 2*((Zlx G B r).card:ℝ):=by exact_mod_cast hrB
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
    dsimp [f]
    rw [ZcB G,mul_one]
    unfold X
    nlinarith
  have h1 : sm l (fun b=>(Q B.card:ℝ)*y b)≤ sm l (fun b=>f {b}):=by
    apply Zmm
    intro b hb
    have h:=hB.Zgf G (by omega) hr (hmem b hb).2.2 (hmem b hb).1.symm
    have h' : (Q B.card:ℝ)≤(Zge G B r b).card:=by unfold Q; exact_mod_cast h
    dsimp [f]
    rw [ZcA G,Finset.prod_singleton]
    exact mul_le_mul h' (hY b hb).2 (hY b hb).1 (by positivity)
  have h2 : ps l (fun a b=>((B.card:ℝ)-2)*(y a*y b))≤ ps l (fun a b=>f {a,b}):=by
    apply ZjH l hl
    intro a ha b hb hab
    have ha':=hmem a ha
    have hb':=hmem b hb
    let J : Finset V:={r,a,b}
    have hJ : J⊆B:=by intro x hx; simp only [J,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> tauto
    have hJC : J.card=3:=by simp [J,ha'.1.symm,hb'.1.symm,hab,Finset.card_insert_of_notMem]
    have h:=hB.Zcy G hJ
    rw [Finset.card_sdiff_of_subset hJ,hJC] at h
    have h' : (B.card:ℝ)-2≤(Zcx G B J).card:=by
      have hh : ((B.card-3:ℕ):ℝ)+1≤(Zcx G B J).card:=by exact_mod_cast h
      rw [Nat.cast_sub hB3] at hh; norm_num at hh; linarith
    have hy:=mul_le_mul (hY a ha).2 (hY b hb).2 (hY b hb).1 (by positivity)
    dsimp [f]
    rw [Finset.prod_insert (by simp [hab]),Finset.prod_singleton]
    exact mul_le_mul h' hy (mul_nonneg (hY a ha).1 (hY b hb).1) (by positivity)
  have h3 : qs l (fun a b c=>((B.card:ℝ)-3)*(y a*y b*y c))≤ qs l (fun a b c=>f {a,b,c}):=by
    apply ZjS l hl
    intro a ha b hb c hc hab hac hbc
    have ha':=hmem a ha
    have hb':=hmem b hb
    have hc':=hmem c hc
    let J : Finset V:={r,a,b,c}
    have hJ : J⊆B:=by intro x hx; simp only [J,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> tauto
    have hJC : J.card=4:=by simp [J,ha'.1.symm,hb'.1.symm,hc'.1.symm,hab,hac,hbc,Finset.card_insert_of_notMem]
    have hB4 : 4≤ B.card:=by have hh:=Finset.card_le_card hJ; omega
    have h:=hB.Zcy G hJ
    rw [Finset.card_sdiff_of_subset hJ,hJC] at h
    have h' : (B.card:ℝ)-3≤(Zcx G B J).card:=by
      have hh : ((B.card-4:ℕ):ℝ)+1≤(Zcx G B J).card:=by exact_mod_cast h
      rw [Nat.cast_sub hB4] at hh; norm_num at hh; linarith
    have hy:=mul_le_mul (hY a ha).2 (hY b hb).2 (hY b hb).1 (by positivity)
    have hy':=mul_le_mul hy (hY c hc).2 (hY c hc).1 (by positivity)
    dsimp [f]
    rw [Finset.prod_insert (by simp [hab,hac]),Finset.prod_insert (by simp [hbc]),Finset.prod_singleton]
    have hyy : y a*y b*y c≤((C.Zci G a).card:ℝ)*(((C.Zci G b).card:ℝ)*((C.Zci G c).card:ℝ)):=by nlinarith [hy']
    exact mul_le_mul h' hyy (mul_nonneg (mul_nonneg (hY a ha).1 (hY b hb).1) (hY c hc).1) (by positivity)
  rw [Zmn] at h1
  rw [ZjJ,←pprod] at h2
  rw [ZjU,←qprod] at h3
  change 1+X (B.card:ℝ)+(Q B.card:ℝ)*sm l y+((B.card:ℝ)-2)*pprod l y+((B.card:ℝ)-3)*qprod l y≤ R
  linarith
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical BigOperators
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem ZcY :
    (ZcR G Finset.univ).card+(ZhR G Finset.univ).card=Fintype.card V:=by
  unfold ZhR
  rw [Finset.card_sdiff_of_subset (ZcS G _),Finset.card_univ]
  have h:=Finset.card_le_card (ZcS G Finset.univ)
  rw [Finset.card_univ] at h
  omega
set_option maxHeartbeats 500000 in
theorem Zac.ZnJ {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hD : 3≤(C.active G).card) :
    ∃ (n' : ℕ) (K : SimpleGraph (Fin n')), n'< Fintype.card V ∧ K.Connected ∧
      1≤(ZcR K Finset.univ).card ∧
      (ZcR K Finset.univ).card≤ n'-2 ∧
      (ZhR K Finset.univ).card=(ZhR G Finset.univ).card ∧
      (ZcR K Finset.univ).card<(ZcR G Finset.univ).card ∧
      ∀ a b : ℕ, 2≤ a → 2≤ b → a+b=(ZhR G Finset.univ).card+2 →
        (ZbV ((ZcR G Finset.univ).card:ℝ) a b)-
          (ZbV ((ZcR K Finset.univ).card:ℝ) a b) <
          ((Zcj G Finset.univ).card:ℝ)-((Zcj K Finset.univ).card:ℝ):=by
  let D:=C.active G
  change 3≤ D.card at hD
  have hB3 : 3≤ B.card:=hD.trans (Finset.card_le_card (C.ZaC G))
  let hfun:=fun b=> (Zlx G (C.sets b) b).card
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image D hfun (Finset.card_pos.mp (by omega))
  have hiB:=C.ZaC G hi
  let A:=C.sets i
  let W:=C.rest G i
  let J:=D.erase i
  let l:=J.toList
  let L:=l.map (C.Ziz G)
  let t:=(B\D).card
  let r:=(C.ZbE G i).card
  let c:=(C.ZbB G i).card+1
  let d:=∑ b∈J, ((C.ZbB G b).card+1)
  let u:=∑ b∈J, (C.ZbE G b).card
  let e:=t+u
  let H:=hfun i
  let R:=(Zlx G W i).card
  let S:=(ZaY G W i).card
  have hl : l.Nodup:=Finset.nodup_toList _
  have hlf : l.toFinset=J:=Finset.toList_toFinset _
  have hlen : l.length=J.card:=Finset.length_toList _
  have hJcard : J.card+1=D.card:=by dsimp [J]; rw [Finset.card_erase_of_mem hi]; have h:=Finset.card_pos.mpr ⟨i,hi⟩; omega
  have hm : 2≤ L.length:=by simp [L,hlen]; omega
  have hLA : L.length=l.length:=List.length_map _
  have hBcard : B.card=t+L.length+1:=by
    have hh:=Finset.card_sdiff_add_card_eq_card (C.ZaC G)
    change t+D.card=B.card at hh
    omega
  have hC : (ZcR G Finset.univ).card=c+d:=by
    rw [C.Znj G hB (by omega)]
    change ∑ b∈D,((C.ZbB G b).card+1)=c+d
    rw [←Finset.sum_erase_add _ _ hi]
    dsimp [c,d,J]
    omega
  have hN : (ZhR G Finset.univ).card=r+e:=by
    rw [C.Znk G hB (by omega)]
    change t+∑ b∈D,(C.ZbE G b).card=r+e
    rw [←Finset.sum_erase_add _ _ hi]
    dsimp [e,u,r,J]; omega
  have ht : 1≤ r:=C.ZhZ G hi
  have hc : 1≤ c:=by dsimp [c]; omega
  have hAi : 2≤ A.card:=(Finset.mem_filter.mp hi).2
  have hAcard : A.card=c+r:=by
    have hh:=ZhT G A i (C.root_mem i hiB)
    change (C.ZbB G i).card+(C.ZbE G i).card=A.card-1 at hh
    dsimp [c,r]; omega
  have hsplit:=C.ZaM G hiB
  have hWcard : W.card=d+e+1:=by
    have hh:=hsplit.ZbO G
    change A.card+W.card=Fintype.card V+1 at hh
    have htotal:=ZcY G
    rw [hC,hN] at htotal
    omega
  have hgood : Good (H:ℝ) L:=by
    intro b hb
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hb
    have hxD:=(Finset.mem_erase.mp (show x∈J from List.mem_toFinset.mpr hx |> fun hh=>hlf ▸ hh)).2
    exact C.Ziy G hxD H (by have h:=hmax x hxD; exact_mod_cast h)
  have hsmD : sm L Branch.dR=(d:ℝ):=by
    rw [Zml,Zmk l hl,hlf]
    dsimp [Function.comp_def,Zac.Ziz,Branch.dR,d]
    push_cast <;> rfl
  have hsmU : sm L Branch.uR=(u:ℝ):=by
    rw [Zml,Zmk l hl,hlf]
    dsimp [Function.comp_def,Zac.Ziz,Branch.uR,u]
    push_cast <;> rfl
  have hd2 : 2≤ d:=by
    have hh:=(ZeM L (H:ℝ) hgood).2.2.1
    rw [hsmD] at hh
    exact hm.trans (by exact_mod_cast hh)
  have hu2 : 2≤ u:=by
    have hh:=(ZeM L (H:ℝ) hgood).1
    rw [hsmU] at hh
    exact hm.trans (by exact_mod_cast hh)
  have he2 : 2≤ e:=by dsimp [e]; omega
  have hH : (c:ℝ)+T (r:ℝ)≤ H:=by
    have h:=C.ZlM G hiB
    change (C.Ziz G i).y+1≤(H:ℝ) at h
    unfold Zac.Ziz Branch.y Branch.dR Branch.uR at h
    change (c:ℝ)+T (r:ℝ)-1+1≤(H:ℝ) at h
    linarith
  have hR : 1+T ((t:ℝ)+sm L Branch.uR)+sm L Branch.dR+E L t≤(R:ℝ):=by
    have hh:=C.ZnQ G hB hB3 i hiB l hl (by rw [hlf])
    change _≤(R:ℝ) at hh
    have hsmY : sm L Branch.y=sm l (fun b=>(C.Ziz G b).y):=by rw [Zml]; rfl
    have hpp : pprod L Branch.y=pprod l (fun b=>(C.Ziz G b).y):=by unfold pprod; rw [ZjF]
    have hqq : qprod L Branch.y=qprod l (fun b=>(C.Ziz G b).y):=by unfold qprod; rw [ZjQ]
    rw [←hsmY,←hpp,←hqq] at hh
    rw [Zai]
    have hBc : (B.card:ℝ)=(t:ℝ)+(L.length:ℝ)+1:=by exact_mod_cast hBcard
    rw [show t+L.length+1=B.card by omega]
    rw [←hBc,show (t:ℝ)+(L.length:ℝ)-1=(B.card:ℝ)-2 by linarith,show (t:ℝ)+(L.length:ℝ)-2=(B.card:ℝ)-3 by linarith]
    linarith only [hh]
  have hS : T (sm L Branch.dR+(t:ℝ)+sm L Branch.uR)≤(S:ℝ):=by
    have hconn:=C.Zkv G hB i hiB
    have hh:=Zcn G (W.erase i) hconn
    have hiW:=C.Zku G i hiB
    rw [Finset.card_erase_of_mem hiW] at hh
    have hW : W.card-1=d+e:=by omega
    rw [hW] at hh
    have hs : S=(Zcj G (W.erase i)).card:=by dsimp [S]; rw [Zbe]
    rw [←hs] at hh
    have hh' : ((d+e:ℕ):ℝ)*((d+e+1:ℕ):ℝ)≤ 2*(S:ℝ):=by exact_mod_cast hh
    rw [hsmD,hsmU]
    push_cast at hh'
    dsimp [e] at hh'
    push_cast at hh'
    unfold T; nlinarith
  have hgain:=ZnI L H r t c R S hgood hm ht (by exact_mod_cast hc) hH hR hS
  rw [hsmU,hsmD] at hgain
  have heR : (e:ℝ)=(t:ℝ)+(u:ℝ):=by dsimp [e]; push_cast <;> rfl
  rw [←heR,show (r:ℝ)+t+u-1=(r:ℝ)+e-1 by rw [heR]; ring] at hgain
  let iA : ↥(A:Set V):=⟨i,C.root_mem i hiB⟩
  let G₀:=G.induce (A:Set V)
  let K₀:=ZeT G₀ iA (Zen (e+1))
  have hG₀ : G₀.Connected:=C.connected i hiB
  have hK₀ : K₀.Connected:=Zfk G₀ iA _ hG₀ (ZeC (by omega))
  let n':=Fintype.card (↥(A:Set V)⊕Fin (e+1-1))
  let eq:=Fintype.equivFin (↥(A:Set V)⊕Fin (e+1-1))
  let K:=K₀.map eq
  let iso:=SimpleGraph.Iso.map eq K₀
  have hn' : n'=A.card+e:=by
    dsimp [n']; rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  have hKcut : (ZcR K Finset.univ).card=c:=by
    rw [ZfW iso]
    have hh:=Zfm G₀ iA (Zen (e+1)) hG₀ (ZeC (by omega))
      (by rw [show Fintype.card ↥(A:Set V)=A.card from Fintype.card_coe A]; exact hAi) (by simp; omega)
    rw [ZeD (by omega)] at hh
    change (ZcR K₀ Finset.univ).card=((ZcR G₀ Finset.univ).erase iA).card+0+1 at hh
    rw [Zfy G A iA] at hh
    exact hh.trans (by simp [c,Zac.ZbB,iA,A])
  have hKnoncut : (ZhR K Finset.univ).card=r+e:=by
    have hh:=ZcY K
    rw [Fintype.card_fin,hKcut] at hh
    change c+(ZhR K Finset.univ).card=n' at hh
    rw [hn',hAcard] at hh
    omega
  have hNtotal:=ZcY G
  rw [hC,hN] at hNtotal
  have hsmall : n'< Fintype.card V:=by omega
  refine ⟨n',K,hsmall,iso.connected_iff.mp hK₀,by omega,by omega,by omega,by omega,?_⟩
  intro a b ha hb hab
  have hcount:=hsplit.ZcQ G
  change (Zcj G Finset.univ).card=(ZaY G A i).card+S+H*R at hcount
  have hcount' : ((Zcj G Finset.univ).card:ℝ)=((ZaY G A i).card:ℝ)+S+(H:ℝ)*R:=by exact_mod_cast hcount
  have hKcount:=Zfl G₀ iA (Zen (e+1))
  have hrootA : (Zlx G₀ Finset.univ iA).card=H:=ZfG G A iA
  have havoidA : (ZaY G₀ Finset.univ iA).card=(ZaY G A i).card:=by
    have h₁:=ZbN G₀ Finset.univ iA
    have h₂:=ZbN G A i
    rw [Zfv G A,hrootA] at h₁
    change (Zcj G A).card=(ZaY G A i).card+H at h₂
    omega
  have hKcount' : ((Zcj K Finset.univ).card:ℝ)=((ZaY G A i).card:ℝ)+
      X ((e+1:ℕ):ℝ)-delta ((e+1:ℕ):ℝ)+(H:ℝ)*(1+X ((e+1:ℕ):ℝ)):=by
    rw [ZfU iso]
    rw [hrootA,havoidA] at hKcount
    have hh : ((Zcj K₀ Finset.univ).card:ℝ)=((ZaY G A i).card:ℝ)+
      ((ZaY (Zen (e+1)) Finset.univ none).card:ℝ)+(H:ℝ)*((Zlx (Zen (e+1)) Finset.univ none).card:ℝ):=by exact_mod_cast hKcount
    rw [ZeB (by omega),ZeF (by omega)] at hh
    linarith
  have hX : X ((e+1:ℕ):ℝ)=T (e:ℝ):=by unfold X T; push_cast; ring
  rw [hX] at hKcount'
  have hδ:=Zdb ((e+1:ℕ):ℝ)
  rw [hN] at hab
  have hab' : (a:ℝ)+(b:ℝ)=(r:ℝ)+e+2:=by exact_mod_cast hab
  have hinc:=ZbX (c:ℝ) (d:ℝ) a b ((r:ℝ)+e) (Nat.cast_nonneg d) (by exact_mod_cast ha) (by exact_mod_cast hb) (by linarith only [hab'])
  rw [hC,hKcut,Nat.cast_add]
  linarith only [hinc,hgain,hKcount',hcount',hδ.1]
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Zan (r : V):=↥((Finset.univ:Finset V).erase r:Set V)
def Zlr (r : V) : Option (Zan r)→V
  | none=>r
  | some x=>x.val
set_option maxHeartbeats 2000000 in
def Zlq (r : V) : Option (Zan r)≃V :=
  Equiv.ofBijective (Zlr r) ⟨by
    intro x y h
    rcases x with _|x <;> rcases y with _|y
    · rfl
    · exact ((Finset.mem_erase.mp y.property).1 h.symm).elim
    · exact ((Finset.mem_erase.mp x.property).1 h).elim
    · exact congrArg some (Subtype.ext h),by
    intro x
    by_cases hx : x=r
    · exact ⟨none,hx.symm⟩
    · exact ⟨some ⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩⟩,rfl⟩⟩
def Zls (G : SimpleGraph V) (r : V) : SimpleGraph (Option (Zan r)) :=
  G.comap (Zlq r)
def Zlt (G : SimpleGraph V) (r : V) : Zls G r ≃g G :=
  SimpleGraph.Iso.comap (Zlq r) G
theorem Zlw (G : SimpleGraph V) (r : V) :
    (Zlx (Zls G r) Finset.univ none).card=(Zlx G Finset.univ r).card :=
  (ZfZ (Zlt G r) none).symm
theorem Zlu (G : SimpleGraph V) (r : V) :
    (ZaY (Zls G r) Finset.univ none).card=(ZaY G Finset.univ r).card :=
  (ZfT (Zlt G r) none).symm
theorem Zlv (G : SimpleGraph V) (r : V) :
    ((ZcR (Zls G r) Finset.univ).erase none).card=((ZcR G Finset.univ).erase r).card :=
  (ZfX (Zlt G r) none).symm
theorem Zil (r : V) : Fintype.card (Zan r)=Fintype.card V-1:=by
  have h : Fintype.card (Zan r)=((Finset.univ:Finset V).erase r).card:=Fintype.card_coe _
  rw [h,Finset.card_erase_of_mem (Finset.mem_univ r),Finset.card_univ]
variable (G : SimpleGraph V)
theorem Zfu (B : Finset V) (r : ↥(B:Set V)) :
    (ZaY (G.induce (B:Set V)) Finset.univ r).card=(ZaY G B r.val).card:=by
  have h₁:=ZbN (G.induce (B:Set V)) Finset.univ r
  rw [Zfv G B,ZfG G B r] at h₁
  have h₂:=ZbN G B r.val
  omega
set_option maxHeartbeats 2000000 in
theorem Split.ZjZ {A B : Finset V} {r u : V} (h : Split G A B r)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) (hu : u∈B)
    (hcut : (r∈ZcR G B ↔ u∈ZcR G B))
    (hroot : (Zlx G B u).card<(Zlx G B r).card) :
    ∃ K : SimpleGraph V, K.Connected ∧ (ZcR K Finset.univ).card=(ZcR G Finset.univ).card ∧
      (Zcj K Finset.univ).card<(Zcj G Finset.univ).card:=by
  let rA : ↥(A:Set V):=⟨r,h.ZlL G⟩
  let uB : ↥(B:Set V):=⟨u,hu⟩
  let P:=G.induce (B:Set V)
  let Q:=Zls (G.induce (A:Set V)) rA
  let K₀:=ZeT P uB Q
  have hQ : Q.Connected:=(Zlt (G.induce (A:Set V)) rA).connected_iff.mpr hA
  have hK₀:=Zfk P uB Q hB hQ
  have hAcard : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  have hBcard : Fintype.card ↥(B:Set V)=B.card:=Fintype.card_coe B
  have hs:=h.ZbO G
  have hKcard : Fintype.card (↥(B:Set V)⊕Zan rA)=Fintype.card V:=by
    rw [Fintype.card_sum,Zil rA,hAcard,hBcard]; omega
  let e:=Fintype.equivOfCardEq hKcard
  let K:=K₀.map e
  let iso:=SimpleGraph.Iso.map e K₀
  have hPcut : ((ZcR P Finset.univ).erase uB).card=((ZcR G B).erase u).card:=Zfy G B uB
  have hQcut : ((ZcR Q Finset.univ).erase none).card=((ZcR G A).erase r).card:=by
    rw [show Q=Zls (G.induce (A:Set V)) rA from rfl,Zlv,Zfy]
  have hKcut:=Zfm P uB Q hB hQ (by rwa [hBcard]) (by rw [Zil,hAcard]; omega)
  rw [hPcut,hQcut] at hKcut
  have hecut : ((ZcR G B).erase u).card=((ZcR G B).erase r).card:=by
    by_cases hr : r∈ZcR G B
    · rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem (hcut.mp hr)]
    · rw [Finset.erase_eq_of_notMem hr,Finset.erase_eq_of_notMem (fun hu=>hr (hcut.mpr hu))]
  rw [hecut] at hKcut
  have hGcut:=h.ZcT G hA hB hA2 hB2
  have hKcut' : (ZcR K Finset.univ).card=(ZcR G Finset.univ).card:=by
    rw [ZfW iso,hKcut,hGcut]
    omega
  refine ⟨K,iso.connected_iff.mp hK₀,hKcut',?_⟩
  have hPr : (Zlx P Finset.univ uB).card=(Zlx G B u).card:=ZfG G B uB
  have hPs : (ZaY P Finset.univ uB).card=(ZaY G B u).card:=Zfu G B uB
  have hQr : (Zlx Q Finset.univ none).card=(Zlx G A r).card:=by
    rw [show Q=Zls (G.induce (A:Set V)) rA from rfl,Zlw,ZfG]
  have hQs : (ZaY Q Finset.univ none).card=(ZaY G A r).card:=by
    rw [show Q=Zls (G.induce (A:Set V)) rA from rfl,Zlu,Zfu]
  have hKcount:=Zfl P uB Q
  rw [hPr,hPs,hQr,hQs] at hKcount
  have hGcount:=h.ZcQ G
  have hrB:=ZbN G B r
  have huB:=ZbN G B u
  have hAroot:=ZlE G hA (h.ZlL G)
  have hAroot2 : 2≤(Zlx G A r).card:=hA2.trans hAroot
  have hprod:=Nat.mul_lt_mul_of_pos_right hroot (by omega : 0<(Zlx G A r).card-1)
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,mul_one,mul_one] at hprod
  have hprod' : (Zlx G B u).card*(Zlx G A r).card+(Zlx G B r).card<
      (Zlx G B r).card*(Zlx G A r).card+(Zlx G B u).card:=by
    have hle1:=Nat.le_mul_of_pos_right (Zlx G B u).card (by omega : 0<(Zlx G A r).card)
    have hle2:=Nat.le_mul_of_pos_right (Zlx G B r).card (by omega : 0<(Zlx G A r).card)
    omega
  rw [ZfU iso,hKcount,hGcount]
  rw [Nat.mul_comm (Zlx G A r).card (Zlx G B r).card]
  omega
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1500000 in
def Split.ZeS {A B : Finset V} {r : V} (h : Split G A B r) :
    (↥(A:Set V)⊕Zan (⟨r,h.ZlT G⟩:↥(B:Set V))) ≃ V where
  toFun
    | Sum.inl x => x.val
    | Sum.inr y => y.val.val
  invFun x :=
    if hx : x∈A then Sum.inl ⟨x,hx⟩ else
      Sum.inr ⟨⟨x,(h.mem_or G x).resolve_left hx⟩,
        Finset.mem_erase.mpr ⟨fun he=>hx (by have hh : x=r:=congrArg Subtype.val he; rw [hh]; exact h.ZlL G),Finset.mem_univ _⟩⟩
  left_inv:=by
    rintro (x|y)
    · simp [x.property]
    · have hn : y.val.val∉A:=by
        intro ha
        have he:=h.Zdi G ha y.val.property
        exact (Finset.mem_erase.mp y.property).1 (Subtype.ext he)
      simp only [dif_neg hn]
  right_inv:=by intro x; by_cases hx : x∈A <;> simp [hx]
set_option maxHeartbeats 1500000 in
def Split.ZeU {A B : Finset V} {r : V} (h : Split G A B r) :
    ZeT (G.induce (A:Set V)) ⟨r,h.ZlL G⟩
      (Zls (G.induce (B:Set V)) ⟨r,h.ZlT G⟩) ≃g G where
  toEquiv:=h.ZeS G
  map_rel_iff':=by
    rintro (x|x) (y|y)
    · rfl
    · change G.Adj x.val y.val.val ↔ (x=⟨r,h.ZlL G⟩ ∧ G.Adj r y.val.val)
      constructor
      · intro ha
        have hyn : y.val.val≠r:=fun he=>(Finset.mem_erase.mp y.property).1 (Subtype.ext he)
        have hx : x.val=r:=by
          by_contra hn
          exact h.nocross x.val x.property y.val.val y.val.property hn hyn ha
        exact ⟨Subtype.ext hx,hx ▸ ha⟩
      · rintro ⟨he,ha⟩
        subst x; exact ha
    · change G.Adj x.val.val y.val ↔ (y=⟨r,h.ZlL G⟩ ∧ G.Adj x.val.val r)
      constructor
      · intro ha
        have hxn : x.val.val≠r:=fun he=>(Finset.mem_erase.mp x.property).1 (Subtype.ext he)
        have hy : y.val=r:=by
          by_contra hn
          exact h.nocross y.val y.property x.val.val x.val.property hn hxn ha.symm
        exact ⟨Subtype.ext hy,hy ▸ ha⟩
      · rintro ⟨he,ha⟩
        subst y; exact ha
    · rfl
theorem Split.ZeV {A B : Finset V} {r : V} (h : Split G A B r) :
    h.ZeU G (Sum.inl ⟨r,h.ZlL G⟩)=r:=rfl
variable {W X Y Z : Type*} [Fintype W] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq W] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
set_option maxHeartbeats 1500000 in
def ZeR {P : SimpleGraph V} {P' : SimpleGraph W} {Q : SimpleGraph (Option X)} {Q' : SimpleGraph (Option Y)}
    (e : P ≃g P') (f : Q ≃g Q') (r : V) (r' : W) (he : e r=r') (hf : f none=none) :
    ZeT P r Q ≃g ZeT P' r' Q':=by
  let g : X≃Y:={
    toFun:=fun x => (f (some x)).get (by exact Option.isSome_iff_ne_none.mpr (fun hh=>Option.some_ne_none x (f.toEquiv.injective (hh.trans hf.symm))))
    invFun:=fun y => (f.symm (some y)).get (by
      apply Option.isSome_iff_ne_none.mpr
      intro hh
      have he':=congrArg f hh
      rw [show f (f.symm (some y))=some y from f.toEquiv.apply_symm_apply _,hf] at he'
      exact Option.some_ne_none _ he')
    left_inv:=by
      intro x
      have hh : ∃ y,f (some x)=some y:=Option.ne_none_iff_exists'.mp (fun hh=>Option.some_ne_none x (f.toEquiv.injective (hh.trans hf.symm)))
      obtain ⟨y,hy⟩:=hh
      simp only [hy,Option.get_some]
      have hz : f.symm (some y)=some x:=by rw [←hy]; exact f.toEquiv.symm_apply_apply _
      simp [hz]
    right_inv:=by
      intro y
      have hh : ∃ x,f.symm (some y)=some x:=by
        apply Option.ne_none_iff_exists'.mp
        intro hh
        have h:=congrArg f hh
        rw [show f (f.symm (some y))=some y from f.toEquiv.apply_symm_apply _,hf] at h
        exact Option.some_ne_none _ h
      obtain ⟨x,hx⟩:=hh
      simp only [hx,Option.get_some]
      have hz : f (some x)=some y:=by rw [←hx]; exact f.toEquiv.apply_symm_apply _
      simp [hz] }
  have hg (x : X) : f (some x)=some (g x):=by
    change f (some x)=some ((f (some x)).get _)
    exact (Option.some_get _).symm
  refine {toEquiv:=Equiv.sumCongr e.toEquiv g,map_rel_iff':=?_}
  rintro (x|x) (y|y)
  · exact e.map_rel_iff
  · change (e x=r' ∧ Q'.Adj none (some (g y))) ↔ (x=r ∧ Q.Adj none (some y))
    rw [←he,←hg,←hf,f.map_rel_iff]
    exact and_congr (by exact ⟨fun h=>e.toEquiv.injective h,congrArg e⟩) Iff.rfl
  · change (e y=r' ∧ Q'.Adj (some (g x)) none) ↔ (y=r ∧ Q.Adj (some x) none)
    rw [←he,←hg,←hf,f.map_rel_iff]
    exact and_congr (by exact ⟨fun h=>e.toEquiv.injective h,congrArg e⟩) Iff.rfl
  · change Q'.Adj (some (g x)) (some (g y)) ↔ Q.Adj (some x) (some y)
    rw [←hg,←hg,f.map_rel_iff]
def Zlo {P : SimpleGraph V} {P' : SimpleGraph W} (e : P ≃g P')
    (r : V) (s : W) (he : e r=s) : Zls P r ≃g Zls P' s :=
  ((Zlt P r).trans e).trans (Zlt P' s).symm
theorem Zlp {P : SimpleGraph V} {P' : SimpleGraph W} (e : P ≃g P')
    (r : V) (s : W) (he : e r=s) : Zlo e r s he none=none:=by
  apply (Zlt P' s).toEquiv.injective
  change (Zlt P' s) ((Zlt P' s).symm (e ((Zlt P r) none)))=s
  rw [show (Zlt P' s) ((Zlt P' s).symm (e ((Zlt P r) none)))=e ((Zlt P r) none) from (Zlt P' s).toEquiv.apply_symm_apply _]
  exact he
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
def Zjp (a : ℕ) : Zjn a 0 ≃g Zen a where
  toEquiv:={
    toFun:=fun x=>match x with | Sum.inl _=>none | Sum.inr p=>some p
    invFun:=fun p=>match p with | none=>Sum.inl ⟨0,by decide⟩ | some p=>Sum.inr p
    left_inv:=by
      rintro (x|x)
      · have h : x=⟨0,by decide⟩:=Fin.ext (by have hh:=x.isLt; omega); rw [h]
      · rfl
    right_inv:=by rintro (_|x) <;> rfl }
  map_rel_iff':=by
    rintro (x|x) (y|y)
    · change (Zen a).Adj none none ↔ (pathGraph 1).Adj x y
      have he : x=y:=Fin.ext (by have hx:=x.isLt; have hy:=y.isLt; omega)
      rw [he]; simp
    · change (Zen a).Adj none (some y) ↔ x=⟨0,by decide⟩ ∧ (Zen a).Adj none (some y)
      have he : x=(⟨0,by decide⟩:Fin 1):=Fin.ext (by have hx:=x.isLt; omega)
      simp [he]
    · change (Zen a).Adj (some x) none ↔ y=⟨0,by decide⟩ ∧ (Zen a).Adj (some x) none
      have he : y=(⟨0,by decide⟩:Fin 1):=Fin.ext (by have hy:=y.isLt; omega)
      simp [he]
    · rfl
set_option maxHeartbeats 2000000 in
theorem Zjt {a l : ℕ} (ha : 2≤ a) :
    ((ZcR (Zjn a l) Finset.univ).erase (Zjo a l)).card=l:=by
  cases l with
  | zero =>
    have h:=ZfX (Zjp a) (Zjo a 0)
    change ((ZcR (Zen a) Finset.univ).erase none).card=((ZcR (Zjn a 0) Finset.univ).erase (Zjo a 0)).card at h
    rw [ZeD (by omega)] at h
    exact h.symm
  | succ l => exact Zjs ha (by omega)
theorem ZbY (a c b : ℕ) (hc : 0 < c) (ha : 2≤ a) (hb : 2≤ b) :
    (ZbT a c b hc).Connected:=by
  apply (ZbQ a c b hc).connected_iff.mp
  unfold ZbR
  apply Zfk
  · exact Zfk _ _ _ (by cases c with | zero => omega | succ n => exact pathGraph_connected n) (ZeC (by omega))
  · exact ZeC (by omega)
set_option maxHeartbeats 2000000 in
theorem Zca (a c b : ℕ) (hc : 0 < c) (ha : 2≤ a) (hb : 2≤ b) :
    (ZcR (ZbT a c b hc) Finset.univ).card=c:=by
  rw [ZfW (ZbQ a c b hc)]
  have hC : (pathGraph c).Connected:=by cases c with | zero => omega | succ n => exact pathGraph_connected n
  let P:=ZeT (pathGraph c) ⟨0,hc⟩ (Zen a)
  let r : Fin c⊕Fin (a-1):=Sum.inl ⟨c-1,by omega⟩
  have hp : P.Connected:=Zfk _ _ _ hC (ZeC (by omega))
  have hcut:=Zfm P r (Zen b) hp (ZeC (by omega)) (by simp; omega) (by simp; omega)
  have hP : ((ZcR P Finset.univ).erase r).card=c-1:=by
    let Q (d : ℕ) (hd : 0 < d) : Prop :=
      ((ZcR (ZeT (pathGraph d) ⟨0,hd⟩ (Zen a)) Finset.univ).erase (Sum.inl ⟨d-1,by omega⟩)).card=d-1
    have he : c-1+1=c:=by omega
    have hq : Q (c-1+1) (by omega):=by
      simpa only [Q,Nat.add_sub_cancel,Zjn,Zjo] using Zjt (a:=a) (l:=c-1) ha
    have hh : ∀ d (hd : d=c-1+1), ∀ hd' : 0 < d, Q d hd':=by intro d hd hd'; subst d; exact hq
    exact hh c he.symm hc
  change (ZcR (ZeT P r (Zen b)) Finset.univ).card=c
  rw [hcut,hP,ZeD (by omega)]
  omega
theorem Zcd (a c b : ℕ) (ha : 2≤ a) (hb : 2≤ b) :
    Fintype.card (Fin c⊕(Fin (a-1)⊕Fin (b-1)))=a+b+c-2:=by simp; omega
set_option maxHeartbeats 2000000 in
theorem Zcb {V : Type} [Fintype V] [DecidableEq V] (a c b : ℕ) (hc : 0 < c) (ha : 2≤ a) (hb : 2≤ b)
    (hsize : Fintype.card V=a+b+c-2) :
    ∃ K : SimpleGraph V,K.Connected ∧ (ZcR K Finset.univ).card=c ∧
      ((Zcj K Finset.univ).card:ℝ)=ZbV c a b:=by
  let P:=ZbT a c b hc
  let e : V≃(Fin c⊕(Fin (a-1)⊕Fin (b-1))):=Fintype.equivOfCardEq (hsize.trans (Zcd a c b ha hb).symm)
  let K:=P.comap e
  let iso : K≃g P:=SimpleGraph.Iso.comap e P
  exact ⟨K,iso.connected_iff.mpr (ZbY a c b hc ha hb),
    (ZfW iso).symm.trans (Zca a c b hc ha hb),
    by rw [←ZfU iso,ZbZ a c b hc (by omega) (by omega)]⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
def ZkM {n : ℕ} (k : Fin n) (i : Fin n) : Fin n :=
  ⟨if i.val+k.val< n then i.val+k.val else i.val+k.val-n,by have hi:=i.isLt; have hk:=k.isLt; split <;> omega⟩
set_option maxHeartbeats 1000000 in
theorem ZkN {n : ℕ} (k : Fin n) : Function.Injective (ZkM k):=by
  intro x y h
  have hx:=x.isLt
  have hy:=y.isLt
  have hk:=k.isLt
  apply Fin.ext
  have hh:=congrArg Fin.val h
  change (if x.val+k.val< n then x.val+k.val else x.val+k.val-n)=(if y.val+k.val< n then y.val+k.val else y.val+k.val-n) at hh
  split_ifs at hh <;> omega
def ZkL {n : ℕ} (k : Fin n) : Fin n≃Fin n :=
  Equiv.ofBijective (ZkM k) ⟨ZkN k,Finite.surjective_of_injective (ZkN k)⟩
set_option maxHeartbeats 1000000 in
def ZkK {n : ℕ} (hn : 2≤ n) (k : Fin n) : ZkJ n ≃g ZkJ n where
  toEquiv:=ZkL k
  map_rel_iff':=by
    intro x y
    change (ZkJ n).Adj (ZkM k x) (ZkM k y) ↔ (ZkJ n).Adj x y
    rw [ZkQ,ZkQ]
    have hx:=x.isLt
    have hy:=y.isLt
    have hk:=k.isLt
    have he : ZkM k x≠ZkM k y ↔ x≠y:=⟨fun h he=>h (congrArg _ he),fun h he=>h (ZkN k he)⟩
    by_cases hxy : x=y
    · subst y
      simp
    have hfxy : ZkM k x≠ZkM k y:=he.mpr hxy
    rw [he]
    simp only [ne_eq,hxy,not_false_eq_true,and_true]
    simp only [ZkM,Fin.val_mk]
    split_ifs <;> omega
theorem ZkO {n : ℕ} (hn : 2≤ n) (k : Fin n) :
    ZkK hn k ⟨0,by omega⟩=k:=by
  apply Fin.ext
  change (if 0+k.val< n then 0+k.val else 0+k.val-n)=k.val
  rw [if_pos (by simpa using k.isLt)]
  simp
theorem Zld {n : ℕ} (hn : 2≤ n) (k : Fin n) :
    2*(Zlx (ZkJ n) Finset.univ k).card=n*(n-1)+2:=by
  have h:=ZfZ (ZkK hn k) ⟨0,by omega⟩
  rw [ZkO hn k] at h
  rw [h,Zlc (by omega)]
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zac.Zne {T B : Finset V} (C : Zac G T B) :
    Finset (Zaa V) :=
  (C.active G).powerset.sigma fun J=>(Zcx G B J) ×ˢ (J.pi (C.Zci G))
def ZcD (B : Finset V) : Finset (Finset V) :=
  (Zcj G Finset.univ).filter fun S=>(S∩B).Nonempty
set_option maxHeartbeats 2500000 in
theorem Zac.Znf {T B : Finset V} (C : Zac G T B) :
    Set.InjOn ZaT (C.Zne G:Set (Zaa V)):=by
  rintro ⟨J,S,p⟩ h₁ ⟨K,Q,q⟩ h₂ he
  change ZaN J S p=ZaN K Q q at he
  change (⟨J,(S,p)⟩:Zaa V)∈C.Zne G at h₁
  change (⟨K,(Q,q)⟩:Zaa V)∈C.Zne G at h₂
  rw [Zac.Zne,Finset.mem_sigma,Finset.mem_product] at h₁ h₂
  obtain ⟨_,hS,hp⟩:=h₁
  obtain ⟨_,hQ,hq⟩:=h₂
  change S∈Zcx G B J at hS
  change Q∈Zcx G B K at hQ
  change p∈J.pi (C.Zci G) at hp
  change q∈K.pi (C.Zci G) at hq
  obtain ⟨hS'',hJS⟩:=(Zho G).mp hS
  obtain ⟨hQ'',hKQ⟩:=(Zho G).mp hQ
  have hS':=(Zhn G).mp hS''
  have hQ':=(Zhn G).mp hQ''
  have hJ : J=K:=by
    ext b
    constructor
    · intro hb
      have hbB:=hS'.1 (hJS hb)
      rw [C.ZaR G hS'.1 hJS hp hbB] at hb
      rwa [he,←C.ZaR G hQ'.1 hKQ hq hbB] at hb
    · intro hb
      have hbB:=hQ'.1 (hKQ hb)
      rw [C.ZaR G hQ'.1 hKQ hq hbB] at hb
      rwa [←he,←C.ZaR G hS'.1 hJS hp hbB] at hb
  subst K
  have hSQ : S=Q:=by
    rw [←C.ZaP G hS'.1 hJS hp,he,C.ZaP G hQ'.1 hKQ hq]
  subst Q
  have hpq : p=q:=by
    funext b hb
    rw [←C.ZaO G hS'.1 hJS hp hb,he,C.ZaO G hQ'.1 hKQ hq hb]
  subst q
  rfl
set_option maxHeartbeats 2500000 in
theorem Zac.Zng {B : Finset V} (C : Zac G Finset.univ B) :
    (C.Zne G).image ZaT⊆ZcD G B:=by
  intro U hU
  obtain ⟨⟨J,S,p⟩,hd,rfl⟩:=Finset.mem_image.mp hU
  rw [Zac.Zne,Finset.mem_sigma,Finset.mem_product] at hd
  obtain ⟨_,hSp,hp⟩:=hd
  change S∈Zcx G B J at hSp
  change p∈J.pi (C.Zci G) at hp
  obtain ⟨hS,hJS⟩:=(Zho G).mp hSp
  obtain ⟨hSB,hSn,hSc⟩:=(Zhn G).mp hS
  have hcon : (G.induce (ZaN J S p:Set V)).Connected:=by
    unfold ZaN
    apply Zcw G S (ZiA J p) J hSc hJS
    intro b hb
    rw [ZiB hb]
    exact ⟨(C.Zch G hp b hb).2.2.2,(C.Zch G hp b hb).2.2.1⟩
  have hinter : ZaN J S p∩B=S:=C.ZaP G hSB hJS hp
  refine Finset.mem_filter.mpr ⟨(Zhn G).mpr ⟨Finset.subset_univ _,?_,hcon⟩,?_⟩
  · obtain ⟨r,hr⟩:=hSn
    exact ⟨r,Zhm.mpr (Or.inl hr)⟩
  · change (ZaN J S p∩B).Nonempty
    rwa [hinter]
set_option maxHeartbeats 2500000 in
theorem Zac.Znh {B : Finset V} (C : Zac G Finset.univ B) :
    ZcD G B⊆(C.Zne G).image ZaT:=by
  intro S hS
  obtain ⟨hS,hinter⟩:=Finset.mem_filter.mp hS
  obtain ⟨_,hne,hc⟩:=(Zhn G).mp hS
  obtain ⟨r,hr⟩:=hinter
  obtain ⟨hrS,hrB⟩:=Finset.mem_inter.mp hr
  let Q:=S∩B
  let J:=B.filter fun b=>∃ x∈S,x∈C.sets b ∧ x≠b
  have hJ : J⊆C.active G:=by
    intro b hb
    obtain ⟨hbB,x,hxS,hxC,hxb⟩:=Finset.mem_filter.mp hb
    have hb2 : 2≤(C.sets b).card:=by
      have hh:=Finset.card_le_card (show ({x,b}:Finset V)⊆C.sets b from Finset.insert_subset_iff.mpr ⟨hxC,Finset.singleton_subset_iff.mpr (C.root_mem b hbB)⟩)
      rw [Finset.card_pair hxb] at hh
      exact hh
    exact Finset.mem_filter.mpr ⟨hbB,hb2⟩
  have hJS : J⊆Q:=by
    intro b hb
    obtain ⟨hbB,x,hxS,hxC,hxb⟩:=Finset.mem_filter.mp hb
    exact Finset.mem_inter.mpr ⟨C.ZlP G hbB hxC hxS hrB hrS hc,hbB⟩
  let p : ∀ b∈J, Finset V:=fun b _=>S∩C.sets b
  have hp : p∈J.pi (C.Zci G):=by
    rw [Finset.mem_pi]
    intro b hb
    obtain ⟨hbB,x,hxS,hxC,hxb⟩:=Finset.mem_filter.mp hb
    have hbS:=(Finset.mem_inter.mp (hJS hb)).1
    have hbP : b∈p b hb:=Finset.mem_inter.mpr ⟨hbS,C.root_mem b hbB⟩
    have hxP : x∈p b hb:=Finset.mem_inter.mpr ⟨hxS,hxC⟩
    have hpN : p b hb≠{b}:=by intro he; rw [he] at hxP; exact hxb (Finset.mem_singleton.mp hxP)
    refine Finset.mem_erase.mpr ⟨hpN,(Zhx G).mpr ⟨⟨Finset.inter_subset_right,⟨b,hbP⟩,?_⟩,hbP⟩⟩
    exact (C.ZaM G hbB).Zcs G hbS hc
  have hQ : Q∈Zcx G B J :=
    (Zho G).mpr ⟨(Zhn G).mpr
      ⟨Finset.inter_subset_right,⟨r,hr⟩,C.ZcM G hrB hrS hc⟩,hJS⟩
  have he : ZaN J Q p=S:=by
    ext x
    rw [Zhm]
    constructor
    · rintro (hx|⟨b,hb,hx⟩)
      · exact (Finset.mem_inter.mp hx).1
      · exact (Finset.mem_inter.mp hx).1
    · intro hx
      by_cases hxB : x∈B
      · exact Or.inl (Finset.mem_inter.mpr ⟨hx,hxB⟩)
      · obtain ⟨b,hbB,hxb⟩:=C.cover x (Finset.mem_univ _)
        have hne : x≠b:=fun he=>hxB (he.symm ▸ hbB)
        have hbJ : b∈J:=Finset.mem_filter.mpr ⟨hbB,x,hx,hxb,hne⟩
        exact Or.inr ⟨b,hbJ,Finset.mem_inter.mpr ⟨hx,hxb⟩⟩
  refine Finset.mem_image.mpr ⟨⟨J,(Q,p)⟩,?_,he⟩
  rw [Zac.Zne,Finset.mem_sigma,Finset.mem_powerset,Finset.mem_product]
  exact ⟨hJ,hQ,hp⟩
theorem Zac.ZcE {B : Finset V} (C : Zac G Finset.univ B) :
    (ZcD G B).card=∑ J∈(C.active G).powerset,(Zcx G B J).card*∏ b∈J,(C.Zci G b).card:=by
  have he:=Finset.Subset.antisymm (C.Zng G) (C.Znh G)
  have h:=congrArg Finset.card he
  rw [Finset.card_image_of_injOn (C.Znf G),Zac.Zne,Finset.card_sigma] at h
  simpa only [Finset.card_product,Finset.card_pi] using h.symm
set_option maxHeartbeats 2500000 in
theorem Zac.Zba {B : Finset V} (C : Zac G Finset.univ B) :
    (Zcj G Finset.univ).filter (fun S=>¬(S∩B).Nonempty) =
      (C.active G).biUnion (fun b=>ZaY G (C.sets b) b):=by
  ext S
  rw [Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨hS,hn⟩
    obtain ⟨_,hne,hc⟩:=(Zhn G).mp hS
    obtain ⟨x,hx⟩:=hne
    obtain ⟨b,hbB,hxb⟩:=C.cover x (Finset.mem_univ _)
    have hxb' : x≠b:=fun he=>hn ⟨b,Finset.mem_inter.mpr ⟨he ▸ hx,hbB⟩⟩
    have hbA : b∈C.active G:=by
      by_contra hh
      rw [C.ZbJ G hbB hh] at hxb
      exact hxb' (Finset.mem_singleton.mp hxb)
    have hbS : b∉S:=fun hb=>hn ⟨b,Finset.mem_inter.mpr ⟨hb,hbB⟩⟩
    let hs:=C.ZaM G hbB
    have hsub : S⊆C.sets b:=by
      rcases hs.Zbf G hbS hc with h|h
      · exact h
      · exact (hxb' (hs.Zdi G hxb (h hx))).elim
    exact ⟨b,hbA,Finset.mem_filter.mpr ⟨(Zhn G).mpr ⟨hsub,⟨x,hx⟩,hc⟩,hbS⟩⟩
  · rintro ⟨b,hbA,hS⟩
    obtain ⟨hS,hbS⟩:=Finset.mem_filter.mp hS
    obtain ⟨hsub,hne,hc⟩:=(Zhn G).mp hS
    refine ⟨(Zhn G).mpr ⟨Finset.subset_univ _,hne,hc⟩,?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨hxS,hxB⟩:=Finset.mem_inter.mp hx
    exact C.Zis G (C.ZaC G hbA) (hsub hxS) (fun he=>hbS (he ▸ hxS)) hxB
set_option maxHeartbeats 2500000 in
theorem Zac.Znl {B : Finset V} (C : Zac G Finset.univ B) :
    (Zcj G Finset.univ).card=
      (∑ b∈C.active G,(ZaY G (C.sets b) b).card)+
      ∑ J∈(C.active G).powerset,(Zcx G B J).card*∏ b∈J,(C.Zci G b).card:=by
  let F:=(Zcj G Finset.univ).filter (fun S=>¬(S∩B).Nonempty)
  have hdis : Disjoint F (ZcD G B):=by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have he : F∪ZcD G B=Zcj G Finset.univ:=by
    ext S
    simp only [F,ZcD,Finset.mem_union,Finset.mem_filter]
    tauto
  have hcard:=Finset.card_union_of_disjoint hdis
  rw [he,C.ZcE G] at hcard
  change (Zcj G Finset.univ).card=((Zcj G Finset.univ).filter (fun S=>¬(S∩B).Nonempty)).card+_ at hcard
  rw [C.Zba G,Finset.card_biUnion] at hcard
  · exact hcard
  · intro a ha b hb hab
    change Disjoint (ZaY G (C.sets a) a) (ZaY G (C.sets b) b)
    rw [Finset.disjoint_left]
    intro S hSa hSb
    have hSa':=(Zhn G).mp (Finset.mem_filter.mp hSa).1
    have hSb':=(Zhn G).mp (Finset.mem_filter.mp hSb).1
    obtain ⟨x,hx⟩:=hSa'.2.1
    exact hab (C.ZlU G (C.ZaC G ha) (C.ZaC G hb) (hSa'.1 hx) (hSb'.1 hx))
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zay.union {A B : Finset V} (hA : Zay G A) (hB : Zay G B)
    (hi : 2≤(A∩B).card) : Zay G (A∪B):=by
  refine ⟨?_,?_⟩
  · obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega : 0<(A∩B).card)
    rw [Finset.coe_union]
    exact G.induce_union_connected hA.1.preconnected hB.1.preconnected ⟨v,(Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩
  · intro v hv
    have hA' : (G.induce ((A.erase v:Finset V):Set V)).Connected:=by
      by_cases he : v∈A
      · exact hA.2 v he
      · rw [Finset.erase_eq_of_notMem he]; exact hA.1
    have hB' : (G.induce ((B.erase v:Finset V):Set V)).Connected:=by
      by_cases he : v∈B
      · exact hB.2 v he
      · rw [Finset.erase_eq_of_notMem he]; exact hB.1
    have hn : 0<((A∩B).erase v).card:=by
      by_cases h : v∈A∩B
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨x,hx⟩:=Finset.card_pos.mp hn
    have hx':=Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
    have hne:=(Finset.mem_erase.mp hx).1
    have hh : (A∪B).erase v=A.erase v∪B.erase v:=by ext y; simp; tauto
    rw [hh,Finset.coe_union]
    exact G.induce_union_connected hA'.preconnected hB'.preconnected ⟨x,Finset.mem_erase.mpr ⟨hne,hx'.1⟩,Finset.mem_erase.mpr ⟨hne,hx'.2⟩⟩
set_option maxHeartbeats 2000000 in
theorem Znr {x y : V} (h : G.Adj x y) : Zay G {x,y}:=by
  refine ⟨(Ziv h.ne).mpr h,?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with he|hv
  · subst v
    have he : ({x,y}:Finset V).erase x={y}:=by ext z; simp [h.ne.symm]; aesop
    rw [he,Finset.coe_singleton]; exact Zmf G _
  · have he:=Finset.mem_singleton.mp hv
    subst v
    have he : ({x,y}:Finset V).erase y={x}:=by ext z; simp [h.ne]; aesop
    rw [he,Finset.coe_singleton]; exact Zmf G _
set_option maxHeartbeats 2000000 in
theorem Zhd {T A : Finset V} (hAT : A⊆T) (hA : Zay G A) (hA2 : 2≤ A.card) :
    ∃ B : Finset V, Zal G T B ∧ A⊆B:=by
  let F:=T.powerset.filter fun B=>A⊆B ∧ Zay G B
  have ha : A∈F:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAT,Finset.Subset.rfl,hA⟩
  obtain ⟨B,hB,hmax⟩:=Finset.exists_max_image F Finset.card ⟨A,ha⟩
  obtain ⟨hBT,hAB,hBc⟩:=Finset.mem_filter.mp hB
  have hB2:=hA2.trans (Finset.card_le_card hAB)
  refine ⟨B,⟨Finset.mem_powerset.mp hBT,hBc,hB2,?_⟩,hAB⟩
  intro C hBC hCT hC
  have hCF : C∈F:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCT,hAB.trans hBC,hC⟩
  exact (Finset.eq_of_subset_of_card_le hBC (hmax C hCF)).symm
theorem Zhf {T : Finset V} {x y : V} (hx : x∈T) (hy : y∈T) (ha : G.Adj x y) :
    ∃ B : Finset V, Zal G T B ∧ x∈B ∧ y∈B:=by
  obtain ⟨B,hB,hAB⟩:=Zhd G (A:={x,y}) (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩) (Znr G ha) (by simp [Finset.card_pair,ha.ne])
  exact ⟨B,hB,hAB (by simp),hAB (by simp)⟩
theorem Zal.Zdg {T A B : Finset V} (hA : Zal G T A) (hB : Zal G T B) (hi : 2≤(A∩B).card) :
    A=B:=by
  have hc:=hA.2.1.union G hB.2.1 hi
  have hu : A∪B⊆T:=Finset.union_subset hA.1 hB.1
  have h₁:=hA.2.2.2 _ Finset.subset_union_left hu hc
  have h₂:=hB.2.2.2 _ Finset.subset_union_right hu hc
  exact h₁.symm.trans h₂
theorem Zal.Zdh {T A B : Finset V} (hA : Zal G T A) (hB : Zal G T B)
    {x y : V} (hxA : x∈A) (hyA : y∈A) (hxB : x∈B) (hyB : y∈B) (hne : x≠y) : A=B:=by
  apply hA.Zdg G hB
  have hsub : ({x,y}:Finset V)⊆A∩B:=Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hxA,hxB⟩,Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hyA,hyB⟩)⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hh
  exact hh
set_option maxHeartbeats 2000000 in
theorem Zac.Zio {B A : Finset V} (C : Zac G Finset.univ B)
    (hB : Zal G Finset.univ B) (hA : Zal G Finset.univ A) (hne : A≠B) :
    ∃ b∈B, A⊆C.sets b:=by
  have hn : ¬ A⊆B:=by intro h; exact hne ((hA.2.2.2 B h hB.1 hB.2.1).symm)
  obtain ⟨x,hxA,hxB⟩:=Finset.not_subset.mp hn
  obtain ⟨b,hb,hxb⟩:=C.cover x (Finset.mem_univ _)
  have hxb' : x≠b:=fun he=>hxB (he.symm ▸ hb)
  have hs:=C.Zmu G b hb
  rcases hs.Zns G hA.1 hA.2.1 with h|h
  · exact ⟨b,hb,h⟩
  · exact (hxb' (hs.Zdi G hxb (h hxA))).elim
set_option maxHeartbeats 2000000 in
theorem Zhg {A B : Finset V} (hG : G.Connected)
    (hA : Zal G Finset.univ A) (hB : Zal G Finset.univ B) (hne : A≠B)
    {x : V} (hxA : x∈A) (hxB : x∈B) : x∈ZcR G Finset.univ:=by
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ B hU hB
  obtain ⟨b,hb,hsub⟩:=C.Zio G hB hA hne
  have he : x=b:=by
    have hh:=Finset.mem_inter.mpr ⟨hsub hxA,hxB⟩
    rw [C.inter b hb] at hh
    exact Finset.mem_singleton.mp hh
  subst x
  exact (C.ZcK G hB.2.1 hB.2.2.1 b hb).mpr (hA.2.2.1.trans (Finset.card_le_card hsub))
theorem Zdj (hG : G.Connected) (hn : 2≤ Fintype.card V) (x : V) :
    ∃ B : Finset V, Zal G Finset.univ B ∧ x∈B:=by
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y,ha⟩:=hG.preconnected.exists_adj_of_nontrivial x
  obtain ⟨B,hB,hx,hy⟩:=Zhf G (Finset.mem_univ x) (Finset.mem_univ y) ha
  exact ⟨B,hB,hx⟩
set_option maxHeartbeats 2000000 in
theorem Zbz (hG : G.Connected) {B : Finset V} (hB : Zal G Finset.univ B)
    (hc : ∃ x,x∈ZcR G Finset.univ) : ∃ b∈B,b∈ZcR G Finset.univ:=by
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ B hU hB
  by_contra! hn
  have hBuniv : B=Finset.univ:=by
    ext x
    have hx:=Finset.mem_univ x
    refine ⟨fun _=>hx,fun _=>?_⟩
    obtain ⟨b,hb,hxb⟩:=C.cover x hx
    have hC : (C.sets b).card< 2:=by
      by_contra! hh
      exact hn b hb ((C.ZcK G hB.2.1 hB.2.2.1 b hb).mpr hh)
    have he : C.sets b={b}:=by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (C.root_mem b hb))
      simp; omega
    rw [he] at hxb
    exact (Finset.mem_singleton.mp hxb).symm ▸ hb
  obtain ⟨x,hx⟩:=hc
  exact hn x (hBuniv.symm ▸ Finset.mem_univ x) hx
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1000000 in
theorem Zac.ZaB {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hn : 2≤ B.card) :
    C.active G=B∩ZcR G Finset.univ:=by
  ext b
  rw [Finset.mem_inter]
  rw [Zac.active,Finset.mem_filter]
  constructor
  · rintro ⟨hb,hc⟩
    exact ⟨hb,(C.ZcK G hB hn b hb).mpr hc⟩
  · rintro ⟨hb,hc⟩
    exact ⟨hb,(C.ZcK G hB hn b hb).mp hc⟩
set_option maxHeartbeats 1000000 in
theorem ZhJ (hG : G.Connected) {B : Finset V}
    (hB : Zal G Finset.univ B) (hm : 3≤(B∩ZcR G Finset.univ).card)
    (ih : ∀ n < Fintype.card V, ∀ K : SimpleGraph (Fin n), K.Connected →
      1≤(ZcR K Finset.univ).card → (ZcR K Finset.univ).card≤ n-2 →
      ∃ a b : ℕ, 2≤ a ∧ 2≤ b ∧ a+b=(ZhR K Finset.univ).card+2 ∧
        ZbV ((ZcR K Finset.univ).card:ℝ) a b≤((Zcj K Finset.univ).card:ℝ)) :
    ∃ a b : ℕ, 2≤ a ∧ 2≤ b ∧ a+b=(ZhR G Finset.univ).card+2 ∧
      ZbV ((ZcR G Finset.univ).card:ℝ) a b<((Zcj G Finset.univ).card:ℝ):=by
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ B hU hB
  have hm' : 3≤(C.active G).card:=by rwa [C.ZaB G hB.2.1 hB.2.2.1]
  obtain ⟨n,K,hn,hK,hc,hc2,hnc,hlt,hgain⟩:=C.ZnJ G hB.2.1 hm'
  obtain ⟨a,b,ha,hb,hab,hbound⟩:=ih n hn K hK hc hc2
  have hab' : a+b=(ZhR G Finset.univ).card+2:=by rwa [hnc] at hab
  exact ⟨a,b,ha,hb,hab',by linarith only [hgain a b ha hb hab',hbound]⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
def Zkb (B : Finset V) (K : SimpleGraph ↥(B:Set V)) : SimpleGraph V where
  Adj x y:=if hx : x∈B then if hy : y∈B then K.Adj ⟨x,hx⟩ ⟨y,hy⟩ else G.Adj x y else G.Adj x y
  symm:=⟨by
    intro x y h
    by_cases hx : x∈B <;> by_cases hy : y∈B
    all_goals simp only [hx,hy,dif_pos,dif_neg] at h ⊢
    all_goals exact h.symm⟩
  loopless:=⟨by intro x; by_cases hx : x∈B <;> simp [hx]⟩
theorem Zkc (B : Finset V) (K : SimpleGraph ↥(B:Set V)) {x y : V} (hx : x∈B) (hy : y∈B) :
    (Zkb G B K).Adj x y ↔ K.Adj ⟨x,hx⟩ ⟨y,hy⟩:=by simp [Zkb,hx,hy]
theorem Zkd (B : Finset V) (K : SimpleGraph ↥(B:Set V)) {x y : V} (h : x∉B ∨ y∉B) :
    (Zkb G B K).Adj x y ↔ G.Adj x y:=by
  rcases h with hx|hy
  · simp [Zkb,hx]
  · by_cases hx : x∈B <;> simp [Zkb,hx,hy]
theorem Zke (B : Finset V) (K : SimpleGraph ↥(B:Set V)) :
    (Zkb G B K).induce (B:Set V)=K:=by
  ext x y
  exact Zkc G B K x.property y.property
set_option maxHeartbeats 2000000 in
theorem Zac.Zkf {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) {b : V} (hb : b∈B) :
    (Zkb G B K).induce (C.sets b:Set V)=G.induce (C.sets b:Set V):=by
  ext x y
  change (Zkb G B K).Adj x.val y.val ↔ G.Adj x.val y.val
  by_cases hx : x.val∈B <;> by_cases hy : y.val∈B
  · have hx':=Finset.mem_inter.mpr ⟨x.property,hx⟩
    have hy':=Finset.mem_inter.mpr ⟨y.property,hy⟩
    rw [C.inter b hb] at hx' hy'
    have he:=(Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm
    rw [he]
    simp
  · exact Zkd G B K (Or.inr hy)
  · exact Zkd G B K (Or.inl hx)
  · exact Zkd G B K (Or.inl hx)
set_option maxHeartbeats 2000000 in
def Zac.Zka {T B : Finset V} (C : Zac G T B) (K : SimpleGraph ↥(B:Set V)) :
    Zac (Zkb G B K) T B where
  sets:=C.sets
  root_mem:=C.root_mem
  subset:=C.subset
  inter:=C.inter
  cover:=C.cover
  disj:=C.disj
  connected:=by intro b hb; rw [C.Zkf G K hb]; exact C.connected b hb
  cross:=by
    intro b hb c hc hbc x hx y hy ha
    by_cases hxB : x∈B <;> by_cases hyB : y∈B
    · have h₁:=Finset.mem_inter.mpr ⟨hx,hxB⟩
      have h₂:=Finset.mem_inter.mpr ⟨hy,hyB⟩
      rw [C.inter b hb] at h₁
      rw [C.inter c hc] at h₂
      exact ⟨Finset.mem_singleton.mp h₁,Finset.mem_singleton.mp h₂⟩
    · exact C.cross b hb c hc hbc x hx y hy ((Zkd G B K (Or.inr hyB)).mp ha)
    · exact C.cross b hb c hc hbc x hx y hy ((Zkd G B K (Or.inl hxB)).mp ha)
    · exact C.cross b hb c hc hbc x hx y hy ((Zkd G B K (Or.inl hxB)).mp ha)
set_option maxHeartbeats 2000000 in
theorem Zac.Zkr {B : Finset V} (C : Zac G Finset.univ B)
    (K : SimpleGraph ↥(B:Set V)) (hK : K.Connected) :
    (Zkb G B K).Connected:=by
  let G':=Zkb G B K
  let C':=C.Zka G K
  have hB : (G'.induce (B:Set V)).Connected:=by dsimp [G']; rw [Zke]; exact hK
  have hh:=Zcw G' B C'.sets B hB Finset.Subset.rfl (fun b hb=>⟨C'.root_mem b hb,C'.connected b hb⟩)
  have he : B∪B.biUnion C'.sets=Finset.univ:=by
    ext x
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,iff_true]
    obtain ⟨b,hb,hxb⟩:=C'.cover x (Finset.mem_univ _)
    exact Or.inr ⟨b,hb,hxb⟩
  rw [he,Finset.coe_univ] at hh
  exact (SimpleGraph.induceUnivIso G').connected_iff.mp hh
theorem Zac.Zkl {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) :
    (C.Zka G K).active (Zkb G B K)=C.active G:=rfl
set_option maxHeartbeats 2000000 in
theorem Zac.Zkm {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) {b : V} (hb : b∈B) :
    (C.Zka G K).ZbB (Zkb G B K) b=C.ZbB G b:=by
  let A:=C.sets b
  let G':=Zkb G B K
  have he : G'.induce (A:Set V)=G.induce (A:Set V):=C.Zkf G K hb
  have h₁:=Zfz G' A
  have h₂:=Zfz G A
  rw [he] at h₁
  change (ZcR G' A).erase b=(ZcR G A).erase b
  rw [←h₁,←h₂]
set_option maxHeartbeats 2000000 in
theorem Zac.Zks {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB2 : 2≤ B.card)
    (K : SimpleGraph ↥(B:Set V)) (hK : Zax K) :
    ZcR (Zkb G B K) Finset.univ=ZcR G Finset.univ:=by
  let G':=Zkb G B K
  let C':=C.Zka G K
  have hB' : Zay G' B:=(Znp G' B).mpr (by dsimp [G']; rw [Zke]; exact hK)
  rw [C'.Zda G' hB' hB2,C.Zda G hB hB2]
  change C'.active G'∪(C'.active G').biUnion (C'.ZbB G')=_
  rw [show C'.active G'=C.active G from rfl]
  congr 1
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨b,hb,hx⟩
    exact ⟨b,hb,C.Zkm G K (C.ZaC G hb) ▸ hx⟩
  · rintro ⟨b,hb,hx⟩
    exact ⟨b,hb,(C.Zkm G K (C.ZaC G hb)).symm ▸ hx⟩
set_option maxHeartbeats 2000000 in
theorem Zac.Zkq {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) {b : V} (hb : b∈B) :
    (Zlx (Zkb G B K) (C.sets b) b).card=(Zlx G (C.sets b) b).card:=by
  let A:=C.sets b
  let r : ↥(A:Set V):=⟨b,C.root_mem b hb⟩
  let G':=Zkb G B K
  have h₁:=ZfG G' A r
  have h₂:=ZfG G A r
  rw [C.Zkf G K hb] at h₁
  exact h₁.symm.trans h₂
theorem Zac.Zkp {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) {b : V} (hb : b∈B) :
    (Zcj (Zkb G B K) (C.sets b)).card=(Zcj G (C.sets b)).card:=by
  have h₁:=Zfv (Zkb G B K) (C.sets b)
  have h₂:=Zfv G (C.sets b)
  rw [C.Zkf G K hb] at h₁
  exact h₁.symm.trans h₂
theorem Zac.Zkn {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) {b : V} (hb : b∈B) :
    (ZaY (Zkb G B K) (C.sets b) b).card=(ZaY G (C.sets b) b).card:=by
  have h₁:=ZbN G (C.sets b) b
  have h₂:=ZbN (Zkb G B K) (C.sets b) b
  rw [C.Zkq G K hb,C.Zkp G K hb] at h₂
  omega
theorem Zac.Zko {T B : Finset V} (C : Zac G T B)
    (K : SimpleGraph ↥(B:Set V)) {b : V} (hb : b∈B) :
    ((C.Zka G K).Zci (Zkb G B K) b).card=(C.Zci G b).card:=by
  rw [(C.Zka G K).Zce _ hb,C.Zce G hb]
  exact congrArg (fun n : ℕ=>n-1) (C.Zkq G K hb)
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem Zcz (B : Finset V) : Zcx G B ∅=Zcj G B:=by
  ext S; rw [Zho]; simp
theorem ZmW {u v : V} (hne : u≠v) (f : Finset V→ℕ) :
    ∑ J∈({u,v}:Finset V).powerset,f J=f ∅+f {u}+f {v}+f {u,v}:=by
  rw [Finset.sum_powerset_insert (by simp [hne])]
  change (∑ t∈(insert v (∅:Finset V)).powerset,f t)+(∑ t∈(insert v (∅:Finset V)).powerset,f (insert u t))=_
  rw [Finset.sum_powerset_insert (by simp : v∉(∅:Finset V)),Finset.sum_powerset_insert (by simp : v∉(∅:Finset V))]
  simp [Finset.powerset_empty]
  omega
set_option maxHeartbeats 2000000 in
theorem Zac.Znt {B : Finset V} (C : Zac G Finset.univ B) {u v : V}
    (hne : u≠v) (ha : C.active G={u,v}) :
    (Zcj G Finset.univ).card =
      (ZaY G (C.sets u) u).card+(ZaY G (C.sets v) v).card+
      (Zcj G B).card+
      (Zlx G B u).card*(C.Zci G u).card+
      (Zlx G B v).card*(C.Zci G v).card+
      (Zge G B u v).card*((C.Zci G u).card*(C.Zci G v).card):=by
  rw [C.Znl G,ha,Finset.sum_insert (by simp [hne]),Finset.sum_singleton]
  rw [ZmW hne]
  rw [Zcz G,ZcB G,ZcB G,ZcA G,
    Finset.prod_empty,mul_one,Finset.prod_singleton,Finset.prod_singleton,
    Finset.prod_insert (by simp [hne]),Finset.prod_singleton]
  omega
theorem Zac.Zcg {T B : Finset V} (C : Zac G T B) {b : V} (hb : b∈C.active G) :
    1≤(C.Zci G b).card:=by
  have hbB:=C.ZaC G hb
  have hc:=ZlE G (C.connected b hbB) (C.root_mem b hbB)
  have hh:=(Finset.mem_filter.mp hb).2
  rw [C.Zce G hbB]
  omega
set_option maxHeartbeats 2000000 in
theorem Zac.Znv {B : Finset V} (C : Zac G Finset.univ B) {u v : V}
    (hne : u≠v) (ha : C.active G={u,v}) (K : SimpleGraph ↥(B:Set V))
    (hN : (Zcj K Finset.univ).card≤(Zcj G B).card)
    (hu : ∀ hu : u∈B, (Zlx K Finset.univ ⟨u,hu⟩).card≤(Zlx G B u).card)
    (hv : ∀ hv : v∈B, (Zlx K Finset.univ ⟨v,hv⟩).card≤(Zlx G B v).card)
    (hJ : ∀ hu : u∈B, ∀ hv : v∈B, (Zge K Finset.univ ⟨u,hu⟩ ⟨v,hv⟩).card≤(Zge G B u v).card) :
    (Zcj (Zkb G B K) Finset.univ).card≤(Zcj G Finset.univ).card ∧
    ((Zcj (Zkb G B K) Finset.univ).card=(Zcj G Finset.univ).card →
      (Zcj K Finset.univ).card=(Zcj G B).card ∧
      ∀ hu : u∈B, ∀ hv : v∈B, (Zge K Finset.univ ⟨u,hu⟩ ⟨v,hv⟩).card=(Zge G B u v).card):=by
  let G':=Zkb G B K
  let C':=C.Zka G K
  have huA : u∈C.active G:=by rw [ha]; simp
  have hvA : v∈C.active G:=by rw [ha]; simp
  have huB:=C.ZaC G huA
  have hvB:=C.ZaC G hvA
  have hK : G'.induce (B:Set V)=K:=Zke G B K
  have hOrig:=C.Znt G hne ha
  have hNew:=C'.Znt G' hne (by change C.active G={u,v}; exact ha)
  have hN' : (Zcj G' B).card=(Zcj K Finset.univ).card:=by rw [←Zfv G' B,hK]
  have hu' : (Zlx G' B u).card=(Zlx K Finset.univ ⟨u,huB⟩).card:=by
    rw [←ZfG G' B ⟨u,huB⟩,hK]
  have hv' : (Zlx G' B v).card=(Zlx K Finset.univ ⟨v,hvB⟩).card:=by
    rw [←ZfG G' B ⟨v,hvB⟩,hK]
  have hj' : (Zge G' B u v).card=(Zge K Finset.univ ⟨u,huB⟩ ⟨v,hvB⟩).card:=by
    rw [←ZfB G' B ⟨u,huB⟩ ⟨v,hvB⟩,hK]
  change (Zcj G' Finset.univ).card =
      (ZaY G' (C.sets u) u).card+(ZaY G' (C.sets v) v).card+
      (Zcj G' B).card+
      (Zlx G' B u).card*(C'.Zci G' u).card+
      (Zlx G' B v).card*(C'.Zci G' v).card+
      (Zge G' B u v).card*((C'.Zci G' u).card*(C'.Zci G' v).card) at hNew
  rw [C.Zkn G K huB,C.Zkn G K hvB,
      C.Zko G K huB,C.Zko G K hvB,hN',hu',hv',hj'] at hNew
  have hmu:=Nat.mul_le_mul_right (C.Zci G u).card (hu huB)
  have hmv:=Nat.mul_le_mul_right (C.Zci G v).card (hv hvB)
  have hmj:=Nat.mul_le_mul_right ((C.Zci G u).card*(C.Zci G v).card) (hJ huB hvB)
  refine ⟨?_,?_⟩
  · change (Zcj G' Finset.univ).card≤(Zcj G Finset.univ).card
    omega
  · intro he
    change (Zcj G' Finset.univ).card=(Zcj G Finset.univ).card at he
    have hjprod : (Zge K Finset.univ ⟨u,huB⟩ ⟨v,hvB⟩).card*((C.Zci G u).card*(C.Zci G v).card)=
      (Zge G B u v).card*((C.Zci G u).card*(C.Zci G v).card):=by omega
    have hpos : 0<(C.Zci G u).card*(C.Zci G v).card:=Nat.mul_pos (C.Zcg G huA) (C.Zcg G hvA)
    exact ⟨by omega,fun _ _=>Nat.eq_of_mul_eq_mul_right hpos hjprod⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
theorem Zla {n : ℕ} (hn : 2≤ n) (u : Fin n) (hu : 0< u.val) :
    2*((Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) u).card:ℝ) =
      2+((n:ℝ)-1-u.val)*((n:ℝ)-u.val)+((u.val:ℝ)-1)*u.val:=by
  have h:=ZkX (by omega) u hu
  have h₁:=Znn (n-1-u.val)
  have h₂:=Znn (u.val-1)
  have he₁ : ((n-1-u.val:ℕ):ℝ)=(n:ℝ)-1-u.val:=by
    rw [Nat.cast_sub (by have h:=u.isLt; omega),Nat.cast_sub (by omega),Nat.cast_one]
  have he₂ : ((u.val-1:ℕ):ℝ)=(u.val:ℝ)-1:=by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have h₁' : 2*(((tri (n-1-u.val)).card):ℝ)=((n-1-u.val:ℕ):ℝ)*(((n-1-u.val:ℕ):ℝ)+1):=by exact_mod_cast h₁
  have h₂' : 2*(((tri (u.val-1)).card):ℝ)=((u.val-1:ℕ):ℝ)*(((u.val-1:ℕ):ℝ)+1):=by exact_mod_cast h₂
  have h' : ((Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) u).card:ℝ)=
      1+((tri (n-1-u.val)).card:ℝ)+((tri (u.val-1)).card:ℝ):=by exact_mod_cast h
  rw [he₁] at h₁'
  rw [he₂] at h₂'
  nlinarith
set_option maxHeartbeats 2000000 in
theorem ZkY {n : ℕ} (hn : 2≤ n) (u : Fin n) (hu : 0< u.val) :
    (Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) u).card=Q n ↔
    u.val=n/2 ∨ u.val=(n+1)/2:=by
  let k : Fin n:=⟨n/2,by omega⟩
  have hk : 0< k.val:=by dsimp [k]; omega
  have hq:=ZkW hn k (by rfl)
  change (Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) k).card=Q n at hq
  have hi:=Zla hn u hu
  have hj:=Zla hn k hk
  have hprod (h : u.val≠n/2 ∧ u.val≠(n+1)/2) :
      0<((u.val:ℝ)-k.val)*((u.val:ℝ)+k.val-n):=by
    by_cases hlt : u.val< k.val
    · apply mul_pos_of_neg_of_neg
      · exact sub_neg.mpr (by exact_mod_cast hlt)
      · apply sub_neg.mpr
        have hh : u.val+k.val< n:=by dsimp [k] at hlt ⊢; omega
        exact_mod_cast hh
    · apply mul_pos
      · apply sub_pos.mpr
        have hh : k.val< u.val:=by dsimp [k] at hlt ⊢; omega
        exact_mod_cast hh
      · apply sub_pos.mpr
        have hh : n< u.val+k.val:=by dsimp [k] at hlt ⊢; omega
        exact_mod_cast hh
  constructor
  · intro he
    by_contra! hn'
    have h:=hprod hn'
    rw [he] at hi
    rw [hq] at hj
    nlinarith
  · rintro (hu'|hu')
    · have he : u=k:=Fin.ext hu'
      rwa [he]
    · have he : (u.val:ℝ)+(k.val:ℝ)=n:=by
        have hh : u.val+k.val=n:=by dsimp [k]; omega
        exact_mod_cast hh
      have hcount : ((Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) u).card:ℝ)=
        ((Zge (ZkJ n) Finset.univ (⟨0,by omega⟩:Fin n) k).card:ℝ):=by
        have hh:=congrArg (fun z : ℝ=>z*((u.val:ℝ)-k.val)) he
        nlinarith
      rw [hq] at hcount
      exact_mod_cast hcount
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
def ZhK (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    V≃Fin (Fintype.card V):=by
  let e:=Fintype.equivFin V
  let z : Fin (Fintype.card V):=⟨0,by omega⟩
  let m : Fin (Fintype.card V):=⟨Fintype.card V/2,by omega⟩
  let f:=e.trans (Equiv.swap (e r) z)
  exact f.trans (Equiv.swap (f s) m)
set_option maxHeartbeats 2000000 in
theorem ZhL (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    ZhK r s hrs hn r=⟨0,by omega⟩:=by
  let e:=Fintype.equivFin V
  let z : Fin (Fintype.card V):=⟨0,by omega⟩
  let m : Fin (Fintype.card V):=⟨Fintype.card V/2,by omega⟩
  let f:=e.trans (Equiv.swap (e r) z)
  have he : f r=z:=by simp [f]
  have hne : z≠f s:=fun h=>hrs (f.injective (he.trans h))
  have hzm : z≠m:=by intro h; have hh:=congrArg Fin.val h; change 0=Fintype.card V/2 at hh; omega
  change Equiv.swap (f s) m (f r)=z
  rw [he,Equiv.swap_apply_of_ne_of_ne hne hzm]
theorem ZhM (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    ZhK r s hrs hn s=⟨Fintype.card V/2,by omega⟩:=by
  unfold ZhK
  simp
def ZaF (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) : SimpleGraph V :=
  (ZkJ (Fintype.card V)).comap (ZhK r s hrs hn)
def ZaG (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    ZaF r s hrs hn ≃g ZkJ (Fintype.card V) :=
  SimpleGraph.Iso.comap (ZhK r s hrs hn) _
set_option maxHeartbeats 2000000 in
theorem ZaK (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    Zax (ZaF r s hrs hn):=by
  let e:=ZaG r s hrs hn
  have hh : Zax (ZkJ (Fintype.card V)):=by
    have he : Fintype.card V=Fintype.card V-1+1:=by omega
    rw [he]; exact Zlf _ (by omega)
  refine ⟨e.connected_iff.mpr hh.1,fun v=>?_⟩
  have he : (((Finset.univ:Finset V).erase v):Set V)={v}ᶜ:=by ext x; simp
  rw [←he]
  apply (ZgS e (Finset.univ.erase v)).mpr
  rw [ZgV,Zhc]
  have he' : (((Finset.univ:Finset (Fin (Fintype.card V))).erase (e v)):Set (Fin (Fintype.card V)))={e v}ᶜ:=by ext x; simp
  rw [he']
  exact hh.2 (e v)
theorem ZaH (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    (Zcj (ZaF r s hrs hn) Finset.univ).card=Fintype.card V*(Fintype.card V-1)+1:=by
  rw [←ZfU (ZaG r s hrs hn)]
  obtain ⟨n,hn'⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card V≠0)
  rw [hn']
  simpa [Nat.mul_comm] using ZkS n
theorem ZaJ (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) (x : V) :
    2*(Zlx (ZaF r s hrs hn) Finset.univ x).card=Fintype.card V*(Fintype.card V-1)+2:=by
  rw [←ZfZ (ZaG r s hrs hn) x]
  exact Zld hn _
theorem ZaI (r s : V) (hrs : r≠s) (hn : 2≤ Fintype.card V) :
    (Zge (ZaF r s hrs hn) Finset.univ r s).card=Q (Fintype.card V):=by
  rw [←ZfY (ZaG r s hrs hn) r s]
  change (Zge (ZkJ (Fintype.card V)) Finset.univ (ZhK r s hrs hn r) (ZhK r s hrs hn s)).card=_
  rw [ZhL,ZhM]
  exact ZkW hn _ rfl
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zab (B : Finset V) (u v : V) (hu : u∈B) (hv : v∈B) (hpos : 0< B.card) : Prop :=
  ∃ e : G.induce (B:Set V) ≃g ZkJ B.card,
    e ⟨u,hu⟩=⟨0,hpos⟩ ∧ ((e ⟨v,hv⟩).val=B.card/2 ∨ (e ⟨v,hv⟩).val=(B.card+1)/2)
set_option maxHeartbeats 2000000 in
theorem Zby {B : Finset V} (hB : Zay G B) (hB3 : 3≤ B.card)
    {u v : V} (hu : u∈B) (hv : v∈B) (hne : u≠v)
    (hN : (Zcj G B).card=B.card*(B.card-1)+1)
    (hJ : (Zge G B u v).card=Q B.card) :
    Zab G B u v hu hv (by omega):=by
  let U:=G.induce (B:Set V)
  let k:=B.card-1
  have hcard : Fintype.card ↥(B:Set V)=k+1:=by
    change Fintype.card ↥(B:Set V)=B.card-1+1
    rw [show Fintype.card ↥(B:Set V)=B.card from Fintype.card_coe B]; omega
  have hk : 2≤ k:=by dsimp [k]; omega
  have hN' : (Zcj U Finset.univ).card=k*(k+1)+1:=by
    rw [Zfv G B,hN]
    dsimp [k]
    have hh : B.card-1+1=B.card:=by omega
    rw [hh,Nat.mul_comm B.card]
  obtain ⟨e,he⟩:=((Znp G B).mp hB).ZkV U hk hcard hN' ⟨u,hu⟩
  have hke : k+1=B.card:=by dsimp [k]; omega
  let f:=e.symm
  have hzero : f ⟨u,hu⟩=(⟨0,by omega⟩:Fin (k+1)):=by
    apply e.toEquiv.injective
    change e (e.symm ⟨u,hu⟩)=e ⟨0,by omega⟩
    rw [he]; exact e.toEquiv.apply_symm_apply _
  have hJ':=ZfY f ⟨u,hu⟩ ⟨v,hv⟩
  rw [hzero,ZfB G B,hJ] at hJ'
  have hnz : 0<(f ⟨v,hv⟩).val:=by
    by_contra! hh
    have h:=f.toEquiv.injective (show f ⟨v,hv⟩=f ⟨u,hu⟩ by rw [hzero]; exact Fin.ext (by simp only [Fin.val_mk]; omega))
    exact hne (congrArg Subtype.val h).symm
  have hh : (Zge (ZkJ (k+1)) Finset.univ ⟨0,by omega⟩ (f ⟨v,hv⟩)).card=Q (k+1):=hJ'.trans (congrArg Q hke.symm)
  have hanti:=(ZkY (by omega) _ hnz).mp hh
  unfold Zab
  let P (n : ℕ) : Prop:=∃ g : U ≃g ZkJ n, (g ⟨u,hu⟩).val=0 ∧
      ((g ⟨v,hv⟩).val=n/2 ∨ (g ⟨v,hv⟩).val=(n+1)/2)
  have hresult : P (k+1):=⟨f,congrArg Fin.val hzero,hanti⟩
  have hresult' : P B.card:=hke ▸ hresult
  obtain ⟨g,hg,hanti⟩:=hresult'
  exact ⟨g,Fin.ext hg,hanti⟩
set_option maxHeartbeats 2000000 in
theorem Zac.Znu {B : Finset V} (C : Zac G Finset.univ B)
    (hB : Zay G B) (hB3 : 3≤ B.card) {u v : V} (hne : u≠v)
    (ha : C.active G={u,v}) :
    ∃ H : SimpleGraph V, H.Connected ∧ ZcR H Finset.univ=ZcR G Finset.univ ∧
      (Zcj H Finset.univ).card≤(Zcj G Finset.univ).card ∧
      ((Zcj H Finset.univ).card=(Zcj G Finset.univ).card →
        ∀ hu : u∈B, ∀ hv : v∈B, Zab G B u v hu hv (by omega)):=by
  have huB:=C.ZaC G (show u∈C.active G by rw [ha]; simp)
  have hvB:=C.ZaC G (show v∈C.active G by rw [ha]; simp)
  let U : ↥(B:Set V):=⟨u,huB⟩
  let V' : ↥(B:Set V):=⟨v,hvB⟩
  have hUV : U≠V':=fun h=>hne (congrArg Subtype.val h)
  have hc : Fintype.card ↥(B:Set V)=B.card:=Fintype.card_coe B
  have hk : 2≤ Fintype.card ↥(B:Set V):=by rw [hc]; omega
  let K:=ZaF U V' hUV hk
  have hK : Zax K:=ZaK U V' hUV hk
  have hN:=ZaH U V' hUV hk
  change (Zcj K Finset.univ).card=_ at hN
  rw [hc] at hN
  have hNle : (Zcj K Finset.univ).card≤(Zcj G B).card:=hN.trans_le (hB.Zni G (by omega) u huB)
  have hRoot (x : V) (hx : x∈B) : (Zlx K Finset.univ ⟨x,hx⟩).card≤(Zlx G B x).card:=by
    have hh:=ZaJ U V' hUV hk ⟨x,hx⟩
    change 2*(Zlx K Finset.univ ⟨x,hx⟩).card=_ at hh
    rw [hc] at hh
    have h:=hB.ZlH G (by omega) hx
    omega
  have hJ:=ZaI U V' hUV hk
  change (Zge K Finset.univ U V').card=_ at hJ
  rw [hc] at hJ
  have hJle (hu : u∈B) (hv : v∈B) : (Zge K Finset.univ ⟨u,hu⟩ ⟨v,hv⟩).card≤(Zge G B u v).card:=by
    change (Zge K Finset.univ U V').card≤ _
    rw [hJ]
    exact hB.Zgf G (by omega) hu hv hne
  have hcompare:=C.Znv G hne ha K hNle (hRoot u) (hRoot v) hJle
  refine ⟨Zkb G B K,C.Zkr G K hK.1,C.Zks G hB (by omega) K hK,hcompare.1,?_⟩
  intro he hu hv
  obtain ⟨heN,heJ⟩:=hcompare.2 he
  have hh:=heJ hu hv
  change (Zge K Finset.univ U V').card=_ at hh
  rw [hJ] at hh
  exact Zby G hB hB3 hu hv hne (heN.symm.trans hN) hh.symm
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem ZmX {u : V} (f : Finset V→ℕ) :
    ∑ J∈({u}:Finset V).powerset,f J=f ∅+f {u}:=by
  change (∑ J∈(insert u (∅:Finset V)).powerset,f J)=_
  rw [Finset.sum_powerset_insert (by simp : u∉(∅:Finset V))]
  simp [Finset.powerset_empty]
set_option maxHeartbeats 2000000 in
theorem Zac.Znx {B : Finset V} (C : Zac G Finset.univ B)
    {u v : V} (hne : u≠v) (ha : C.active G={u,v}) :
    (Zlx G (C.rest G u) u).card=(Zlx G B u).card+
      (Zge G B u v).card*(C.Zci G v).card:=by
  have huB:=C.ZaC G (show u∈C.active G by rw [ha]; simp)
  have hh:=C.ZnN G u huB
  rw [ha,show ({u,v}:Finset V).erase u={v} by ext x; simp [hne.symm]; aesop] at hh
  rw [ZmX] at hh
  simp only [show insert u (∅:Finset V)={u} by rfl,ZcB G,Finset.prod_empty,mul_one,ZcA G,Finset.prod_singleton] at hh
  exact hh.symm
theorem Zgk {A : Finset V} {u v : V} :
    Zge G A u v=Zge G A v u:=by
  ext x; rw [Zhq,Zhq,Zhx,Zhx]; tauto
theorem Zgi {A : Finset V} (hA : (G.induce (A:Set V)).Connected)
    {u v : V} (hu : u∈A) (hv : v∈A) :
    1≤(Zge G A u v).card:=by
  apply Finset.card_pos.mpr
  exact ⟨A,(Zhq G).mpr ⟨(Zhx G).mpr ⟨⟨Finset.Subset.rfl,⟨u,hu⟩,hA⟩,hu⟩,hv⟩⟩
theorem Zgh {A : Finset V} {u v : V} (hu : u∈A) (hne : u≠v) :
    (Zge G A u v).card<(Zlx G A u).card:=by
  have hsub : Zge G A u v⊆Zlx G A u:=Finset.filter_subset _ _
  have hm : {u}∈Zlx G A u:=(Zhx G).mpr
    ⟨⟨Finset.singleton_subset_iff.mpr hu,Finset.singleton_nonempty _,by rw [Finset.coe_singleton]; exact Zmf G _⟩,by simp⟩
  have hnot : {u}∉Zge G A u v:=fun h=>hne.symm (Finset.mem_singleton.mp ((Zhq G).mp h).2)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he=>hnot (he.symm ▸ hm)⟩)
set_option maxHeartbeats 2000000 in
theorem Zac.Zky {B : Finset V} (C : Zac G Finset.univ B)
    (hB : (G.induce (B:Set V)).Connected) {u v : V} (hne : u≠v)
    (ha : C.active G={u,v}) :
    (Zlx G (C.sets v) v).card<(Zlx G (C.rest G u) u).card:=by
  have hu:=C.ZaC G (show u∈C.active G by rw [ha]; simp)
  have hv:=C.ZaC G (show v∈C.active G by rw [ha]; simp)
  have hroot:=C.Znx G hne ha
  have hpos:=Zgi G hB hu hv
  have hlt:=Zgh G hu hne
  have hchoice:=C.Zce G hv
  have hmul : (C.Zci G v).card≤(Zge G B u v).card*(C.Zci G v).card:=by
    nlinarith [Nat.mul_le_mul_right (C.Zci G v).card hpos]
  have hrootpos:=ZlE G (C.connected v hv) (C.root_mem v hv)
  have hnon : 0<(C.sets v).card:=Finset.card_pos.mpr ⟨v,C.root_mem v hv⟩
  omega
set_option maxHeartbeats 2000000 in
theorem Zac.Znw {B : Finset V} (C : Zac G Finset.univ B)
    {u v : V} (hne : u≠v) (ha : C.active G={u,v})
    (hsym : (Zlx G B u).card=(Zlx G B v).card)
    (hord : (Zlx G Finset.univ u).card≤(Zlx G Finset.univ v).card) :
    (Zlx G (C.sets u) u).card≤(Zlx G (C.sets v) v).card:=by
  have hu:=C.ZaC G (show u∈C.active G by rw [ha]; simp)
  have hv:=C.ZaC G (show v∈C.active G by rw [ha]; simp)
  have hsU:=C.ZaM G hu
  have hsV:=C.ZaM G hv
  have hU:=hsU.ZlD G
  have hV:=hsV.ZlD G
  rw [C.Znx G hne ha] at hU
  rw [C.Znx G hne.symm (by simpa [Finset.pair_comm] using ha)] at hV
  rw [Zgk G (A:=B) (u:=v) (v:=u),←hsym] at hV
  rw [C.Zce G hv] at hU
  rw [C.Zce G hu] at hV
  let P:=(Zlx G B u).card
  let Q:=(Zge G B u v).card
  let U:=(Zlx G (C.sets u) u).card
  let W:=(Zlx G (C.sets v) v).card
  have hp : Q< P:=Zgh G hu hne
  have hUp : 0< U:=by have h:=ZlE G (C.connected u hu) (C.root_mem u hu); have hp:=Finset.card_pos.mpr ⟨u,C.root_mem u hu⟩; omega
  have hWp : 0< W:=by have h:=ZlE G (C.connected v hv) (C.root_mem v hv); have hp:=Finset.card_pos.mpr ⟨v,C.root_mem v hv⟩; omega
  change (Zlx G Finset.univ u).card=U*(P+Q*(W-1)) at hU
  change (Zlx G Finset.univ v).card=W*(P+Q*(U-1)) at hV
  have hh : U*(P+Q*(W-1))≤ W*(P+Q*(U-1)):=by rw [←hU,←hV]; exact hord
  have hle : U*(P-Q)≤ W*(P-Q):=by
    have he₁ : P-Q+Q=P:=Nat.sub_add_cancel hp.le
    have he₂ : W-1+1=W:=Nat.sub_add_cancel (by omega)
    have he₃ : U-1+1=U:=Nat.sub_add_cancel (by omega)
    have hP : P+Q*(W-1)=(P-Q)+Q*W:=calc
      _=(P-Q)+Q+Q*(W-1):=by rw [he₁]
      _=(P-Q)+Q*(W-1+1):=by ring
      _=_:=by rw [he₂]
    have hP' : P+Q*(U-1)=(P-Q)+Q*U:=calc
      _=(P-Q)+Q+Q*(U-1):=by rw [he₁]
      _=(P-Q)+Q*(U-1+1):=by ring
      _=_:=by rw [he₃]
    have h₁ : U*(P+Q*(W-1))=U*(P-Q)+U*W*Q:=by rw [hP]; ring
    have h₂ : W*(P+Q*(U-1))=W*(P-Q)+U*W*Q:=by rw [hP']; ring
    rw [h₁,h₂] at hh
    omega
  exact (Nat.le_of_mul_le_mul_right hle (by omega : 0< P-Q))
set_option maxHeartbeats 2000000 in
theorem Zac.Zip {B A : Finset V} (C : Zac G Finset.univ B)
    (C' : Zac G Finset.univ A) (hB : Zal G Finset.univ B) (hA : Zal G Finset.univ A)
    (hne : A≠B) {r : V} (hrB : r∈B) (hrA : r∈A) :
    C'.rest G r⊆C.sets r:=by
  obtain ⟨b,hb,hsub⟩:=C.Zio G hB hA hne
  have he : b=r:=by
    have hh:=Finset.mem_inter.mpr ⟨hsub hrA,hrB⟩
    rw [C.inter b hb] at hh
    exact (Finset.mem_singleton.mp hh).symm
  subst b
  obtain ⟨x,hxA,hxr⟩ : ∃ x∈A,x≠r:=by
    by_contra! hh
    have hsub' : A⊆{r}:=fun x hx=>Finset.mem_singleton.mpr (hh x hx)
    have h:=Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h
    have ht:=hA.2.2.1
    omega
  have hxC:=hsub hxA
  have hxR:=C'.Zku G r hxA
  let hs:=C.ZaM G hrB
  have hconn:=C'.Zkv G hA.2.1 r hrA
  have hsub' : (C'.rest G r).erase r⊆C.sets r:=by
    rcases hs.Zbf G (Finset.notMem_erase _ _) hconn with h|h
    · exact h
    · exact (hxr (hs.Zdi G hxC (h (Finset.mem_erase.mpr ⟨hxr,hxR⟩)))).elim
  intro x hx
  by_cases hxr : x=r
  · subst x; exact C.root_mem r hrB
  · exact hsub' (Finset.mem_erase.mpr ⟨hxr,hx⟩)
set_option maxHeartbeats 2000000 in
theorem Znz {A B : Finset V} (C : Zac G Finset.univ A) (D : Zac G Finset.univ B)
    (hA : Zal G Finset.univ A) (hB : Zal G Finset.univ B) (hne : A≠B)
    {r u v : V} (hru : r≠u) (hrv : r≠v)
    (ha : C.active G={r,u}) (hb : D.active G={r,v})
    (hsA : (Zlx G A r).card=(Zlx G A u).card)
    (hsB : (Zlx G B r).card=(Zlx G B v).card) :
    (Zlx G Finset.univ u).card<(Zlx G Finset.univ r).card ∨
      (Zlx G Finset.univ v).card<(Zlx G Finset.univ r).card:=by
  have hrA:=C.ZaC G (show r∈C.active G by rw [ha]; simp)
  have hrB:=D.ZaC G (show r∈D.active G by rw [hb]; simp)
  have hsubA:=C.Zip G D hA hB hne.symm hrA hrB
  have hsubB:=D.Zip G C hB hA hne hrB hrA
  have h₁:=C.Zky G hA.2.1.1 hru ha
  have h₂:=D.Zky G hB.2.1.1 hrv hb
  have hmA : (Zlx G (D.rest G r) r).card≤(Zlx G (C.sets r) r).card:=by
    apply Finset.card_le_card
    intro S hS
    obtain ⟨⟨hsub,hne,hc⟩,hr⟩:=(Zhx G).mp hS
    exact (Zhx G).mpr ⟨⟨hsub.trans hsubA,hne,hc⟩,hr⟩
  have hmB : (Zlx G (C.rest G r) r).card≤(Zlx G (D.sets r) r).card:=by
    apply Finset.card_le_card
    intro S hS
    obtain ⟨⟨hsub,hne,hc⟩,hr⟩:=(Zhx G).mp hS
    exact (Zhx G).mpr ⟨⟨hsub.trans hsubB,hne,hc⟩,hr⟩
  by_contra! hn
  have hcompA:=C.Znw G hru ha hsA hn.1
  have hcompB:=D.Znw G hrv hb hsB hn.2
  omega
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem ZgJ (T : Finset V) (A B : Finset ↥(T:Set V)) :
    lift T A⊆lift T B ↔ A⊆B:=by
  constructor
  · intro h x hx
    exact (Zhs x).mp (h ((Zhs x).mpr hx))
  · intro h x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
    exact (Zhs y).mpr (h hy)
set_option maxHeartbeats 2000000 in
theorem Znq (T : Finset V) (A : Finset ↥(T:Set V)) :
    Zay (G.induce (T:Set V)) A ↔ Zay G (lift T A):=by
  constructor
  · intro h
    refine ⟨(Zfs G T A).mp h.1,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
    have hh:=(Zfs G T (A.erase y)).mp (h.2 y hy)
    rwa [ZgE] at hh
  · intro h
    refine ⟨(Zfs G T A).mpr h.1,?_⟩
    intro x hx
    apply (Zfs G T (A.erase x)).mpr
    rw [ZgE]
    exact h.2 x.val ((Zhs x).mpr hx)
set_option maxHeartbeats 2000000 in
theorem Zhe (T : Finset V) (A : Finset ↥(T:Set V)) :
    Zal (G.induce (T:Set V)) Finset.univ A ↔ Zal G T (lift T A):=by
  constructor
  · intro h
    refine ⟨ZgI T A,(Znq G T A).mp h.2.1,by simpa using h.2.2.1,?_⟩
    intro B hAB hBT hB
    let C:=B.subtype fun x=>x∈(T:Set V)
    have he : lift T C=B:=ZgK T B hBT
    have hAC : A⊆C:=(ZgJ T A C).mp (he.symm ▸ hAB)
    have hc : Zay (G.induce (T:Set V)) C:=(Znq G T C).mpr (he.symm ▸ hB)
    have he':=h.2.2.2 C hAC (Finset.subset_univ _) hc
    rw [←he,he']
  · intro h
    refine ⟨Finset.subset_univ _,(Znq G T A).mpr h.2.1,by simpa using h.2.2.1,?_⟩
    intro B hAB hBT hB
    have he:=h.2.2.2 (lift T B) ((ZgJ T A B).mpr hAB) (ZgI T B) ((Znq G T B).mp hB)
    exact ZgF T he
set_option maxHeartbeats 2000000 in
theorem Split.Zhh {A B T : Finset V} {r : V} (h : Split G A B r) (hT : Zal G A T) :
    Zal G Finset.univ T:=by
  obtain ⟨D,hD,hTD⟩:=Zhd G (Finset.subset_univ T) hT.2.1 hT.2.2.1
  have hs : Zav G Finset.univ A B r:=⟨h.cover,h.inter,h.nocross⟩
  rcases hs.Zns G hD.1 hD.2.1 with hDA|hDB
  · have he:=hT.2.2.2 D hTD hDA hD.2.1
    rwa [he] at hD
  · have hh : T⊆{r}:=by
      rw [←h.inter]
      exact Finset.subset_inter hT.1 (hTD.trans hDB)
    have hc:=Finset.card_le_card hh
    rw [Finset.card_singleton] at hc
    have hn:=hT.2.2.1
    omega
theorem Split.Zgz {A B : Finset V} {r : V} (h : Split G A B r)
    (hB : (G.induce (B:Set V)).Connected) (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    ZcR G A⊆ZcR G Finset.univ:=by
  intro x hx
  by_cases he : x=r
  · subst x; exact h.ZlI G hA2 hB2
  · exact (h.ZcW G (ZcS G A hx) he hB).mpr hx
theorem ZfH (T : Finset V) (A : Finset ↥(T:Set V)) (r : ↥(T:Set V)) :
    (Zlx (G.induce (T:Set V)) A r).card=(Zlx G (lift T A) r.val).card:=by
  have h:=ZfI G T (lift T A) (ZgI T A) r
  have he : (lift T A).subtype (fun x=>x∈(T:Set V))=A:=by
    apply ZgF T
    rw [ZgK T _ (ZgI T A)]
  rwa [he] at h
set_option maxHeartbeats 2000000 in
theorem Split.ZgC {A B : Finset V} {r : V} (h : Split G A B r)
    (hB : (G.induce (B:Set V)).Connected) (hA2 : 2≤ A.card) (hB2 : 2≤ B.card)
    (hsmall : ∀ T, Zal G Finset.univ T → (T∩ZcR G Finset.univ).card≤ 2) :
    ∀ T, Zal (G.induce (A:Set V)) Finset.univ T →
      (T∩ZcR (G.induce (A:Set V)) Finset.univ).card≤ 2:=by
  intro T hT
  have hT':=h.Zhh G ((Zhe G A T).mp hT)
  have hh:=hsmall _ hT'
  rw [←ZgD A (T∩ZcR (G.induce (A:Set V)) Finset.univ),ZgG]
  have hc : lift A (ZcR (G.induce (A:Set V)) Finset.univ) = ZcR G A:=by unfold lift; rw [Finset.map_eq_image]; exact Zfz G A
  rw [hc]
  exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl (h.Zgz G hB hA2 hB2))).trans hh
set_option maxHeartbeats 2000000 in
theorem Split.ZgB {A B : Finset V} {r : V} (h : Split G A B r)
    (hB : (G.induce (B:Set V)).Connected) (hA2 : 2≤ A.card) (hB2 : 2≤ B.card)
    (hsym : ∀ T, Zal G Finset.univ T → ∀ u∈T, ∀ v∈T,
      u∈ZcR G Finset.univ → v∈ZcR G Finset.univ →
      (Zlx G T u).card=(Zlx G T v).card) :
    ∀ T, Zal (G.induce (A:Set V)) Finset.univ T → ∀ u∈T, ∀ v∈T,
      u∈ZcR (G.induce (A:Set V)) Finset.univ →
      v∈ZcR (G.induce (A:Set V)) Finset.univ →
      (Zlx (G.induce (A:Set V)) T u).card=(Zlx (G.induce (A:Set V)) T v).card:=by
  intro T hT u hu v hv huC hvC
  have hT':=h.Zhh G ((Zhe G A T).mp hT)
  have huT:=(Zhs u).mpr hu
  have hvT:=(Zhs v).mpr hv
  have huA:=(Zhs u).mpr huC
  have hvA:=(Zhs v).mpr hvC
  have hc : lift A (ZcR (G.induce (A:Set V)) Finset.univ) = ZcR G A:=by unfold lift; rw [Finset.map_eq_image]; exact Zfz G A
  rw [hc] at huA hvA
  rw [ZfH G A T u,ZfH G A T v]
  exact hsym _ hT' _ huT _ hvT (h.Zgz G hB hA2 hB2 huA) (h.Zgz G hB hA2 hB2 hvA)
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
abbrev Zae:=↥(ZcR G Finset.univ:Set V)
def ZcC : SimpleGraph (Zae G) :=
  SimpleGraph.fromRel fun u v=>∃ B, Zal G Finset.univ B ∧ u.val∈B ∧ v.val∈B
set_option maxHeartbeats 2000000 in
theorem ZcI {u v : Zae G} :
    (ZcC G).Adj u v ↔ u≠v ∧ ∃ B, Zal G Finset.univ B ∧ u.val∈B ∧ v.val∈B:=by
  unfold ZcC
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne,h|⟨B,hB,hv,hu⟩⟩
    · exact ⟨hne,h⟩
    · exact ⟨hne,B,hB,hu,hv⟩
  · rintro ⟨hne,h⟩
    exact ⟨hne,Or.inl h⟩
set_option maxHeartbeats 2000000 in
theorem Zdl (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ) (x : V) :
    ∃ u : Zae G, (∀ B, Zal G Finset.univ B → x∈B → u.val∈B) ∧
      (x∈ZcR G Finset.univ → u.val=x):=by
  by_cases hx : x∈ZcR G Finset.univ
  · exact ⟨⟨x,hx⟩,fun _ _ h=>h,fun _=>rfl⟩
  · obtain ⟨B,hB,hxB⟩:=Zdj G hG hn x
    obtain ⟨u,huB,hu⟩:=Zbz G hG hB hc
    refine ⟨⟨u,hu⟩,?_,fun h=>(hx h).elim⟩
    intro A hA hxA
    have he : A=B:=by
      by_contra hn'
      exact hx (Zhg G hG hA hB hn' hxA hxB)
    rwa [he]
def ZcF (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ) (x : V) : Zae G :=
  Classical.choose (Zdl G hG hn hc x)
theorem ZcH (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ) {x : V} {B : Finset V} (hB : Zal G Finset.univ B) (hx : x∈B) :
    (ZcF G hG hn hc x).val∈B :=
  (Classical.choose_spec (Zdl G hG hn hc x)).1 B hB hx
theorem ZcG (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ) (u : Zae G) :
    ZcF G hG hn hc u.val=u :=
  Subtype.ext ((Classical.choose_spec (Zdl G hG hn hc u.val)).2 u.property)
set_option maxHeartbeats 2000000 in
theorem ZcJ (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ) : (ZcC G).Connected:=by
  let f:=ZcF G hG hn hc
  have hf (x y : V) (hxy : G.Adj x y) : (ZcC G).Reachable (f x) (f y):=by
    by_cases he : f x=f y
    · rw [he]
    · obtain ⟨B,hB,hxB,hyB⟩:=Zhf G (Finset.mem_univ x) (Finset.mem_univ y) hxy
      exact SimpleGraph.Adj.reachable ((ZcI G).mpr ⟨he,B,hB,ZcH G hG hn hc hB hxB,ZcH G hG hn hc hB hyB⟩)
  have hreach (x y : Zae G) : (ZcC G).Reachable x y:=by
    have hh:=ZjY G (ZcC G) f hf (hG.preconnected x.val y.val)
    change (ZcC G).Reachable (ZcF G hG hn hc x.val) (ZcF G hG hn hc y.val) at hh
    rwa [ZcG,ZcG] at hh
  obtain ⟨x,hx⟩:=hc
  letI : Nonempty (Zae G):=⟨⟨x,hx⟩⟩
  exact ⟨hreach⟩
set_option maxHeartbeats 2000000 in
theorem ZcL (hG : G.Connected)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    {x y : Zae G} (hxy : (ZcC G).Adj x y) : (ZcC G).IsBridge s(x,y):=by
  obtain ⟨hne,B,hB,hxB,hyB⟩:=(ZcI G).mp hxy
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ B hU hB
  let P : Set (Zae G):={z|z.val∈C.sets x.val}
  have hxP : x∈P:=C.root_mem x.val hxB
  have hyP : y∉P:=by
    intro hy
    have he:=C.ZlU G hxB hyB hy (C.root_mem y.val hyB)
    exact hne (Subtype.ext he)
  rw [isBridge_iff]
  intro hr
  obtain ⟨walk⟩:=hr
  obtain ⟨u,hu,v,hv,hadj⟩:=ZnL ((ZcC G).deleteEdges {s(x,y)}) walk P hxP hyP
  rw [SimpleGraph.deleteEdges_adj] at hadj
  obtain ⟨huv,A,hA,huA,hvA⟩:=(ZcI G).mp hadj.1
  by_cases hAB : A=B
  · subst A
    have he : u=x:=Subtype.ext (by
      have hh:=Finset.mem_inter.mpr ⟨hu,huA⟩
      rw [C.inter x.val hxB] at hh
      exact Finset.mem_singleton.mp hh)
    subst u
    have huv' : x.val≠v.val:=fun h=>huv (Subtype.ext h)
    have hxy' : x.val≠y.val:=fun h=>hne (Subtype.ext h)
    have hpair : ({x.val,y.val}:Finset V)⊆B∩ZcR G Finset.univ :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hxB,x.property⟩,Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hyB,y.property⟩)⟩
    have he : ({x.val,y.val}:Finset V)=B∩ZcR G Finset.univ:=Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hxy']; exact hsmall B hB)
    have hvB:=Finset.mem_inter.mpr ⟨hvA,v.property⟩
    rw [←he] at hvB
    rcases Finset.mem_insert.mp hvB with h|h
    · exact (huv' h.symm).elim
    · have hvy : v=y:=Subtype.ext (Finset.mem_singleton.mp h)
      subst v
      exact hadj.2 (Set.mem_singleton _)
  · obtain ⟨b,hb,hsub⟩:=C.Zio G hB hA hAB
    have hbX:=C.ZlU G hb hxB (hsub huA) hu
    subst b
    exact hv (hsub hvA)
theorem ZcN (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) :
    (ZcC G).IsTree:=⟨ZcJ G hG hn hc,(SimpleGraph.isAcyclic_iff_forall_adj_isBridge).mpr (fun _ _ h=>ZcL G hG hsmall h)⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 3000000 in
theorem Zac.Zin {A B : Finset V} (C : Zac G Finset.univ B)
    (hA : Zal G Finset.univ A) (hB : Zal G Finset.univ B)
    (hne : A≠B) {r : V} (hrA : r∈A) (hrB : r∈B) : A⊆C.sets r:=by
  obtain ⟨b,hb,hsub⟩:=C.Zio G hB hA hne
  have hh:=Finset.mem_inter.mpr ⟨hsub hrA,hrB⟩
  rw [C.inter b hb] at hh
  have he:=Finset.mem_singleton.mp hh
  rwa [he.symm] at hsub
theorem ZcZ {A : Finset V} {u v : V} (hsmall : (A∩ZcR G Finset.univ).card≤ 2)
    (huA : u∈A) (hvA : v∈A) (hu : u∈ZcR G Finset.univ) (hv : v∈ZcR G Finset.univ) (hne : u≠v) :
    A∩ZcR G Finset.univ={u,v}:=by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_inter.mpr ⟨huA,hu⟩,Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hvA,hv⟩)⟩)
  rwa [Finset.card_pair hne]
set_option maxHeartbeats 3000000 in
theorem Znd (hG : G.Connected)
    (hsmall : ∀ T, Zal G Finset.univ T → (T∩ZcR G Finset.univ).card≤ 2)
    (hsym : ∀ T, Zal G Finset.univ T → ∀ u∈T, ∀ v∈T,
      u∈ZcR G Finset.univ → v∈ZcR G Finset.univ →
      (Zlx G T u).card=(Zlx G T v).card)
    {A B D : Finset V} (hA : Zal G Finset.univ A) (hB : Zal G Finset.univ B)
    (hD : Zal G Finset.univ D) (hAB : A≠B) (hAD : A≠D) (hBD : B≠D)
    {r u v w : V} (hr : r∈ZcR G Finset.univ) (hu : u∈ZcR G Finset.univ) (hv : v∈ZcR G Finset.univ) (hw : w∈ZcR G Finset.univ)
    (hru : r≠u) (hrv : r≠v) (hrw : r≠w)
    (hrA : r∈A) (hrB : r∈B) (hrD : r∈D) (huA : u∈A) (hvB : v∈B) (hwD : w∈D) :
    ∃ K : SimpleGraph V, K.Connected ∧ (ZcR K Finset.univ).card=(ZcR G Finset.univ).card ∧
      (Zcj K Finset.univ).card<(Zcj G Finset.univ).card:=by
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ D hU hD
  obtain ⟨C₁⟩:=Zbw G Finset.univ A hU hA
  let T:=C.sets r
  let R:=C.rest G r
  let L:=G.induce (T:Set V)
  have hAT : A⊆T:=C.Zin G hA hD hAD hrA hrD
  have hBT : B⊆T:=C.Zin G hB hD hBD hrB hrD
  have hB₁ : B⊆C₁.sets r:=C₁.Zin G hB hA hAB.symm hrB hrA
  have hT : L.Connected:=C.connected r hrD
  have hR : (G.induce (R:Set V)).Connected:=C.Zkt G hD.2.1.1 r
  have hT2 : 2≤ T.card:=hA.2.2.1.trans (Finset.card_le_card hAT)
  have hR2 : 2≤ R.card:=hD.2.2.1.trans (Finset.card_le_card (C.Zku G r))
  have hs:=C.ZaM G hrD
  have hrT : r∈T:=C.root_mem r hrD
  have huT : u∈T:=hAT huA
  have hvT : v∈T:=hBT hvB
  have huC : u∈ZcR G T:=(hs.ZcW G huT hru.symm hR).mp hu
  have hvC : v∈ZcR G T:=(hs.ZcW G hvT hrv.symm hR).mp hv
  have hrC : r∈ZcR G T:=by
    refine Finset.mem_filter.mpr ⟨hrT,?_⟩
    intro hc
    have huE : u∈T.erase r:=Finset.mem_erase.mpr ⟨hru.symm,huT⟩
    have hvE : v∈T.erase r:=Finset.mem_erase.mpr ⟨hrv.symm,hvT⟩
    have h₁:=C₁.ZaM G hrA
    rcases h₁.Zbf G (Finset.notMem_erase r T) hc with h|h
    · exact hru (h₁.Zdi G (h huE) (C₁.Zku G r huA)).symm
    · exact hrv (h₁.Zdi G (hB₁ hvB) (h hvE)).symm
  let rT : ↥(T:Set V):=⟨r,hrT⟩
  let uT : ↥(T:Set V):=⟨u,huT⟩
  let vT : ↥(T:Set V):=⟨v,hvT⟩
  let A':=A.subtype fun x=>x∈(T:Set V)
  let B':=B.subtype fun x=>x∈(T:Set V)
  have hAlift : lift T A'=A:=ZgK T A hAT
  have hBlift : lift T B'=B:=ZgK T B hBT
  have hA' : Zal L Finset.univ A':=by
    apply (Zhe G T A').mpr
    rw [hAlift]
    exact hA.Zkz G hAT (Finset.subset_univ _)
  have hB' : Zal L Finset.univ B':=by
    apply (Zhe G T B').mpr
    rw [hBlift]
    exact hB.Zkz G hBT (Finset.subset_univ _)
  have hAB' : A'≠B':=fun he=>hAB (hAlift.symm.trans ((congrArg (lift T) he).trans hBlift))
  have hrA' : rT∈A':=Finset.mem_subtype.mpr hrA
  have hrB' : rT∈B':=Finset.mem_subtype.mpr hrB
  have huA' : uT∈A':=Finset.mem_subtype.mpr huA
  have hvB' : vT∈B':=Finset.mem_subtype.mpr hvB
  have hcutlift : lift T (ZcR L Finset.univ)=ZcR G T:=by unfold L lift; rw [Finset.map_eq_image]; exact Zfz G T
  have hrC' : rT∈ZcR L Finset.univ:=(Zhs rT).mp (by rw [hcutlift]; exact hrC)
  have huC' : uT∈ZcR L Finset.univ:=(Zhs uT).mp (by rw [hcutlift]; exact huC)
  have hvC' : vT∈ZcR L Finset.univ:=(Zhs vT).mp (by rw [hcutlift]; exact hvC)
  have hsmall':=hs.ZgC G hR hT2 hR2 hsmall
  have hsym':=hs.ZgB G hR hT2 hR2 hsym
  have hLU : (L.induce ((Finset.univ:Finset ↥(T:Set V)):Set ↥(T:Set V))).Connected:=by
    rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso L).connected_iff.mpr hT
  obtain ⟨P⟩:=Zbw L Finset.univ A' hLU hA'
  obtain ⟨Q⟩:=Zbw L Finset.univ B' hLU hB'
  have hru' : rT≠uT:=fun he=>hru (congrArg Subtype.val he)
  have hrv' : rT≠vT:=fun he=>hrv (congrArg Subtype.val he)
  have hPa : P.active L={rT,uT}:=by
    rw [P.ZaB L hA'.2.1 hA'.2.2.1]
    exact ZcZ L (hsmall' A' hA') hrA' huA' hrC' huC' hru'
  have hQa : Q.active L={rT,vT}:=by
    rw [Q.ZaB L hB'.2.1 hB'.2.2.1]
    exact ZcZ L (hsmall' B' hB') hrB' hvB' hrC' hvC' hrv'
  have hd:=Znz L P Q hA' hB' hAB' hru' hrv' hPa hQa
    (hsym' A' hA' rT hrA' uT huA' hrC' huC') (hsym' B' hB' rT hrB' vT hvB' hrC' hvC')
  rw [ZfG G T uT,ZfG G T vT,ZfG G T rT] at hd
  rcases hd with h|h
  · exact hs.symm.ZjZ G hR hT hR2 hT2 huT (iff_of_true hrC huC) h
  · exact hs.symm.ZjZ G hR hT hR2 hT2 hvT (iff_of_true hrC hvC) h
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zam (G : SimpleGraph V) : Prop :=
  ∀ r u v w : V, G.Adj r u → G.Adj r v → G.Adj r w → u≠v → u≠w → v≠w → False
set_option maxHeartbeats 2000000 in
theorem Znm (hG : G.IsTree) (hdeg : Zam G) :
    Nonempty (pathGraph (Fintype.card V) ≃g G):=by
  letI : Nonempty V:=hG.connected.nonempty
  obtain ⟨u,v,p,hp,hmax⟩:=Walk.exists_isPath_forall_isPath_length_le_length G
  have hall : ∀ x : V, x∈p.support:=by
    intro x
    by_contra hx
    let S : Set V:={z|z∈p.support}
    have hS : S.Nonempty:=⟨u,p.start_mem_support⟩
    have hSc : Sᶜ.Nonempty:=⟨x,hx⟩
    obtain ⟨a,ha,b,hb,hab⟩:=Zcq G hG.connected S hS hSc
    change a∈p.support at ha
    change b∉p.support at hb
    obtain ⟨i,hi,hil⟩:=Walk.mem_support_iff_exists_getVert.mp ha
    by_cases hi0 : i=0
    · subst i
      rw [Walk.getVert_zero] at hi
      subst a
      have hnew:=hp.cons (h:=hab.symm) hb
      have hh:=hmax b v (p.cons hab.symm) hnew
      simp at hh
    · by_cases hiend : i=p.length
      · rw [hiend,Walk.getVert_length] at hi
        subst a
        have hnew:=hp.concat (h:=hab) hb
        have hh:=hmax u b (p.concat hab) hnew
        simp at hh
      · have hlt : i< p.length:=by omega
        let j:=i-1
        let k:=i+1
        have hj : j+1=i:=by dsimp [j]; omega
        have h₁ : G.Adj a (p.getVert j):=by
          have hh:=p.adj_getVert_succ (i:=j) (by omega)
          rw [hj,hi] at hh
          exact hh.symm
        have h₂ : G.Adj a (p.getVert k):=by
          have hh:=p.adj_getVert_succ hlt
          rw [hi] at hh
          exact hh
        have hjk : p.getVert j≠p.getVert k:=by
          intro he
          have hh:=hp.getVert_injOn (by change j≤ p.length; omega) (by change k≤ p.length; omega) he
          dsimp [j,k] at hh
          omega
        exact hdeg a (p.getVert j) (p.getVert k) b h₁ h₂ hab hjk
          (fun he=>hb (he ▸ p.getVert_mem_support j)) (fun he=>hb (he ▸ p.getVert_mem_support k))
  let f : Fin (p.length+1)→V:=fun i=>p.getVert i.val
  have hinj : Function.Injective f:=by
    intro a b he
    exact Fin.ext (hp.getVert_injOn (by change a.val≤ p.length; omega) (by change b.val≤ p.length; omega) he)
  have hsurj : Function.Surjective f:=by
    intro x
    obtain ⟨i,hi,hile⟩:=Walk.mem_support_iff_exists_getVert.mp (hall x)
    exact ⟨⟨i,by omega⟩,hi⟩
  let e:=Equiv.ofBijective f ⟨hinj,hsurj⟩
  let K:=(pathGraph (p.length+1)).map e
  let I:=SimpleGraph.Iso.map e (pathGraph (p.length+1))
  have hKG : K≤ G:=by
    intro x y ha
    obtain ⟨i,rfl⟩:=e.surjective x
    obtain ⟨j,rfl⟩:=e.surjective y
    have hh:=I.map_rel_iff.mp ha
    rw [pathGraph_adj] at hh
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    rcases hh with h|h
    · rw [←h]
      exact p.adj_getVert_succ (by omega)
    · rw [←h]
      exact (p.adj_getVert_succ (by omega)).symm
  have hK : K.Connected:=I.connected_iff.mp (pathGraph_connected _)
  have hEq : K=G:=(isTree_iff_minimal_connected.mp hG).eq_of_le hK hKG
  have hcard : p.length+1=Fintype.card V:=by
    have hh:=Fintype.card_congr e
    rwa [Fintype.card_fin] at hh
  have hrel (i j : Fin (p.length+1)) : G.Adj (e i) (e j) ↔ (pathGraph (p.length+1)).Adj i j:=by
    have hh : K.Adj (e i) (e j) ↔ (pathGraph (p.length+1)).Adj i j:=I.map_rel_iff
    rwa [hEq] at hh
  have hIso : Nonempty (pathGraph (p.length+1) ≃g G):=⟨{toEquiv:=e,map_rel_iff':=fun {i j}=>hrel i j}⟩
  rwa [hcard] at hIso
set_option maxHeartbeats 2000000 in
theorem ZcO (hG : G.Connected)
    (hsmall : ∀ T, Zal G Finset.univ T → (T∩ZcR G Finset.univ).card≤ 2)
    (hsym : ∀ T, Zal G Finset.univ T → ∀ u∈T, ∀ v∈T,
      u∈ZcR G Finset.univ → v∈ZcR G Finset.univ →
      (Zlx G T u).card=(Zlx G T v).card)
    (hmin : ∀ K : SimpleGraph V, K.Connected →
      (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card) :
    Zam (ZcC G):=by
  intro r u v w hru hrv hrw huv huw hvw
  obtain ⟨hru',A,hA,hrA,huA⟩:=(ZcI G).mp hru
  obtain ⟨hrv',B,hB,hrB,hvB⟩:=(ZcI G).mp hrv
  obtain ⟨hrw',D,hD,hrD,hwD⟩:=(ZcI G).mp hrw
  have heru : r.val≠u.val:=fun h=>hru' (Subtype.ext h)
  have herv : r.val≠v.val:=fun h=>hrv' (Subtype.ext h)
  have herw : r.val≠w.val:=fun h=>hrw' (Subtype.ext h)
  have heuv : u.val≠v.val:=fun h=>huv (Subtype.ext h)
  have heuw : u.val≠w.val:=fun h=>huw (Subtype.ext h)
  have hevw : v.val≠w.val:=fun h=>hvw (Subtype.ext h)
  have hAB : A≠B:=by
    intro he
    have hh:=ZcZ G (hsmall A hA) hrA huA r.property u.property heru
    rw [he] at hh
    have h:=Finset.mem_inter.mpr ⟨hvB,v.property⟩
    rw [hh] at h
    rcases Finset.mem_insert.mp h with h|h
    · exact herv h.symm
    · exact heuv (Finset.mem_singleton.mp h).symm
  have hAD : A≠D:=by
    intro he
    have hh:=ZcZ G (hsmall A hA) hrA huA r.property u.property heru
    rw [he] at hh
    have h:=Finset.mem_inter.mpr ⟨hwD,w.property⟩
    rw [hh] at h
    rcases Finset.mem_insert.mp h with h|h
    · exact herw h.symm
    · exact heuw (Finset.mem_singleton.mp h).symm
  have hBD : B≠D:=by
    intro he
    have hh:=ZcZ G (hsmall B hB) hrB hvB r.property v.property herv
    rw [he] at hh
    have h:=Finset.mem_inter.mpr ⟨hwD,w.property⟩
    rw [hh] at h
    rcases Finset.mem_insert.mp h with h|h
    · exact herw h.symm
    · exact hevw (Finset.mem_singleton.mp h).symm
  obtain ⟨K,hK,hcut,hlt⟩:=Znd G hG hsmall hsym hA hB hD hAB hAD hBD
    r.property u.property v.property w.property heru herv herw hrA hrB hrD huA hvB hwD
  exact (not_lt_of_ge (hmin K hK hcut)) hlt
set_option maxHeartbeats 2000000 in
theorem ZcP (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hc : ∃ x,x∈ZcR G Finset.univ)
    (hsmall : ∀ T, Zal G Finset.univ T → (T∩ZcR G Finset.univ).card≤ 2)
    (hsym : ∀ T, Zal G Finset.univ T → ∀ u∈T, ∀ v∈T,
      u∈ZcR G Finset.univ → v∈ZcR G Finset.univ →
      (Zlx G T u).card=(Zlx G T v).card)
    (hmin : ∀ K : SimpleGraph V, K.Connected →
      (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card) :
    Nonempty (pathGraph ((ZcR G Finset.univ).card) ≃g ZcC G):=by
  have hh:=Znm (ZcC G) (ZcN G hG hn hc hsmall) (ZcO G hG hsmall hsym hmin)
  rwa [show Fintype.card (Zae G)=(ZcR G Finset.univ).card from Fintype.card_coe _] at hh
end
end CutGraph
namespace CutArithmetic
noncomputable section
open BigOperators
def ZdI (R : ℝ) (l : List ℕ) : ℝ :=
  (l.map (fun x=>T (x:ℝ))).sum+R*(l.map (fun x=>1+T (x:ℝ))).prod
theorem ZdN (R : ℝ) (x : ℕ) (l : List ℕ) :
    ZdI R (x::l)=T (x:ℝ)+ZdI (R*(1+T (x:ℝ))) l:=by
  simp [ZdI]
  ring
theorem Zeg (R : ℝ) (x : ℕ) :
    ZdI R [x]=T (x:ℝ)+R*(1+T (x:ℝ)):=by simp [ZdI]
set_option maxHeartbeats 1000000 in
theorem Zed (l : List ℕ) :
    1≤(l.map (fun x=>1+T (x:ℝ))).prod:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : 1≤ 1+T (x:ℝ):=by
      have h : 0≤ T (x:ℝ):=by unfold T; positivity
      linarith
    change 1≤(1+T (x:ℝ))*(l.map (fun x=>1+T (x:ℝ))).prod
    nlinarith [mul_le_mul hx ih (by norm_num) (by linarith)]
set_option maxHeartbeats 1000000 in
theorem ZdR (R : ℝ) (x y : ℕ) (l : List ℕ)
    (hR : 2< R) (hx : 1≤ x) (hy : 1≤ y) (hxy : 2≤ x ∨ 2≤ y) :
    ZdI R ((x+y)::l)< ZdI R (x::y::l):=by
  have hX : (1:ℝ)≤ x:=by exact_mod_cast hx
  have hY : (1:ℝ)≤ y:=by exact_mod_cast hy
  let P:=(l.map fun z=>1+T (z:ℝ)).prod
  have hP : 1≤ P:=Zed l
  have hB : (3:ℝ)/2≤((x:ℝ)+1)*((y:ℝ)+1)/4:=by
    rcases hxy with hh|hh
    · have hh' : (2:ℝ)≤ x:=by exact_mod_cast hh
      nlinarith [mul_le_mul (show (3:ℝ)≤ x+1 by linarith) (show (2:ℝ)≤ y+1 by linarith) (by norm_num) (by linarith)]
    · have hh' : (2:ℝ)≤ y:=by exact_mod_cast hh
      nlinarith [mul_le_mul (show (2:ℝ)≤ x+1 by linarith) (show (3:ℝ)≤ y+1 by linarith) (by norm_num) (by linarith)]
  have hRP : 2< R*P:=by nlinarith [mul_le_mul_of_nonneg_left hP (show 0≤ R by linarith)]
  have hpos : 0< R*P*(((x:ℝ)+1)*((y:ℝ)+1)/4-1)-1:=by
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤((x:ℝ)+1)*((y:ℝ)+1)/4-1 by linarith) (show 0≤ R*P by linarith)]
  have hdiff : ZdI R (x::y::l)-ZdI R ((x+y)::l) =
      (x:ℝ)*y*(R*P*(((x:ℝ)+1)*((y:ℝ)+1)/4-1)-1):=by
    unfold ZdI T
    simp [List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add,P,T]
    ring
  have hp : 0<(x:ℝ)*y:=by positivity
  nlinarith [mul_pos hp hpos]
set_option maxHeartbeats 1000000 in
theorem ZdK (R : ℝ) (l : List ℕ) (ho : ∀ x∈l,x=1) :
    ZdI R l=(l.length:ℝ)+R*2^l.length ∧ l.sum=l.length:=by
  induction l generalizing R with
  | nil => simp [ZdI]
  | cons x l ih =>
    have hx : x=1:=ho x (by simp)
    subst x
    have hh:=ih (2*R) (fun x hx=>ho x (by simp [hx]))
    rw [ZdN]
    norm_num [T,Nat.cast_succ,pow_succ] at *
    constructor
    · rw [show R*2=2*R by ring,hh.1]
      ring
    · simp [hh.2,Nat.add_comm]
set_option maxHeartbeats 1000000 in
theorem ZdU (n : ℕ) : ∀ (R : ℝ) (l : List ℕ),
    l.length=n → 2< R → (∀ x∈l,1≤ x) → (∃ x∈l,2≤ x) →
    ZdI R [l.sum]≤ ZdI R l ∧
      (l.length≥ 2→ZdI R [l.sum]< ZdI R l):=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R l hn hR hpos hbig
    cases l with
    | nil => simp at hbig
    | cons x t =>
      cases t with
      | nil => simp
      | cons y l =>
        have hx:=hpos x (by simp)
        have hy:=hpos y (by simp)
        by_cases hxy : 2≤ x ∨ 2≤ y
        · have hm:=ZdR R x y l hR hx hy hxy
          have hp : ∀ z∈(x+y)::l,1≤ z:=by
            intro z hz
            rcases List.mem_cons.mp hz with rfl|hz
            · omega
            · exact hpos z (by simp [hz])
          have hlen : ((x+y)::l).length< n:=by simp at hn ⊢; omega
          have hbig' : ∃ z∈(x+y)::l,2≤ z:=⟨x+y,by simp,by omega⟩
          have h:=(ih _ hlen R ((x+y)::l) rfl hR hp hbig').1
          have he : ((x+y)::l).sum=(x::y::l).sum:=by simp [Nat.add_assoc]
          rw [he] at h
          exact ⟨le_trans h hm.le,fun _=>lt_of_le_of_lt h hm⟩
        · have hx1 : x=1:=by omega
          have hy1 : y=1:=by omega
          have hp : ∀ z∈y::l,1≤ z:=fun z hz=>hpos z (List.mem_cons_of_mem _ hz)
          have hbig' : ∃ z∈y::l,2≤ z:=by
            obtain ⟨z,hz,hz2⟩:=hbig
            rcases List.mem_cons.mp hz with rfl|hz
            · omega
            · exact ⟨z,hz,hz2⟩
          have hlen : (y::l).length< n:=by simp at hn ⊢; omega
          let R':=R*(1+T (x:ℝ))
          have hR' : 2< R':=by
            dsimp [R']; rw [hx1]; norm_num [T]; linarith
          have h:=(ih _ hlen R' (y::l) rfl hR' hp hbig').1
          have hsum : 2≤(y::l).sum:=by
            obtain ⟨z,hz,hz2⟩:=hbig'
            exact hz2.trans (List.le_sum_of_mem hz)
          have hmerge:=ZdR R x (y::l).sum [] hR hx (by omega) (Or.inr hsum)
          have he : (x::y::l).sum=x+(y::l).sum:=rfl
          have hcomp : ZdI R [x,(y::l).sum]≤ ZdI R (x::y::l):=by
            rw [ZdN R x [(y::l).sum],ZdN R x (y::l)]
            change T (x:ℝ)+ZdI R' [(y::l).sum] ≤ T (x:ℝ)+ZdI R' (y::l); linarith
          change ZdI R [x+(y::l).sum]< ZdI R [x,(y::l).sum] at hmerge
          rw [he]
          have hh:=lt_of_lt_of_le hmerge hcomp
          exact ⟨hh.le,fun _=>hh⟩
theorem ZdT (R : ℝ) (l : List ℕ)
    (hR : 2< R) (hpos : ∀ x∈l,1≤ x) (hbig : ∃ x∈l,2≤ x) :
    ZdI R [l.sum]≤ ZdI R l ∧
      (l.length≥ 2→ZdI R [l.sum]< ZdI R l) :=
  ZdU l.length R l rfl hR hpos hbig
set_option maxHeartbeats 1000000 in
theorem Zdq (k : ℕ) :
    let m:=(k+3:ℕ)
    1≤(2:ℝ)^m-1-T (m:ℝ) ∧
    T (m:ℝ)-m≤ 3*((2:ℝ)^m-1-T (m:ℝ)):=by
  induction k with
  | zero => norm_num [T]
  | succ k ih =>
    dsimp at ih ⊢
    have he : k+1+3=k+3+1:=by omega
    rw [he,pow_succ]
    push_cast
    push_cast at ih
    unfold T at *
    have hk : 0≤(k:ℝ):=by positivity
    constructor <;> nlinarith
def Zdy (R : ℝ) (m : ℕ) : ℝ :=
  T (m:ℝ)-(if m=2 then 1 else 0)+R*(1+T (m:ℝ))
set_option maxHeartbeats 1000000 in
theorem ZdY (R : ℝ) (m : ℕ) (hR : 3< R) (hm : 3 ≤ m) :
    Zdy R m < (m:ℝ)+R*2^m:=by
  have h:=Zdq (m-3)
  have he : m-3+3=m:=by omega
  dsimp at h
  rw [he] at h
  have hD : 0<(2:ℝ)^m-1-T (m:ℝ):=by linarith [h.1]
  have hR3 : 0< R-3:=by linarith
  have hh:=mul_pos hR3 hD
  unfold Zdy
  rw [if_neg (by omega : m≠2)]
  nlinarith [h.2]
set_option maxHeartbeats 1000000 in
theorem ZdP (R : ℝ) (l : List ℕ)
    (hR : 3< R) (hl : l≠[]) (hp : ∀ x∈l,1≤ x) :
    Zdy R l.sum≤ ZdI R l ∧
    (Zdy R l.sum=ZdI R l →
      (l=[l.sum] ∧ l.sum≠2) ∨ l=[1,1]):=by
  by_cases hbig : ∃ x∈l,2≤ x
  · have h:=ZdT R l (by linarith) hp hbig
    have hm : 2≤ l.sum:=by
      obtain ⟨x,hx,hx2⟩:=hbig
      exact hx2.trans (List.le_sum_of_mem hx)
    have hg : Zdy R l.sum≤ ZdI R [l.sum]:=by
      rw [Zeg]
      unfold Zdy
      split <;> linarith
    refine ⟨hg.trans h.1,fun he=>?_⟩
    have hlen : l.length< 2:=by
      by_contra! hh
      have hs:=h.2 hh
      linarith
    cases l with
    | nil => exact (hl rfl).elim
    | cons x t =>
      have ht : t=[]:=List.length_eq_zero_iff.mp (by change t.length+1< 2 at hlen; omega)
      subst t
      left
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero,true_and]
      intro he2
      subst x
      norm_num [Zdy,Zeg,T] at he
  · have ho : ∀ x∈l,x=1:=by
      intro x hx
      have h1:=hp x hx
      by_contra hh
      exact hbig ⟨x,hx,by omega⟩
    have h:=ZdK R l ho
    have hVal:=h.1
    rw [←h.2] at hVal
    have hpos : 0< l.sum:=by
      rw [h.2]
      exact List.length_pos_iff.mpr hl
    by_cases hm : 3≤ l.sum
    · have hs:=ZdY R l.sum hR hm
      rw [←hVal] at hs
      exact ⟨hs.le,fun he=>(hs.ne he).elim⟩
    · have hsum : l.sum=1 ∨ l.sum=2:=by omega
      rcases hsum with hsum|hsum
      · have hlen : l.length=1:=h.2.symm.trans hsum
        obtain ⟨x,hx⟩:=List.length_eq_one_iff.mp hlen
        have hx1:=ho x (by simp [hx])
        subst l; subst x
        norm_num [Zdy,Zeg,T]
      · have hlen : l.length=2:=h.2.symm.trans hsum
        cases l with
        | nil => simp at hlen
        | cons x t =>
          cases t with
          | nil => simp at hlen
          | cons y t =>
            have ht : t=[]:=List.length_eq_zero_iff.mp (by change t.length+1+1=2 at hlen; omega)
            subst t
            have hx1:=ho x (by simp)
            have hy1:=ho y (by simp)
            subst x; subst y
            norm_num [Zdy,ZdI,T]
end
end CutArithmetic
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
inductive Zaj : Finset V → Type _
  | atom (A : Finset V) (hr : r∈A) (hc : Zay G A) (hn : 2≤ A.card) : Zaj A
  | merge {T A B : Finset V} (h : Zav G T A B r) (left : Zaj A) (right : Zaj B) : Zaj T
def Zaj.parts {A : Finset V} (F : Zaj G r A) : List ℕ :=
  match F with
  | .atom A _ _ _ => [A.card-1]
  | .merge _ L R => L.parts++R.parts
theorem Zaj.ZiD {A : Finset V} (F : Zaj G r A) : F.parts≠[]:=by
  induction F <;> simp [Zaj.parts, *]
theorem Zaj.ZiE {A : Finset V} (F : Zaj G r A) : ∀ n∈F.parts,1≤ n:=by
  induction F with
  | atom A hr hc hn => simp [Zaj.parts]; omega
  | merge h L R ihL ihR =>
    intro n hn
    rw [Zaj.parts,List.mem_append] at hn
    exact hn.elim (ihL n) (ihR n)
set_option maxHeartbeats 2000000 in
theorem Zaj.ZiF {A : Finset V} (F : Zaj G r A) : F.parts.sum=A.card-1:=by
  induction F with
  | atom A hr hc hn => simp [Zaj.parts]
  | @merge T A B h L R ihL ihR =>
    rw [Zaj.parts,List.sum_append,ihL,ihR]
    have hcard:=h.Zmb G
    have ha:=Finset.card_pos.mpr ⟨r,h.ZlL G⟩
    have hb:=Finset.card_pos.mpr ⟨r,h.ZlT G⟩
    omega
theorem Zec (l : List ℕ) : 1≤(l.map (fun n : ℕ=>1+T (n:ℝ))).prod:=by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h : 0≤ T (x:ℝ):=by unfold T; positivity
    rw [List.map_cons,List.prod_cons]
    nlinarith [mul_nonneg h (show 0≤(l.map (fun n : ℕ=>1+T (n:ℝ))).prod by linarith)]
set_option maxHeartbeats 2000000 in
theorem ZdJ (R : ℝ) (l : List ℕ) :
    ZdI R l=(l.map (fun n : ℕ=>T (n:ℝ))).sum+R*(l.map (fun n : ℕ=>1+T (n:ℝ))).prod:=by
  induction l generalizing R with
  | nil => simp [ZdI]
  | cons x l ih =>
    rw [ZdN,ih]
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    ring
set_option maxHeartbeats 2000000 in
theorem Zaj.Zln {A : Finset V} (F : Zaj G r A) :
    (F.parts.map (fun n : ℕ=>1+T (n:ℝ))).prod≤((Zlx G A r).card:ℝ):=by
  induction F with
  | atom A hr hc hn =>
    have h:=hc.ZlH G hn hr
    have hh : (A.card:ℝ)*((A.card-1:ℕ):ℝ)+2≤ 2*((Zlx G A r).card:ℝ):=by exact_mod_cast h
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
    simp [Zaj.parts]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    unfold T
    nlinarith
  | @merge T₀ A B h L R ihL ihR =>
    rw [Zaj.parts,List.map_append,List.prod_append,h.ZlH G,Nat.cast_mul]
    exact mul_le_mul ihL ihR (by linarith [Zec (Zaj.parts G r R)]) (by positivity)
set_option maxHeartbeats 2000000 in
theorem Zaj.ZaX {A : Finset V} (F : Zaj G r A) :
    (F.parts.map (fun n : ℕ=>T (n:ℝ))).sum≤((ZaY G A r).card:ℝ):=by
  induction F with
  | atom A hr hc hn =>
    have h:=Zcn G (A.erase r) (hc.2 r hr)
    rw [←Zbe G A r,Finset.card_erase_of_mem hr] at h
    have hh : ((A.card-1:ℕ):ℝ)*((A.card-1+1:ℕ):ℝ)≤ 2*((ZaY G A r).card:ℝ):=by exact_mod_cast h
    have he : A.card-1+1=A.card:=by omega
    rw [he,Nat.cast_sub (by omega),Nat.cast_one] at hh
    simp only [Zaj.parts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    unfold T; nlinarith
  | @merge T₀ A B h L R ihL ihR =>
    rw [Zaj.parts,List.map_append,List.sum_append,h.Zbb G,Nat.cast_add]
    linarith
theorem Zaj.ZnM {A : Finset V} (F : Zaj G r A) (R : ℝ) (hR : 0≤ R) :
    ZdI R F.parts≤((ZaY G A r).card:ℝ)+R*((Zlx G A r).card:ℝ):=by
  rw [ZdJ]
  exact add_le_add (F.ZaX) (mul_le_mul_of_nonneg_left F.Zln hR)
set_option maxHeartbeats 2000000 in
theorem ZdH (n : ℕ) (A : Finset V) (hn : A.card=n)
    (hr : r∈A) (hA : (G.induce (A:Set V)).Connected) (hA2 : 2≤ A.card)
    (hNo : ∀ x∈A,x≠r → x∉ZcR G A) :
    Nonempty (Zaj G r A):=by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hcut : r∈ZcR G A
    · obtain ⟨L,R,hs,hL,hR,hL2,hR2,hLT,hRT⟩:=Zmt G hA hr (Finset.mem_filter.mp hcut).2 hA2
      have hNL : ∀ x∈L,x≠r→x∉ZcR G L:=by
        intro x hx hn hc
        exact hNo x (hs.ZgA G hx) hn ((hs.ZcW G hx hn hR).mpr hc)
      have hNR : ∀ x∈R,x≠r→x∉ZcR G R:=by
        intro x hx hn hc
        exact hNo x (hs.ZkD G hx) hn ((hs.ZcX G hx hn hL).mpr hc)
      obtain ⟨FL⟩:=ih L.card (by omega) L rfl (hs.ZlL G) hL hL2 hNL
      obtain ⟨FR⟩:=ih R.card (by omega) R rfl (hs.ZlT G) hR hR2 hNR
      exact ⟨Zaj.merge hs FL FR⟩
    · have ht : Zay G A:=by
        refine ⟨hA,fun v hv=>?_⟩
        by_contra hn
        have hh : v∈ZcR G A:=Finset.mem_filter.mpr ⟨hv,hn⟩
        by_cases he : v=r
        · subst v; exact hcut hh
        · exact hNo v hv he hh
      exact ⟨Zaj.atom A hr ht hA2⟩
theorem ZdG (A : Finset V) (hr : r∈A) (hA : (G.induce (A:Set V)).Connected)
    (hA2 : 2≤ A.card) (hNo : ∀ x∈A,x≠r → x∉ZcR G A) : Nonempty (Zaj G r A) :=
  ZdH G r A.card A rfl hr hA hA2 hNo
set_option maxHeartbeats 2000000 in
theorem Zaj.ZiC {A : Finset V} (F : Zaj G r A)
    (hcut : r∈ZcR G A) : 2≤ F.parts.length:=by
  cases F with
  | atom A hr hc hn => exact ((Finset.mem_filter.mp hcut).2 (hc.2 r hr)).elim
  | merge h L R =>
    rw [Zaj.parts,List.length_append]
    have hl:=List.length_pos_iff.mpr L.ZiD
    have hr:=List.length_pos_iff.mpr R.ZiD
    omega
theorem Zaj.Zik {A : Finset V} (F : Zaj G r A) (R : ℝ) (hR : 3< R) :
    Zdy R (A.card-1)≤((ZaY G A r).card:ℝ)+R*((Zlx G A r).card:ℝ):=by
  have h:=ZdP R F.parts hR F.ZiD F.ZiE
  rw [F.ZiF] at h
  exact h.1.trans (F.ZnM G r R (by linarith))
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zgm (r : V) : Finset (Finset V) :=
  Finset.univ.filter fun B=>Zal G Finset.univ B ∧ B∩ZcR G Finset.univ={r}
theorem Zhr {r : V} {B : Finset V} :
    B∈Zgm G r ↔ Zal G Finset.univ B ∧ B∩ZcR G Finset.univ={r}:=by simp [Zgm]
def Zgn (r : V) : Finset V :=
  insert r ((Zgm G r).biUnion id)
def ZdA (r : V) : Finset V :=
  Finset.univ\(Zgn G r).erase r
theorem Zgv (r : V) : r∈Zgn G r:=by simp [Zgn]
theorem Zgo {r : V} {B : Finset V} (hB : B∈Zgm G r) :
    B⊆Zgn G r:=by
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨B,hB,hx⟩)
set_option maxHeartbeats 2000000 in
theorem Zgs {r x : V} (hx : x∈Zgn G r) (hne : x≠r) :
    x∉ZcR G Finset.univ:=by
  intro hcut
  rw [Zgn,Finset.mem_insert] at hx
  obtain ⟨B,hB,hxB⟩:=Finset.mem_biUnion.mp (hx.resolve_left hne)
  change x∈B at hxB
  have hh:=Finset.mem_inter.mpr ⟨hxB,hcut⟩
  rw [(Zhr G).mp hB |>.2] at hh
  exact hne (Finset.mem_singleton.mp hh)
set_option maxHeartbeats 2000000 in
theorem Zgr (hG : G.Connected) {r x y : V}
    (hx : x∈Zgn G r) (hne : x≠r) (ha : G.Adj x y) : y∈Zgn G r:=by
  have hnon:=Zgs G hx hne
  rw [Zgn,Finset.mem_insert] at hx
  obtain ⟨B,hB,hxB⟩:=Finset.mem_biUnion.mp (hx.resolve_left hne)
  obtain ⟨A,hA,hxA,hyA⟩:=Zhf G (Finset.mem_univ x) (Finset.mem_univ y) ha
  have he : A=B:=by
    by_contra hh
    exact hnon (Zhg G hG hA ((Zhr G).mp hB).1 hh hxA hxB)
  subst A
  exact Zgo G hB hyA
set_option maxHeartbeats 2000000 in
theorem Zei (hG : G.Connected) (r : V) :
    Split G (Zgn G r) (ZdA G r) r:=by
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [ZdA,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_erase]
    tauto
  · ext x
    simp only [ZdA,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_erase,Finset.mem_singleton]
    by_cases he : x=r
    · subst x; simp [Zgv]
    · simp [he]
  · intro x hx y hy hxr hyr ha
    have hyF:=Zgr G hG hx hxr ha
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mpr ⟨hyr,hyF⟩)
theorem ZdM (hG : G.Connected) (r : V) :
    (G.induce (Zgn G r:Set V)).Connected:=by
  have hs:=Zei G hG r
  have h:=hs.Zcs G (S:=Finset.univ) (Finset.mem_univ r) (by rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG)
  rwa [Finset.univ_inter] at h
theorem Zef (hG : G.Connected) (r : V) :
    (G.induce (ZdA G r:Set V)).Connected:=by
  have hs:=Zei G hG r
  have h:=hs.Zct G (S:=Finset.univ) (Finset.mem_univ r) (by rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG)
  rwa [Finset.univ_inter] at h
theorem ZdV (hG : G.Connected) (r : V) :
    ∀ x∈Zgn G r,x≠r→x∉ZcR G (Zgn G r):=by
  intro x hx hne hc
  exact Zgs G hx hne (((Zei G hG r).ZcW G hx hne (Zef G hG r)).mpr hc)
set_option maxHeartbeats 2000000 in
theorem ZdB (r : V) :
    ZcR G Finset.univ⊆ZdA G r:=by
  intro x hx
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hh
  obtain ⟨hne,hxF⟩:=Finset.mem_erase.mp hh
  exact Zgs G hxF hne hx
set_option maxHeartbeats 2000000 in
theorem ZcV (hG : G.Connected) {B : Finset V} (hB : Zal G Finset.univ B)
    {r : V} (hrB : r∈B) (hr : r∈ZcR G Finset.univ) :
    ∃ A, Zal G Finset.univ A ∧ r∈A ∧ A≠B:=by
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ B hU hB
  have hC2:=(C.ZcK G hB.2.1 hB.2.2.1 r hrB).mp hr
  let S:=C.sets r
  let rS : ↥(S:Set V):=⟨r,C.root_mem r hrB⟩
  have hcard : Fintype.card ↥(S:Set V)=S.card:=Fintype.card_coe S
  letI : Nontrivial ↥(S:Set V):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hC2)
  obtain ⟨x,hx⟩:=(C.connected r hrB).preconnected.exists_adj_of_nontrivial rS
  have hxr : x.val≠r:=fun he=>hx.ne (Subtype.ext he.symm)
  have hxB:=C.Zis G hrB x.property hxr
  obtain ⟨A,hA,hrA,hxA⟩:=Zhf G (Finset.mem_univ r) (Finset.mem_univ x.val) hx
  exact ⟨A,hA,hrA,fun he=>hxB (he ▸ hxA)⟩
set_option maxHeartbeats 2000000 in
theorem Zgw (hG : G.Connected)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    (r s : Zae G) (hrs : (ZcC G).Adj r s)
    (huniq : ∀ t, (ZcC G).Adj r t → t=s) :
    2≤(Zgn G r.val).card:=by
  obtain ⟨hne,B,hB,hrB,hsB⟩:=(ZcI G).mp hrs
  obtain ⟨A,hA,hrA,hAB⟩:=ZcV G hG hB hrB r.property
  have hleaf : A∩ZcR G Finset.univ={r.val}:=by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hxA,hxC⟩:=Finset.mem_inter.mp hx
      apply Finset.mem_singleton.mpr
      by_contra hxr
      let t : Zae G:=⟨x,hxC⟩
      have ht : (ZcC G).Adj r t:=(ZcI G).mpr ⟨fun he=>hxr (congrArg Subtype.val he).symm,A,hA,hrA,hxA⟩
      have he:=congrArg Subtype.val (huniq t ht)
      change x=s.val at he
      rw [he] at hxA
      exact hAB (hA.Zdh G hB hrA hxA hrB hsB (fun h=>hne (Subtype.ext h)))
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hrA,r.property⟩)
  exact hA.2.2.1.trans (Finset.card_le_card (Zgo G ((Zhr G).mpr ⟨hA,hleaf⟩)))
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem Split.Zkk {A B : Finset V} {r : V} (h : Split G A B r) (K : SimpleGraph ↥(A:Set V)) :
    Split (Zkb G A K) A B r:=by
  refine ⟨h.cover,h.inter,?_⟩
  intro x hx y hy hxr hyr ha
  have hyA : y∉A:=fun hh=>hyr (h.Zdi G hh hy)
  exact h.nocross x hx y hy hxr hyr ((Zkd G A K (Or.inr hyA)).mp ha)
set_option maxHeartbeats 2000000 in
theorem Split.Zkg {A B : Finset V} {r : V} (h : Split G A B r) (K : SimpleGraph ↥(A:Set V)) :
    (Zkb G A K).induce (B:Set V)=G.induce (B:Set V):=by
  ext x y
  change (Zkb G A K).Adj x.val y.val ↔ G.Adj x.val y.val
  by_cases hx : x.val∈A <;> by_cases hy : y.val∈A
  · have he:=(h.Zdi G hx x.property).trans (h.Zdi G hy y.property).symm
    rw [he]; simp
  · exact Zkd G A K (Or.inr hy)
  · exact Zkd G A K (Or.inl hx)
  · exact Zkd G A K (Or.inl hx)
set_option maxHeartbeats 2000000 in
theorem Split.Zkh {A B : Finset V} {r : V} (h : Split G A B r)
    (K : SimpleGraph ↥(A:Set V)) (hK : K.Connected) (hB : (G.induce (B:Set V)).Connected) :
    (Zkb G A K).Connected:=by
  let G':=Zkb G A K
  have hA' : (G'.induce (A:Set V)).Connected:=by dsimp [G']; rw [Zke]; exact hK
  have hB' : (G'.induce (B:Set V)).Connected:=by dsimp [G']; rw [h.Zkg G K]; exact hB
  have hh:=G'.induce_union_connected hA'.preconnected hB'.preconnected ⟨r,h.ZlL G,h.ZlT G⟩
  rw [←Finset.coe_union,h.cover,Finset.coe_univ] at hh
  exact (SimpleGraph.induceUnivIso G').connected_iff.mp hh
set_option maxHeartbeats 2000000 in
theorem Split.Zki {A B : Finset V} {r : V} (h : Split G A B r)
    (K : SimpleGraph ↥(A:Set V)) :
    (Zcj (Zkb G A K) Finset.univ).card=
      (ZaY K Finset.univ ⟨r,h.ZlL G⟩).card+(ZaY G B r).card+
      (Zlx K Finset.univ ⟨r,h.ZlL G⟩).card*(Zlx G B r).card:=by
  let G':=Zkb G A K
  let rA : ↥(A:Set V):=⟨r,h.ZlL G⟩
  let rB : ↥(B:Set V):=⟨r,h.ZlT G⟩
  have hA' : G'.induce (A:Set V)=K:=Zke G A K
  have hB' : G'.induce (B:Set V)=G.induce (B:Set V):=h.Zkg G K
  have hN:=(h.Zkk G K).ZcQ G'
  have hAroot : (Zlx G' A r).card=(Zlx K Finset.univ rA).card:=by
    rw [←ZfG G' A rA,hA']
  have hBroot : (Zlx G' B r).card=(Zlx G B r).card:=by
    rw [←ZfG G' B rB,hB',ZfG G B rB]
  have hAavoid : (ZaY G' A r).card=(ZaY K Finset.univ rA).card:=by
    rw [←Zfu G' A rA,hA']
  have hBavoid : (ZaY G' B r).card=(ZaY G B r).card:=by
    rw [←Zfu G' B rB,hB',Zfu G B rB]
  rwa [hAavoid,hBavoid,hAroot,hBroot] at hN
set_option maxHeartbeats 2000000 in
theorem Split.Zkj {A B : Finset V} {r : V} (h : Split G A B r)
    (K : SimpleGraph ↥(A:Set V)) (hK : K.Connected) (hB : (G.induce (B:Set V)).Connected)
    (hA2 : 2≤ A.card) (hB2 : 2≤ B.card) :
    (ZcR (Zkb G A K) Finset.univ).card=
      ((ZcR K Finset.univ).erase ⟨r,h.ZlL G⟩).card+((ZcR G B).erase r).card+1:=by
  let G':=Zkb G A K
  let rA : ↥(A:Set V):=⟨r,h.ZlL G⟩
  let rB : ↥(B:Set V):=⟨r,h.ZlT G⟩
  have heA : G'.induce (A:Set V)=K:=Zke G A K
  have heB : G'.induce (B:Set V)=G.induce (B:Set V):=h.Zkg G K
  have hA' : (G'.induce (A:Set V)).Connected:=by rwa [heA]
  have hB' : (G'.induce (B:Set V)).Connected:=by rwa [heB]
  have hh:=(h.Zkk G K).ZcT G' hA' hB' hA2 hB2
  rw [←Zfy G' A rA,←Zfy G' B rB,heA,heB,Zfy G B rB] at hh
  exact hh
def Zll {W : Type*} [Fintype W] [DecidableEq W] (hcard : Fintype.card V=Fintype.card W)
    (r : V) (s : W) : V≃W :=
  let e:=Fintype.equivOfCardEq hcard
  e.trans (Equiv.swap (e r) s)
theorem Zlm {W : Type*} [Fintype W] [DecidableEq W] (hcard : Fintype.card V=Fintype.card W)
    (r : V) (s : W) : Zll hcard r s r=s:=by simp [Zll]
def Zep (V : Type*) [Fintype V] [DecidableEq V] (r : V) : SimpleGraph V :=
  let he : Fintype.card V=Fintype.card (Option (Fin (Fintype.card V-1))):=by
    simp only [Fintype.card_option,Fintype.card_fin]
    have h : 0< Fintype.card V:=Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  (Zen (Fintype.card V)).comap (Zll he r none)
def Zeq (r : V) : Zep V r≃g Zen (Fintype.card V) :=
  SimpleGraph.Iso.comap (Zll (by simp only [Fintype.card_option,Fintype.card_fin]; have h : 0< Fintype.card V:=Fintype.card_pos_iff.mpr ⟨r⟩; omega) r none) _
theorem Zer (r : V) : Zeq r r=none:=Zlm _ _ _
theorem Zet (r : V) : (Zep V r).Connected :=
  (Zeq r).connected_iff.mpr (ZeC (Fintype.card_pos_iff.mpr ⟨r⟩))
theorem Zeu (r : V) : ((ZcR (Zep V r) Finset.univ).erase r).card=0:=by
  rw [←ZfX (Zeq r) r,Zer,ZeD (Fintype.card_pos_iff.mpr ⟨r⟩)]
theorem Zev (r : V) :
    (Zlx (Zep V r) Finset.univ r).card=(Zlx (Zen (Fintype.card V)) Finset.univ none).card:=by
  rw [←ZfZ (Zeq r) r,Zer]
theorem Zes (r : V) :
    (ZaY (Zep V r) Finset.univ r).card=(ZaY (Zen (Fintype.card V)) Finset.univ none).card:=by
  rw [←ZfT (Zeq r) r,Zer]
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zdz (m : ℕ) (R : ℝ) :
    Zdy R m = ((ZaY (Zen (m+1)) Finset.univ none).card:ℝ)+
      R*((Zlx (Zen (m+1)) Finset.univ none).card:ℝ):=by
  rw [ZeB (by omega),ZeF (by omega)]
  have he : X ((m+1:ℕ):ℝ)=T (m:ℝ):=by unfold X T; push_cast; ring
  have hd : delta ((m+1:ℕ):ℝ)=(if m=2 then 1 else 0):=by
    unfold delta
    by_cases hm : m=2
    · subst m; norm_num
    · rw [if_neg hm,if_neg]
      intro hh
      have hh' : m+1=3:=by exact_mod_cast hh
      omega
  rw [he,hd]
  rfl
set_option maxHeartbeats 2000000 in
theorem Zgq {r s : V} (hG : G.Connected)
    (hr : r∈ZcR G Finset.univ) (hs : s∈ZcR G Finset.univ) (hrs : r≠s) :
    Disjoint (Zgn G r) (Zgn G s):=by
  rw [Finset.disjoint_left]
  intro x hxR hxS
  have hxr : x≠r:=by
    intro he
    subst x
    exact Zgs G hxS hrs hr
  have hxs : x≠s:=by
    intro he
    subst x
    exact Zgs G hxR hrs.symm hs
  have hnon:=Zgs G hxR hxr
  rw [Zgn,Finset.mem_insert] at hxR hxS
  obtain ⟨A,hA,hxA⟩:=Finset.mem_biUnion.mp (hxR.resolve_left hxr)
  obtain ⟨B,hB,hxB⟩:=Finset.mem_biUnion.mp (hxS.resolve_left hxs)
  have hA':=(Zhr G).mp hA
  have hB':=(Zhr G).mp hB
  have he : A=B:=by
    by_contra hn
    exact hnon (Zhg G hG hA'.1 hB'.1 hn hxA hxB)
  rw [he,hB'.2] at hA'
  exact hrs (Finset.singleton_injective hA'.2.symm)
set_option maxHeartbeats 2000000 in
theorem ZdC (hG : G.Connected)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    (hc : 3≤(ZcR G Finset.univ).card) (r : V) (hr : r∈ZcR G Finset.univ) :
    4≤(Zlx G (ZdA G r) r).card:=by
  have hn : 2≤ Fintype.card V:=by
    have hh:=Finset.card_le_card (ZcS G Finset.univ)
    rw [Finset.card_univ] at hh
    omega
  have ht:=ZcN G hG hn ⟨r,hr⟩ hsmall
  have hcard : Fintype.card (Zae G)=(ZcR G Finset.univ).card:=Fintype.card_coe _
  letI : Nontrivial (Zae G):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  obtain ⟨a,b,hab,ha,hb⟩:=ht.exists_ne_and_degree_eq_one
  let rT : Zae G:=⟨r,hr⟩
  obtain ⟨s,hsne,hsd⟩ : ∃ s : Zae G, s≠rT ∧ (ZcC G).degree s=1:=by
    by_cases he : a=rT
    · exact ⟨b,fun h=>hab (he.trans h.symm),hb⟩
    · exact ⟨a,he,ha⟩
  obtain ⟨t,hst,huniq⟩:=degree_eq_one_iff_existsUnique_adj.mp hsd
  have hsF:=Zgw G hG hsmall s t hst huniq
  have hsF' : ((Zgn G s.val).erase s.val).Nonempty:=by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Zgv G s.val)]
    omega
  obtain ⟨x,hx⟩:=hsF'
  obtain ⟨hxs,hxF⟩:=Finset.mem_erase.mp hx
  have hxnon:=Zgs G hxF hxs
  have hdis:=Zgq G hG hr s.property (fun he=>hsne (Subtype.ext he.symm))
  have hxR : x∈ZdA G r:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hxR=>Finset.disjoint_left.mp hdis (Finset.mem_erase.mp hxR).2 hxF⟩
  have hsub : insert x (ZcR G Finset.univ)⊆ZdA G r :=
    Finset.insert_subset_iff.mpr ⟨hxR,ZdB G r⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxnon] at hh
  have hroot:=ZlE G (Zef G hG r) ((Zei G hG r).ZlT G)
  omega
set_option maxHeartbeats 2000000 in
theorem Zgt (hG : G.Connected) (r : V)
    (hF2 : 2≤(Zgn G r).card) (hR2 : 2≤(ZdA G r).card)
    (hR4 : 4≤(Zlx G (ZdA G r) r).card)
    (hmin : ∀ K : SimpleGraph V, K.Connected →
      (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card) :
    ∃ F : Zaj G r (Zgn G r),
      ((ZaY G (Zgn G r) r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum ∧
      ((Zlx G (Zgn G r) r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod ∧
      ((F.parts=[(Zgn G r).card-1] ∧ (Zgn G r).card-1≠2) ∨ F.parts=[1,1]):=by
  let A:=Zgn G r
  let B:=ZdA G r
  let R : ℝ:=(Zlx G B r).card
  let rA : ↥(A:Set V):=⟨r,Zgv G r⟩
  let K:=Zep ↥(A:Set V) rA
  let G':=Zkb G A K
  have hs:=Zei G hG r
  have hA:=ZdM G hG r
  have hB:=Zef G hG r
  obtain ⟨F⟩:=ZdG G r A (Zgv G r) hA hF2 (ZdV G hG r)
  have hK:=Zet rA
  have hG':=hs.Zkh G K hK hB
  have hAcut : ((ZcR G A).erase r).card=0:=by
    apply Finset.card_eq_zero.mpr
    ext x
    simp only [Finset.mem_erase,Finset.notMem_empty,iff_false,not_and]
    intro hne hc
    exact ZdV G hG r x (ZcS G A hc) hne hc
  have hh:=hs.ZcT G hA hB hF2 hR2
  rw [hAcut] at hh
  have hKcut:=hs.Zkj G K hK hB hF2 hR2
  rw [Zeu rA] at hKcut
  have hcutEq : (ZcR G' Finset.univ).card=(ZcR G Finset.univ).card:=hKcut.trans hh.symm
  have hcomp:=hmin G' hG' hcutEq
  have hKcount:=hs.Zki G K
  rw [Zev rA,Zes rA] at hKcount
  have hAc : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  rw [hAc] at hKcount
  have hGcount:=hs.ZcQ G
  rw [hKcount,hGcount] at hcomp
  change (ZaY G A r).card+(ZaY G B r).card+(Zlx G A r).card*(Zlx G B r).card≤
    (ZaY (Zen A.card) Finset.univ none).card+(ZaY G B r).card+(Zlx (Zen A.card) Finset.univ none).card*(Zlx G B r).card at hcomp
  change 4≤(Zlx G B r).card at hR4
  change 2≤ A.card at hF2
  have hcomp' :
    ((ZaY G A r).card:ℝ)+R*((Zlx G A r).card:ℝ)≤
    ((ZaY (Zen A.card) Finset.univ none).card:ℝ)+R*((Zlx (Zen A.card) Finset.univ none).card:ℝ):=by
    have hh : (ZaY G A r).card+(Zlx G A r).card*(Zlx G B r).card≤
      (ZaY (Zen A.card) Finset.univ none).card+(Zlx (Zen A.card) Finset.univ none).card*(Zlx G B r).card:=by omega
    have hc : ((ZaY G A r).card:ℝ)+((Zlx G A r).card:ℝ)*R≤
      ((ZaY (Zen A.card) Finset.univ none).card:ℝ)+((Zlx (Zen A.card) Finset.univ none).card:ℝ)*R:=by dsimp [R]; exact_mod_cast hh
    linarith
  have he : A.card-1+1=A.card:=by omega
  have hw:=Zdz (A.card-1) R
  rw [he] at hw
  rw [←hw] at hcomp'
  have hR : 3< R:=by dsimp [R]; exact_mod_cast (show 3<(Zlx G B r).card by omega)
  have hminF:=F.Zik G r R hR
  have hlow:=F.ZnM G r R (by linarith)
  have hg:=ZdP R F.parts hR (F.ZiD G r) (F.ZiE G r)
  rw [F.ZiF G r] at hg
  have heF : Zdy R (A.card-1)=ZdI R F.parts:=by linarith [hg.1]
  have heW : ZdI R F.parts=((ZaY G A r).card:ℝ)+R*((Zlx G A r).card:ℝ):=by linarith
  rw [ZdJ] at heW
  have hroot:=F.Zln G r
  have havoid:=F.ZaX G r
  have hRp : 0< R:=by linarith
  have hprod : 0≤ R*(((Zlx G A r).card:ℝ)-(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod):=mul_nonneg hRp.le (sub_nonneg.mpr hroot)
  have hrootEq : ((Zlx G A r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod:=by
    by_contra hn
    have hm:=mul_pos hRp (show 0<((Zlx G A r).card:ℝ)-(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod by exact sub_pos.mpr (lt_of_le_of_ne hroot (fun he=>hn he.symm)))
    nlinarith only [hm,heW,havoid]
  have havoidEq : ((ZaY G A r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum:=by rw [hrootEq] at heW; linarith
  exact ⟨F,havoidEq,hrootEq,hg.2 heF⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
set_option maxHeartbeats 2000000 in
theorem Zaj.Zmd {A : Finset V} (F : Zaj G r A)
    (hparts : F.parts.length=1) : Zay G A:=by
  cases F with
  | atom A hr hA hn => exact hA
  | merge h L R =>
    rw [Zaj.parts,List.length_append] at hparts
    have h₁:=List.length_pos_iff.mpr (L.ZiD G r)
    have h₂:=List.length_pos_iff.mpr (R.ZiD G r)
    omega
set_option maxHeartbeats 2000000 in
theorem Zaj.ZaD {A : Finset V} (F : Zaj G r A)
    (ho : ∀ m∈F.parts,m=1) :
    ∀ x∈A, ∀ y∈A, G.Adj x y ↔ x≠y ∧ (x=r ∨ y=r):=by
  induction F with
  | atom A hr hA hn =>
    have hh:=ho (A.card-1) (by simp [Zaj.parts])
    have hcard : A.card=2:=by omega
    intro x hx y hy
    by_cases he : x=y
    · subst y; simp
    have hxy : ({x,y}:Finset V)=A:=Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩) (by rw [Finset.card_pair he,hcard])
    have hrxy : r∈({x,y}:Finset V):=hxy.symm ▸ hr
    constructor
    · intro ha
      rcases Finset.mem_insert.mp hrxy with hh|hh
      · exact ⟨he,Or.inl hh.symm⟩
      · exact ⟨he,Or.inr (Finset.mem_singleton.mp hh).symm⟩
    · intro h
      exact (Ziv he).mp (hxy.symm ▸ hA.1)
  | @merge T₀ L R h FL FR ihL ihR =>
    have hL : ∀ m∈FL.parts,m=1:=fun m hm=>ho m (by rw [Zaj.parts,List.mem_append]; exact Or.inl hm)
    have hR : ∀ m∈FR.parts,m=1:=fun m hm=>ho m (by rw [Zaj.parts,List.mem_append]; exact Or.inr hm)
    intro x hx y hy
    rcases h.mem_or G hx with hxL|hxR <;> rcases h.mem_or G hy with hyL|hyR
    · exact ihL hL x hxL y hyL
    · constructor
      · intro ha
        refine ⟨ha.ne,?_⟩
        by_contra! hn
        exact h.nocross x hxL y hyR hn.1 hn.2 ha
      · rintro ⟨hne,he|he⟩
        · subst x; exact (ihR hR r (h.ZlT G) y hyR).mpr ⟨hne,Or.inl rfl⟩
        · subst y; exact (ihL hL x hxL r (h.ZlL G)).mpr ⟨hne,Or.inr rfl⟩
    · constructor
      · intro ha
        refine ⟨ha.ne,?_⟩
        by_contra! hn
        exact h.nocross y hyL x hxR hn.2 hn.1 ha.symm
      · rintro ⟨hne,he|he⟩
        · subst x; exact (ihL hL r (h.ZlL G) y hyL).mpr ⟨hne,Or.inl rfl⟩
        · subst y; exact (ihR hR x hxR r (h.ZlT G)).mpr ⟨hne,Or.inr rfl⟩
    · exact ihR hR x hxR y hyR
set_option maxHeartbeats 2000000 in
theorem Zaj.ZaE {A : Finset V} (F : Zaj G r A) (hr : r∈A)
    (hA : A.card≤ 3) (ho : ∀ m∈F.parts,m=1) :
    ∃ e : G.induce (A:Set V) ≃g Zen A.card, e ⟨r,hr⟩=none:=by
  have hpos : 0< A.card:=Finset.card_pos.mpr ⟨r,hr⟩
  have hcard : Fintype.card ↥(A:Set V)=Fintype.card (Option (Fin (A.card-1))):=by
    rw [show Fintype.card ↥(A:Set V)=A.card from Fintype.card_coe A,Fintype.card_option,Fintype.card_fin]; omega
  let f:=Zll hcard (⟨r,hr⟩:↥(A:Set V)) none
  have hf : f ⟨r,hr⟩=none:=Zlm hcard _ _
  let e : G.induce (A:Set V) ≃g Zen A.card :=
    {toEquiv:=f,map_rel_iff':=by
      intro x y
      rw [ZeG hA]
      change (ZmC _).Adj (f x) (f y) ↔ G.Adj x.val y.val
      have hfx : f x=none ↔ x.val=r:=by
        rw [←hf]
        exact ⟨fun he=>congrArg Subtype.val (f.injective he),fun he=>congrArg f (Subtype.ext he)⟩
      have hfy : f y=none ↔ y.val=r:=by
        rw [←hf]
        exact ⟨fun he=>congrArg Subtype.val (f.injective he),fun he=>congrArg f (Subtype.ext he)⟩
      have hne : f x≠f y ↔ x.val≠y.val :=
        ⟨fun h he=>h (congrArg f (Subtype.ext he)),fun h he=>h (congrArg Subtype.val (f.injective he))⟩
      rw [ZmC,SimpleGraph.fromRel_adj,hne,hfx,hfy,F.ZaD G r ho x.val x.property y.val y.property]
      constructor
      · rintro ⟨hn,h|h⟩
        · exact ⟨hn,Or.inl h.1⟩
        · exact ⟨hn,Or.inr h.1⟩
      · rintro ⟨hn,hx|hy⟩
        · exact ⟨hn,Or.inl ⟨hx,fun h=>hn (hx.trans (hfy.mp h).symm)⟩⟩
        · exact ⟨hn,Or.inr ⟨hy,fun h=>hn ((hfx.mp h).trans hy.symm)⟩⟩}
  exact ⟨e,hf⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
set_option maxHeartbeats 2000000 in
theorem Zaj.Zij {A : Finset V} (F : Zaj G r A) (hr : r∈A)
    (hA2 : 2≤ A.card)
    (hs : ((ZaY G A r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum)
    (hh : ((Zlx G A r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod)
    (hp : (F.parts=[A.card-1] ∧ A.card-1≠2) ∨ F.parts=[1,1]) :
    ∃ e : G.induce (A:Set V) ≃g Zen A.card, e ⟨r,hr⟩=none:=by
  rcases hp with ⟨hp,hn⟩|hp
  · by_cases hA3 : A.card≤ 3
    · apply F.ZaE G r hr hA3
      intro m hm
      rw [hp,List.mem_singleton] at hm
      omega
    · have hB:=F.Zmd G r (by rw [hp]; simp)
      let U:=G.induce (A:Set V)
      let n:=A.card-1
      let rA : ↥(A:Set V):=⟨r,hr⟩
      have hcard : Fintype.card ↥(A:Set V)=n+1:=by rw [show Fintype.card ↥(A:Set V)=A.card from Fintype.card_coe A]; dsimp [n]; omega
      have hn2 : 2≤ n:=by dsimp [n]; omega
      have hne : n+1=A.card:=by dsimp [n]; omega
      have hN : (Zcj U Finset.univ).card=n*(n+1)+1:=by
        rw [Zfv G A]
        have hN':=ZbN G A r
        rw [hp] at hs hh
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.prod_cons,List.prod_nil,mul_one] at hs hh
        have hNreal : ((Zcj G A).card:ℝ)=((ZaY G A r).card:ℝ)+((Zlx G A r).card:ℝ):=by exact_mod_cast hN'
        rw [hs,hh] at hNreal
        change ((Zcj G A).card:ℝ)=T (n:ℝ)+(1+T (n:ℝ)) at hNreal
        unfold T at hNreal
        have he : ((Zcj G A).card:ℝ)=(n:ℝ)*(n+1)+1:=by linarith
        exact_mod_cast he
      obtain ⟨e,he⟩:=((Znp G A).mp hB).ZkV U hn2 hcard hN rA
      let P (m : ℕ) : Prop:=∃ f : ZkJ m ≃g U, ∀ x : Fin m, x.val=0 → f x=rA
      have hP : P (n+1):=by
        refine ⟨e,fun x hx=>?_⟩
        rw [show x=(⟨0,by omega⟩:Fin (n+1)) from Fin.ext hx]; exact he
      have hP' : P A.card:=hne ▸ hP
      obtain ⟨f,hf⟩:=hP'
      let iso:=f.symm.trans (Zey A.card (by omega)).symm
      refine ⟨iso,?_⟩
      apply (Zey A.card (by omega)).toEquiv.injective
      apply f.toEquiv.injective
      change f ((Zey A.card (by omega)) (iso rA))=f ((Zey A.card (by omega)) none)
      have he₁ : (Zey A.card (by omega)) (iso rA)=f.symm rA:=by
        change (Zey A.card (by omega)) ((Zey A.card (by omega)).symm (f.symm rA))=_
        exact (Zey A.card (by omega)).toEquiv.apply_symm_apply _
      rw [he₁]
      have he₂ : ((Zey A.card (by omega)) none).val=0:=rfl
      rw [hf _ he₂]
      exact f.toEquiv.apply_symm_apply _
  · have hsum:=F.ZiF G r
    rw [hp] at hsum
    simp at hsum
    apply F.ZaE G r hr (by omega)
    rw [hp]
    simp
set_option maxHeartbeats 2000000 in
theorem Zgp (hG : G.Connected)
    (hF2 : 2≤(Zgn G r).card) (hR2 : 2≤(ZdA G r).card)
    (hR4 : 4≤(Zlx G (ZdA G r) r).card)
    (hmin : ∀ K : SimpleGraph V, K.Connected →
      (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card) :
    ∃ e : G.induce (Zgn G r:Set V) ≃g Zen (Zgn G r).card,
      e ⟨r,Zgv G r⟩=none:=by
  obtain ⟨F,hs,hh,hp⟩:=Zgt G hG r hF2 hR2 hR4 hmin
  exact F.Zij G r (Zgv G r) hF2 hs hh hp
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zig (a b : ℕ) : (Fin 1⊕(Fin (a-1)⊕Fin (b-1))):=Sum.inl 0
set_option maxHeartbeats 2000000 in
theorem Zcc {a b : ℕ} (ha : a≤ 3) (hb : b≤ 3)
    (x y : Fin 1⊕(Fin (a-1)⊕Fin (b-1))) :
    (ZbT a 1 b (by decide)).Adj x y ↔ x≠y ∧ (x=Zig a b ∨ y=Zig a b):=by
  let e:=ZbQ a 1 b (by decide)
  obtain ⟨x,rfl⟩:=e.toEquiv.surjective x
  obtain ⟨y,rfl⟩:=e.toEquiv.surjective y
  change (ZbT a 1 b (by decide)).Adj (e x) (e y) ↔ _
  rw [e.map_rel_iff]
  have he : ∀ x y : Fin 1, x=y:=by intro x y; apply Fin.ext; have hx:=x.isLt; have hy:=y.isLt; omega
  rcases x with (x|x)|x <;> rcases y with (y|y)|y
  · have hx : x=0:=he x 0
    have hy : y=0:=he y 0
    subst x; subst y
    simp
  all_goals simp [ZbR,ZeT,ZeG ha,ZeG hb,ZmC,Zig, e,ZbQ,ZbP,he]
  all_goals first | tauto | aesop
set_option maxHeartbeats 2000000 in
theorem ZmG (r : V) (a b : ℕ) (ha : 2≤ a) (hb : 2≤ b) (ha3 : a≤ 3) (hb3 : b≤ 3)
    (hn : Fintype.card V=a+b-1)
    (hG : ∀ x y : V,G.Adj x y ↔ x≠y∧(x=r∨y=r)) :
    Nonempty (G ≃g ZbT a 1 b (by decide)):=by
  have he : Fintype.card V=Fintype.card (Fin 1⊕(Fin (a-1)⊕Fin (b-1))):=by rw [Zcd a 1 b ha hb,hn]; omega
  let e:=Zll he r (Zig a b)
  have hr : e r=Zig a b:=Zlm he _ _
  refine ⟨{toEquiv:=e,map_rel_iff':=?_}⟩
  intro x y
  rw [Zcc ha3 hb3,hG,←hr]
  exact ⟨fun h=>⟨fun hxy=>h.1 (congrArg e hxy),h.2.elim (fun he=>Or.inl (e.injective he)) (fun he=>Or.inr (e.injective he))⟩,
    fun h=>⟨fun hxy=>h.1 (e.injective hxy),h.2.elim (fun he=>Or.inl (congrArg e he)) (fun he=>Or.inr (congrArg e he))⟩⟩
set_option maxHeartbeats 2000000 in
def ZbU (a b : ℕ) :
    ZbT a 1 b (by decide) ≃g ZeT (Zen a) none (Zen b):=by
  let e:=Zjp a
  have he : e (Sum.inl (⟨0,by decide⟩:Fin 1))=none:=rfl
  let f : Zen b ≃g Zen b:=⟨Equiv.refl _,Iff.rfl⟩
  have hf : f none=none:=rfl
  exact (ZbQ a 1 b (by decide)).symm.trans
    (ZeR e f _ none he hf)
set_option maxHeartbeats 2000000 in
theorem Split.Zny {A B : Finset V} {r : V} (h : Split G A B r) {a b : ℕ}
    (eA : G.induce (A:Set V) ≃g Zen a) (heA : eA ⟨r,h.ZlL G⟩=none)
    (eB : G.induce (B:Set V) ≃g Zen b) (heB : eB ⟨r,h.ZlT G⟩=none) :
    Nonempty (G ≃g ZbT a 1 b (by decide)):=by
  let rB : ↥(B:Set V):=⟨r,h.ZlT G⟩
  let eQ:=(Zlt (G.induce (B:Set V)) rB).trans eB
  have heQ : eQ none=none:=heB
  exact ⟨(h.ZeU G).symm.trans ((ZeR eA eQ _ none heA heQ).trans (ZbU a b).symm)⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
set_option maxHeartbeats 2500000 in
theorem Zaj.ZnA (F : Zaj G r Finset.univ)
    (hs : ((ZaY G Finset.univ r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum)
    (hh : ((Zlx G Finset.univ r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod)
    (hm : 5≤ F.parts.sum) (hp : F.parts.Perm [1,F.parts.sum-1]) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧Nonempty (G ≃g ZbT a 1 b (by decide)):=by
  have hlen : F.parts.length=2:=hp.length_eq
  cases F with
  | atom A hr hc hn => simp [Zaj.parts] at hlen
  | @merge U A B h FL FR =>
    have hLpos:=List.length_pos_iff.mpr (FL.ZiD G r)
    have hRpos:=List.length_pos_iff.mpr (FR.ZiD G r)
    rw [Zaj.parts,List.length_append] at hlen
    obtain ⟨x,hx⟩:=List.length_eq_one_iff.mp (show FL.parts.length=1 by omega)
    obtain ⟨y,hy⟩:=List.length_eq_one_iff.mp (show FR.parts.length=1 by omega)
    have hAcard:=FL.ZiF G r
    have hBcard:=FR.ZiF G r
    rw [hx] at hAcard; simp only [List.sum_cons,List.sum_nil,add_zero] at hAcard
    rw [hy] at hBcard; simp only [List.sum_cons,List.sum_nil,add_zero] at hBcard
    have hxpos:=FL.ZiE G r x (by rw [hx]; simp)
    have hypos:=FR.ZiE G r y (by rw [hy]; simp)
    rw [Zaj.parts,hx,hy] at hm hp hs hh
    simp only [List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,add_zero] at hm hp
    have hxmem:=hp.mem_iff.mp (show x∈[x,y] by simp)
    have hymem:=hp.mem_iff.mp (show y∈[x,y] by simp)
    simp only [List.mem_cons,List.mem_nil_iff,false_or] at hxmem hymem
    have h1mem : (1:ℕ)∈[x,y]:=hp.mem_iff.mpr (by simp)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h1mem
    have hcase : (x=1∧4≤ y)∨(y=1∧4≤ x):=by omega
    have hcut : Split G A B r:=⟨h.cover,h.inter,h.nocross⟩
    have hsa:=FL.ZaX G r
    have hsb:=FR.ZaX G r
    have hha:=FL.Zln G r
    have hhb:=FR.Zln G r
    rw [hx] at hsa hha
    rw [hy] at hsb hhb
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.prod_cons,List.prod_nil,add_zero,mul_one] at hsa hsb hha hhb hs hh
    have hS:=h.Zbb G
    have hH:=h.ZlH G
    have hSr : ((ZaY G Finset.univ r).card:ℝ)=((ZaY G A r).card:ℝ)+((ZaY G B r).card:ℝ):=by exact_mod_cast hS
    have hHr : ((Zlx G Finset.univ r).card:ℝ)=((Zlx G A r).card:ℝ)*((Zlx G B r).card:ℝ):=by exact_mod_cast hH
    have hsaeq : ((ZaY G A r).card:ℝ)=T (x:ℝ):=by linarith
    have hsbeq : ((ZaY G B r).card:ℝ)=T (y:ℝ):=by linarith
    have hxR : 0≤(x:ℝ):=by positivity
    have hyR : 0≤(y:ℝ):=by positivity
    have hxp : 0< 1+T (x:ℝ):=by unfold T; positivity
    have hyp : 0< 1+T (y:ℝ):=by unfold T; positivity
    have hhaeq : ((Zlx G A r).card:ℝ)=1+T (x:ℝ):=by
      by_contra hn
      have hlt : 1+T (x:ℝ)<((Zlx G A r).card:ℝ):=lt_of_le_of_ne hha (Ne.symm hn)
      have h1:=mul_lt_mul_of_pos_right hlt hyp
      have h2:=mul_le_mul_of_nonneg_left hhb (show 0≤((Zlx G A r).card:ℝ) by exact_mod_cast (Nat.zero_le (Zlx G A r).card))
      have hlt':=lt_of_lt_of_le h1 h2
      rw [←hHr,hh] at hlt'
      exact (lt_irrefl _ hlt').elim
    have hhbeq : ((Zlx G B r).card:ℝ)=1+T (y:ℝ):=by
      rw [hhaeq] at hHr
      by_contra hn
      have hlt : 1+T (y:ℝ)<((Zlx G B r).card:ℝ):=lt_of_le_of_ne hhb (Ne.symm hn)
      have h1:=mul_lt_mul_of_pos_left hlt hxp
      rw [←hHr,hh] at h1
      exact (lt_irrefl _ h1).elim
    have hxne : x≠2:=by omega
    have hyne : y≠2:=by omega
    obtain ⟨eA,heA⟩:=FL.Zij G r (h.ZlL G) (by omega)
      (by rw [hx]; simpa using hsaeq) (by rw [hx]; simpa using hhaeq)
      (Or.inl ⟨by rw [hx,hAcard],by omega⟩)
    obtain ⟨eB,heB⟩:=FR.Zij G r (h.ZlT G) (by omega)
      (by rw [hy]; simpa using hsbeq) (by rw [hy]; simpa using hhbeq)
      (Or.inl ⟨by rw [hy,hBcard],by omega⟩)
    rcases hcase with ⟨hx1,hy4⟩|⟨hy1,hx4⟩
    · exact ⟨A.card,B.card,by omega,by omega,hcut.Zny G eA heA eB heB⟩
    · exact ⟨B.card,A.card,by omega,by omega,(hcut.symm G).Zny G eB heB eA heA⟩
end
end CutGraph
namespace CutArithmetic
open CutGraph
noncomputable section
open scoped Classical
def ZdE (m : ℕ) : ℝ :=
  if m≤ 4 then (m:ℝ)+2^m else 3+3*T ((m-1:ℕ):ℝ)
set_option maxHeartbeats 2000000 in
theorem Zds (k : ℕ) : 3*((k+4:ℕ):ℝ)≤(2:ℝ)^(k+4):=by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k+1+4=k+4+1 by omega,pow_succ]
    push_cast at *
    have h : 0≤(k:ℝ):=by positivity
    nlinarith
set_option maxHeartbeats 2000000 in
theorem ZmJ (k : ℕ) :
    3+3*T ((k+4:ℕ):ℝ)<((k+5:ℕ):ℝ)+2^(k+5):=by
  induction k with
  | zero => norm_num [T]
  | succ k ih =>
    have hh:=Zds (k+1)
    rw [show k+1+5=k+5+1 by omega,pow_succ]
    push_cast at *
    unfold T at *
    have h : 0≤(k:ℝ):=by positivity
    nlinarith
set_option maxHeartbeats 2000000 in
theorem Znc (m : ℕ) :
    ZdE m≤(m:ℝ)+2^m ∧ (ZdE m=(m:ℝ)+2^m → m≤ 4):=by
  by_cases hm : m≤ 4
  · simp [ZdE,hm]
  · have he : m=m-5+5:=by omega
    have hs:=ZmJ (m-5)
    rw [show m-5+5=m by omega,show m-5+4=m-1 by omega] at hs
    rw [ZdE,if_neg hm]
    exact ⟨hs.le,fun he=>False.elim (hs.ne he)⟩
theorem Znb (m : ℕ) (hm : 2 ≤ m) :
    ZdE m≤ 3+3*T ((m-1:ℕ):ℝ) ∧
    (ZdE m=3+3*T ((m-1:ℕ):ℝ) → m=2 ∨ 5 ≤ m):=by
  by_cases h : m≤ 4
  · interval_cases m <;> norm_num [ZdE,T]
  · simp [ZdE,h,show 5 ≤ m by omega]
theorem Zeb (R : ℝ) {l k : List ℕ} (h : l.Perm k) : ZdI R l=ZdI R k:=by
  rw [ZdJ,ZdJ,(h.map (fun n : ℕ=>T (n:ℝ))).sum_eq,
    (h.map (fun n : ℕ=>1+T (n:ℝ))).prod_eq]
set_option maxHeartbeats 2000000 in
theorem Zea (a b : ℕ) (ha : 1≤ a) (hb : 1≤ b) :
    3+3*T ((a+b-1:ℕ):ℝ)≤ ZdI 1 [a,b] ∧
    (ZdI 1 [a,b]=3+3*T ((a+b-1:ℕ):ℝ)→a=1∨b=1):=by
  have haR : (1:ℝ)≤ a:=by exact_mod_cast ha
  have hbR : (1:ℝ)≤ b:=by exact_mod_cast hb
  rw [ZdJ]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.prod_cons,List.prod_nil,mul_one,one_mul]
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have he : T (a:ℝ)+T (b:ℝ)+(1+T (a:ℝ))*(1+T (b:ℝ))-(3+3*T ((a:ℝ)+b-1)) =
      (((a:ℝ)-1)*((b:ℝ)-1))*((a:ℝ)*b+2*((a:ℝ)+b)-8)/4:=by unfold T; ring
  by_cases ha1 : a=1
  · subst a; norm_num [T]; linarith
  · by_cases hb1 : b=1
    · subst b; norm_num [T]; linarith
    · have ha2 : (2:ℝ)≤ a:=by exact_mod_cast (show 2≤ a by omega)
      have hb2 : (2:ℝ)≤ b:=by exact_mod_cast (show 2≤ b by omega)
      have h1 : 0<((a:ℝ)-1)*((b:ℝ)-1):=mul_pos (by linarith) (by linarith)
      have h2 : 0<(a:ℝ)*b+2*((a:ℝ)+b)-8:=by nlinarith [mul_le_mul ha2 hb2 (by norm_num) (by linarith)]
      have hp:=mul_pos h1 h2
      exact ⟨by linarith,fun heq=>by linarith⟩
set_option maxHeartbeats 2000000 in
theorem Zee (l : List ℕ) (hl : l≠[]) (hp : ∀ x∈l,1≤ x) :
    2≤(l.map (fun x : ℕ=>1+T (x:ℝ))).prod:=by
  cases l with
  | nil => exact (hl rfl).elim
  | cons x t =>
    have hx : (1:ℝ)≤ x:=by exact_mod_cast hp x (by simp)
    have h1 : (2:ℝ)≤ 1+T (x:ℝ):=by unfold T; nlinarith
    have h2:=Zec t
    rw [List.map_cons,List.prod_cons]
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
set_option maxHeartbeats 2000000 in
theorem ZdS (a b : ℕ) (l : List ℕ) (ha : 1≤ a) (hb : 1≤ b)
    (hl : l≠[]) (hp : ∀ x∈l,1≤ x) (hab : 8≤(a+1)*(b+1)) :
    ZdI 1 ((a+b)::l)< ZdI 1 (a::b::l):=by
  let P:=(l.map (fun x : ℕ=>1+T (x:ℝ))).prod
  have hP : 2≤ P:=Zee l hl hp
  have hab' : (8:ℝ)≤((a:ℝ)+1)*((b:ℝ)+1):=by exact_mod_cast hab
  have hA : (1:ℝ)≤ a:=by exact_mod_cast ha
  have hB : (1:ℝ)≤ b:=by exact_mod_cast hb
  have he : ZdI 1 (a::b::l)-ZdI 1 ((a+b)::l)=
      (a:ℝ)*b*(P*(((a:ℝ)+1)*((b:ℝ)+1)/4-1)-1):=by
    rw [ZdJ,ZdJ]
    simp only [List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add,one_mul]
    unfold T
    dsimp [P,T]
    ring
  have hpos : 0< P*(((a:ℝ)+1)*((b:ℝ)+1)/4-1)-1:=by
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)≤((a:ℝ)+1)*((b:ℝ)+1)/4-1 by linarith) (show 0≤ P by linarith)]
  nlinarith [mul_pos (mul_pos (show 0<(a:ℝ) by linarith) (show 0<(b:ℝ) by linarith)) hpos]
set_option maxHeartbeats 2000000 in
theorem Zih (l : List ℕ) (h : ∀ m∈l,m=1) :
    ZdI 1 (2::l)=((2::l).sum:ℝ)+1+2^(2::l).sum:=by
  have hh:=ZdK 4 l h
  rw [ZdN]
  have he : T 2=3:=by norm_num [T]
  rw [Nat.cast_ofNat,he,show (1:ℝ)*(1+3)=4 by norm_num,hh.1]
  change 3+((l.length:ℝ)+4*2^l.length)=((2+l.sum:ℕ):ℝ)+1+2^(2+l.sum)
  rw [hh.2,Nat.cast_add,pow_add]
  norm_num
  ring
set_option maxHeartbeats 2000000 in
theorem ZdX (len : ℕ) :
    ∀ l : List ℕ, l.length=len → 2≤ l.length → (∀ x∈l,1≤ x) →
      ZdE l.sum≤ ZdI 1 l ∧
      (ZdE l.sum=ZdI 1 l →
        (l.sum≤ 4 ∧ ∀ x∈l,x=1) ∨ (5≤ l.sum ∧ l.Perm [1,l.sum-1])):=by
  induction len using Nat.strong_induction_on with
  | h n ih =>
    intro l hn hlen hpos
    let M:=l.mergeSort (· ≥ ·)
    have hperm : M.Perm l:=List.mergeSort_perm _ _
    have hmval : ZdI 1 M=ZdI 1 l:=Zeb 1 hperm
    have hmsum : M.sum=l.sum:=hperm.sum_eq
    have hmlen : M.length=n:=hperm.length_eq.trans hn
    have hmlen2 : 2≤ M.length:=by omega
    have hmp : ∀ x∈M,1≤ x:=fun x hx=>hpos x (hperm.mem_iff.mp hx)
    have hsort : M.Pairwise (· ≥ ·):=by
      dsimp [M]
      exact (List.sortedGE_mergeSort (l:=l)).pairwise
    have hmain : ZdE M.sum≤ ZdI 1 M ∧
      (ZdE M.sum=ZdI 1 M →
        (M.sum≤ 4 ∧ ∀ x∈M,x=1) ∨ (5≤ M.sum ∧ M.Perm [1,M.sum-1])):=by
      cases hM : M with
      | nil => simp [hM] at hmlen2
      | cons a t =>
        cases t with
        | nil => simp [hM] at hmlen2
        | cons b t =>
          rw [hM] at hsort hmp hmlen
          have ha:=hmp a (by simp)
          have hb:=hmp b (by simp)
          have hab : b≤ a:=(List.pairwise_cons.mp hsort).1 b (by simp)
          have htail : ∀ x∈t,x≤ b:=(List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1
          have htpos : ∀ x∈t,1≤ x:=fun x hx=>hmp x (by simp [hx])
          cases t with
          | nil =>
            simp only [hM,List.sum_cons,List.sum_nil,Nat.add_zero]
            have hend:=Znb (a+b) (by omega)
            have hp:=Zea a b ha hb
            refine ⟨hend.1.trans hp.1,?_⟩
            intro he
            have he' : ZdE (a+b)=3+3*T ((a+b-1:ℕ):ℝ):=by linarith [hend.1,hp.1]
            have hpair : ZdI 1 [a,b]=3+3*T ((a+b-1:ℕ):ℝ):=by linarith [he,he']
            have hcase:=hend.2 he'
            have hon:=hp.2 hpair
            rcases hcase with h|h
            · left; refine ⟨by omega,?_⟩
              intro x hx
              simp at hx
              rcases hx with rfl|rfl <;> omega
            · right; refine ⟨h,?_⟩
              rcases hon with h1|h1
              · subst a; simp
              · subst b
                simpa using (List.Perm.swap 1 a [])
          | cons x t =>
            have hne : x::t≠[]:=by simp
            by_cases hprod : 8≤(a+1)*(b+1)
            · have hs:=ZdS a b (x::t) ha hb hne htpos hprod
              have hlen' : ((a+b)::x::t).length< n:=by simp at hmlen ⊢; omega
              have hhp : ∀ z∈(a+b)::x::t,1≤ z:=by
                intro z hz; rcases List.mem_cons.mp hz with rfl|hz
                · omega
                · exact htpos z hz
              have hh:=(ih _ hlen' ((a+b)::x::t) rfl (by simp) hhp).1
              have he : ((a+b)::x::t).sum=(a::b::x::t).sum:=by simp [Nat.add_assoc]
              rw [←he]
              exact ⟨hh.trans hs.le,fun heq=>False.elim ((lt_of_le_of_lt hh hs).ne heq)⟩
            · have hbb : b=1:=by
                by_contra hn
                have : 2≤ b:=by omega
                have hh : 9≤(a+1)*(b+1):=by nlinarith
                omega
              have haa : a=1∨a=2:=by subst b; omega
              have ht1 : ∀ x'∈x::t,x'=1:=by intro x' hx'; have hh:=htail x' hx'; have hp:=htpos x' hx'; omega
              rcases haa with h1|h2
              · have ho : ∀ z∈a::b::x::t,z=1:=by
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl|hz
                  · exact h1
                  · rcases List.mem_cons.mp hz with rfl|hz
                    · exact hbb
                    · exact ht1 z hz
                have hh:=ZdK 1 (a::b::x::t) ho
                have hvalue : ZdI 1 (a::b::x::t)=((a::b::x::t).sum:ℝ)+2^(a::b::x::t).sum:=by rw [hh.2,hh.1,one_mul]
                rw [hvalue]
                exact ⟨(Znc _).1,fun he=>Or.inl ⟨(Znc _).2 he,ho⟩⟩
              · have ht1' : ∀ z∈b::x::t,z=1:=by
                  intro z hz; rcases List.mem_cons.mp hz with rfl|hz
                  · exact hbb
                  · exact ht1 z hz
                subst a
                rw [Zih _ ht1']
                exact ⟨by linarith [(Znc (2::b::x::t).sum).1],fun he=>by linarith [(Znc (2::b::x::t).sum).1]⟩
    refine ⟨by rw [←hmsum,←hmval]; exact hmain.1,?_⟩
    intro he
    rw [←hmsum,←hmval] at he
    rcases hmain.2 he with ⟨hm,ho⟩|⟨hm,hp⟩
    · exact Or.inl ⟨by rwa [hmsum] at hm,fun x hx=>ho x (hperm.mem_iff.mpr hx)⟩
    · exact Or.inr ⟨by rwa [hmsum] at hm, hperm.symm.trans (by rwa [hmsum] at hp)⟩
theorem ZdW (l : List ℕ) (hlen : 2≤ l.length) (hp : ∀ x∈l,1≤ x) :
    ZdE l.sum≤ ZdI 1 l ∧
      (ZdE l.sum=ZdI 1 l →
        (l.sum≤ 4 ∧ ∀ x∈l,x=1) ∨ (5≤ l.sum ∧ l.Perm [1,l.sum-1])) :=
  ZdX l.length l rfl hlen hp
end
end CutArithmetic
namespace CutArithmetic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem Zbr (a : ℕ) (l t p q R : ℝ)
    (ha : 2≤ a) (hl : 0≤ l) (ht : 1≤ t) (hR : 2≤ R) (hRa : (a:ℝ)≤ R)
    (hpq : p+q-2=X t+2*t) (hq : t≤ q-1) :
    prefS ((a:ℝ)+t) (l+1)+R*prefH ((a:ℝ)+t) (l+1) < beadS (a:ℝ) l p q+R*beadH (a:ℝ) l p q:=by
  by_cases h3 : 3≤ R
  · exact Zbq (a:ℝ) l t p q R (by exact_mod_cast ha) hl ht h3 hRa hpq hq
  · have ha2 : a=2:=by
      by_contra h
      have hh : (3:ℝ)≤ a:=by exact_mod_cast (show 3≤ a by omega)
      linarith
    subst a
    norm_num only [Nat.cast_ofNat] at *
    have hdiff:=Zbm 2 l t p q R
    have he : beadS 2 0 p q+R*beadH 2 0 p q-(prefS (2+t) 1+R*prefH (2+t) 1) =
        (R-1)*(q-1)+delta (2+t):=by
      unfold beadS beadH prefS prefH Zez Zeo X
      have hd : delta (2:ℝ)=0:=by norm_num [delta]
      rw [hd]
      unfold X at hpq
      linear_combination (R+2)*hpq
    have hcoeff : p-1-(X (2+t)-X 2)+R*(q-1)=(R-1)*(q-1):=by
      unfold X at *
      linarith
    rw [he,hcoeff] at hdiff
    have hd:=(Zdb (2+t)).1
    have hp : 1≤(R-1)*(q-1):=by nlinarith [mul_le_mul (show 1≤ R-1 by linarith) (show 1≤ q-1 by linarith) (by norm_num) (by linarith)]
    nlinarith [mul_nonneg hl (show 0≤(R-1)*(q-1) by linarith)]
end
end CutArithmetic
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
structure Zao (c : ℕ) where
  order : pathGraph c ≃g ZcC G
  bead : Fin (c-1)→Finset V
  bead_max : ∀ j, Zal G Finset.univ (bead j)
  bead_cuts : ∀ j, bead j∩ZcR G Finset.univ =
    {(order ⟨j.val,by have h:=j.isLt; omega⟩).val,(order ⟨j.val+1,by have h:=j.isLt; omega⟩).val}
def Zao.vertex {c : ℕ} (L : Zao G c) (i : Fin c) : V:=(L.order i).val
def Zgx {c : ℕ} (j : Fin (c-1)) : Fin c:=⟨j.val,by have h:=j.isLt; omega⟩
def ZkB {c : ℕ} (j : Fin (c-1)) : Fin c:=⟨j.val+1,by have h:=j.isLt; omega⟩
theorem Zao.ZnG {c : ℕ} (L : Zao G c) : Function.Injective (L.vertex G) :=
  fun _ _ h=>L.order.toEquiv.injective (Subtype.ext h)
theorem Zao.ZnE {c : ℕ} (L : Zao G c) (i : Fin c) : L.vertex G i∈ZcR G Finset.univ:=(L.order i).property
theorem Zao.ZnF {c : ℕ} (L : Zao G c) {x : V} (hx : x∈ZcR G Finset.univ) :
    ∃ i : Fin c, L.vertex G i=x:=by
  obtain ⟨i,hi⟩:=L.order.toEquiv.surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩
def Zao.flower {c : ℕ} (L : Zao G c) (i : Fin c) : Finset V:=Zgn G (L.vertex G i)
theorem Zao.Zbl {c : ℕ} (L : Zao G c) (j : Fin (c-1)) :
    L.bead j∩ZcR G Finset.univ={L.vertex G (Zgx j),L.vertex G (ZkB j)}:=L.bead_cuts j
theorem Zao.Zbo {c : ℕ} (L : Zao G c) (j : Fin (c-1)) :
    L.vertex G (Zgx j)∈L.bead j:=by
  have h : L.vertex G (Zgx j)∈L.bead j∩ZcR G Finset.univ:=by rw [L.Zbl G]; simp
  exact (Finset.mem_inter.mp h).1
theorem Zao.Zbs {c : ℕ} (L : Zao G c) (j : Fin (c-1)) :
    L.vertex G (ZkB j)∈L.bead j:=by
  have h : L.vertex G (ZkB j)∈L.bead j∩ZcR G Finset.univ:=by rw [L.Zbl G]; simp
  exact (Finset.mem_inter.mp h).1
set_option maxHeartbeats 2500000 in
def Zgl {c : ℕ} (e : pathGraph c ≃g ZcC G)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) : Zao G c:=by
  have hex (j : Fin (c-1)) : ∃ B, Zal G Finset.univ B∧
      (e (Zgx j)).val∈B∧(e (ZkB j)).val∈B:=by
    have h : (pathGraph c).Adj (Zgx j) (ZkB j):=pathGraph_adj.mpr (Or.inl rfl)
    exact ((ZcI G).mp (e.map_rel_iff.mpr h)).2
  let B:=fun j=>Classical.choose (hex j)
  refine ⟨e,B,fun j=>(Classical.choose_spec (hex j)).1,?_⟩
  intro j
  have hh:=Classical.choose_spec (hex j)
  exact ZcZ G (hsmall _ hh.1) hh.2.1 hh.2.2 (e (Zgx j)).property (e (ZkB j)).property
    (fun he=>by have h:=congrArg Fin.val (e.toEquiv.injective (Subtype.ext he)); change j.val=j.val+1 at h; omega)
set_option maxHeartbeats 2500000 in
theorem Zao.ZdO {c : ℕ} (L : Zao G c) (i : Fin c) :
    L.flower G i∩ZcR G Finset.univ={L.vertex G i}:=by
  ext x
  rw [Finset.mem_inter,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hcut⟩
    by_contra hn
    exact Zgs G hx hn hcut
  · intro he
    subst x
    exact ⟨Zgv G _,L.ZnE G i⟩
set_option maxHeartbeats 2500000 in
theorem Zao.ZbA {c : ℕ} (L : Zao G c) (hG : G.Connected) (hc : 0< c)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    {B : Finset V} (hB : Zal G Finset.univ B) :
    (∃ i : Fin c,B∈Zgm G (L.vertex G i)) ∨
    (∃ j : Fin (c-1),B=L.bead j):=by
  have hex : ∃ x,x∈ZcR G Finset.univ:=⟨L.vertex G ⟨0,hc⟩,L.ZnE G _⟩
  obtain ⟨r,hrB,hrC⟩:=Zbz G hG hB hex
  obtain ⟨i,hi⟩:=L.ZnF G hrC
  by_cases he : B∩ZcR G Finset.univ={r}
  · exact Or.inl ⟨i,(Zhr G).mpr ⟨hB,by rwa [hi]⟩⟩
  · have hn : ¬ B∩ZcR G Finset.univ⊆{r}:=by
      intro h
      exact he (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hrB,hrC⟩)))
    obtain ⟨s,hs,hsr⟩:=Finset.not_subset.mp hn
    obtain ⟨hsB,hsC⟩:=Finset.mem_inter.mp hs
    have hrs : r≠s:=fun h=>hsr (Finset.mem_singleton.mpr h.symm)
    obtain ⟨k,hk⟩:=L.ZnF G hsC
    have hadj : (ZcC G).Adj (L.order i) (L.order k) :=
      (ZcI G).mpr ⟨fun h=>hrs (hi.symm.trans ((congrArg Subtype.val h).trans hk)),B,hB,(by change L.vertex G i∈B; rwa [hi]),(by change L.vertex G k∈B; rwa [hk])⟩
    have hp:=pathGraph_adj.mp (L.order.map_rel_iff.mp hadj)
    right
    rcases hp with hip|hkp
    · let j : Fin (c-1):=⟨i.val,by have h:=k.isLt; omega⟩
      have hl : Zgx j=i:=rfl
      have hr : ZkB j=k:=Fin.ext hip
      refine ⟨j,hB.Zdh G (L.bead_max j) (x:=r) (y:=s) hrB hsB ?_ ?_ hrs⟩
      · rw [←hi,←hl]; exact L.Zbo G j
      · rw [←hk,←hr]; exact L.Zbs G j
    · let j : Fin (c-1):=⟨k.val,by have h:=i.isLt; omega⟩
      have hl : Zgx j=k:=rfl
      have hr : ZkB j=i:=Fin.ext hkp
      refine ⟨j,hB.Zdh G (L.bead_max j) (x:=s) (y:=r) hsB hrB ?_ ?_ hrs.symm⟩
      · rw [←hk,←hl]; exact L.Zbo G j
      · rw [←hi,←hr]; exact L.Zbs G j
theorem Zao.ZnH {c : ℕ} (L : Zao G c) (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (x : V) :
    (∃ i : Fin c,x∈L.flower G i) ∨ (∃ j : Fin (c-1),x∈L.bead j):=by
  obtain ⟨B,hB,hx⟩:=Zdj G hG hn x
  rcases L.ZbA G hG hc hsmall hB with ⟨i,hi⟩|⟨j,hj⟩
  · exact Or.inl ⟨i,Zgo G hi hx⟩
  · exact Or.inr ⟨j,hj ▸ hx⟩
set_option maxHeartbeats 2500000 in
theorem Zao.Zdd {c : ℕ} (L : Zao G c) (hG : G.Connected) (hc : 0< c)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    {x y : V} (hxy : G.Adj x y) :
    (∃ i : Fin c,x∈L.flower G i∧y∈L.flower G i) ∨ (∃ j : Fin (c-1),x∈L.bead j∧y∈L.bead j):=by
  obtain ⟨B,hB,hx,hy⟩:=Zhf G (Finset.mem_univ x) (Finset.mem_univ y) hxy
  rcases L.ZbA G hG hc hsmall hB with ⟨i,hi⟩|⟨j,hj⟩
  · exact Or.inl ⟨i,Zgo G hi hx,Zgo G hi hy⟩
  · exact Or.inr ⟨j,hj ▸ hx,hj ▸ hy⟩
theorem Zao.Zej {c : ℕ} (L : Zao G c) (hG : G.Connected)
    {i j : Fin c} {x : V} (hi : x∈L.flower G i) (hj : x∈L.flower G j) : i=j:=by
  by_contra hn
  exact Finset.disjoint_left.mp
    (Zgq G hG (L.ZnE G i) (L.ZnE G j) (fun he=>hn (L.ZnG G he))) hi hj
set_option maxHeartbeats 2500000 in
theorem Zao.Zbn {c : ℕ} (L : Zao G c) : Function.Injective L.bead:=by
  intro i j he
  have hh:=L.Zbl G i
  rw [he,L.Zbl G j] at hh
  have h₁ : L.vertex G (Zgx i)∈({L.vertex G (Zgx j),L.vertex G (ZkB j)}:Finset V):=by rw [hh]; simp
  have h₂ : L.vertex G (ZkB i)∈({L.vertex G (Zgx j),L.vertex G (ZkB j)}:Finset V):=by rw [hh]; simp
  apply Fin.ext
  rcases Finset.mem_insert.mp h₁ with h₁|h₁
  · have hh:=congrArg Fin.val (L.ZnG G h₁); exact hh
  · have h₁':=congrArg Fin.val (L.ZnG G (Finset.mem_singleton.mp h₁))
    rcases Finset.mem_insert.mp h₂ with h₂|h₂
    · have h₂':=congrArg Fin.val (L.ZnG G h₂)
      change i.val=j.val+1 at h₁'
      change i.val+1=j.val at h₂'
      omega
    · have h₂':=congrArg Fin.val (L.ZnG G (Finset.mem_singleton.mp h₂))
      change i.val=j.val+1 at h₁'
      change i.val+1=j.val+1 at h₂'
      omega
theorem Zao.Zbu {c : ℕ} (L : Zao G c) (hG : G.Connected)
    {i j : Fin (c-1)} {x : V} (hi : x∈L.bead i) (hj : x∈L.bead j) (hn : x∉ZcR G Finset.univ) : i=j:=by
  apply L.Zbn G
  by_contra he
  exact hn (Zhg G hG (L.bead_max i) (L.bead_max j) he hi hj)
set_option maxHeartbeats 2500000 in
theorem Zao.ZdL {c : ℕ} (L : Zao G c) (hG : G.Connected)
    {i : Fin c} {j : Fin (c-1)} {x : V} (hi : x∈L.flower G i) (hj : x∈L.bead j) (hn : x∉ZcR G Finset.univ) : False:=by
  have hne : x≠L.vertex G i:=fun he=>hn (he.symm ▸ L.ZnE G i)
  change x∈Zgn G (L.vertex G i) at hi
  rw [Zgn,Finset.mem_insert] at hi
  obtain ⟨A,hA,hxA⟩:=Finset.mem_biUnion.mp (hi.resolve_left hne)
  have hA':=(Zhr G).mp hA
  have he : A≠L.bead j:=by
    intro he
    have hh:=hA'.2
    rw [he,L.Zbl G j] at hh
    have hc:=congrArg Finset.card hh
    rw [Finset.card_pair (fun h=>by have he:=congrArg Fin.val (L.ZnG G h); change j.val=j.val+1 at he; omega),Finset.card_singleton] at hc
    omega
  exact hn (Zhg G hG hA'.1 (L.bead_max j) he hxA hj)
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
def Zao.PosRel (x : V) (p : ℕ) : Prop :=
  (∃ i : Fin c,p=2*i.val ∧ x∈L.flower G i) ∨
  (∃ j : Fin (c-1),p=2*j.val+1 ∧ x∈L.bead j ∧ x∉ZcR G Finset.univ)
theorem Zao.Zjb (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (x : V) : ∃ p,L.PosRel G x p:=by
  by_cases hx : x∈ZcR G Finset.univ
  · obtain ⟨i,hi⟩:=L.ZnF G hx
    exact ⟨_,Or.inl ⟨i,rfl,hi ▸ Zgv G (L.vertex G i)⟩⟩
  · rcases L.ZnH G hG hc hn hsmall x with ⟨i,hi⟩|⟨j,hj⟩
    · exact ⟨_,Or.inl ⟨i,rfl,hi⟩⟩
    · exact ⟨_,Or.inr ⟨j,rfl,hj,hx⟩⟩
theorem Zao.Zjf (hG : G.Connected) {x : V} {p q : ℕ} (hp : L.PosRel G x p) (hq : L.PosRel G x q) : p=q:=by
  rcases hp with ⟨i,rfl,hi⟩|⟨i,rfl,hi,hni⟩ <;>
    rcases hq with ⟨j,hq,hj⟩|⟨j,hq,hj,hnj⟩
  · rw [hq,L.Zej G hG hi hj]
  · exact (L.ZdL G hG hi hj hnj).elim
  · exact (L.ZdL G hG hj hi hni).elim
  · rw [hq,L.Zbu G hG hi hj hni]
def Zao.pos (x : V) : ℕ:=Classical.choose (L.Zjb G hG hc hn hsmall x)
theorem Zao.Zje (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (x : V) : L.PosRel G x (L.pos G hG hc hn hsmall x) :=
  Classical.choose_spec (L.Zjb G hG hc hn hsmall x)
theorem Zao.Zjc (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {i : Fin c} {x : V} (hx : x∈L.flower G i) : (L.pos G hG hc hn hsmall) x=2*i.val :=
  L.Zjf G hG (L.Zje G hG hc hn hsmall x) (Or.inl ⟨i,rfl,hx⟩)
theorem Zao.Zjd (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : (L.pos G hG hc hn hsmall) (L.vertex G i)=2*i.val :=
  L.Zjc G hG hc hn hsmall (Zgv G _)
theorem Zao.ZiY (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {j : Fin (c-1)} {x : V} (hx : x∈L.bead j) (hcut : x∉ZcR G Finset.univ) :
    (L.pos G hG hc hn hsmall) x=2*j.val+1 :=
  L.Zjf G hG (L.Zje G hG hc hn hsmall x) (Or.inr ⟨j,rfl,hx,hcut⟩)
theorem Zao.ZiZ (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (x : V) : (L.pos G hG hc hn hsmall) x=2*i.val ↔ x∈L.flower G i:=by
  refine ⟨?_,L.Zjc G hG hc hn hsmall⟩
  intro he
  rcases L.Zje G hG hc hn hsmall x with ⟨k,hk,hx⟩|⟨k,hk,hx,hc⟩
  · have h : k=i:=Fin.ext (by omega)
    rwa [h] at hx
  · omega
theorem Zao.Zja (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (j : Fin (c-1)) (x : V) :
    (L.pos G hG hc hn hsmall) x=2*j.val+1 ↔ x∈L.bead j ∧ x∉ZcR G Finset.univ:=by
  refine ⟨?_,fun h=>L.ZiY G hG hc hn hsmall h.1 h.2⟩
  intro he
  rcases L.Zje G hG hc hn hsmall x with ⟨k,hk,hx⟩|⟨k,hk,hx,hc⟩
  · omega
  · have h : k=j:=Fin.ext (by omega)
    exact ⟨h ▸ hx,hc⟩
set_option maxHeartbeats 3000000 in
theorem Zao.ZiX (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (j : Fin (c-1)) {x : V} (hx : x∈L.bead j) :
    (x=L.vertex G (Zgx j) ∧ (L.pos G hG hc hn hsmall) x=2*j.val) ∨
    (x=L.vertex G (ZkB j) ∧ (L.pos G hG hc hn hsmall) x=2*j.val+2) ∨
    (L.pos G hG hc hn hsmall) x=2*j.val+1:=by
  by_cases hcut : x∈ZcR G Finset.univ
  · have he : x∈L.bead j∩ZcR G Finset.univ:=Finset.mem_inter.mpr ⟨hx,hcut⟩
    rw [L.Zbl G j,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he
    · exact Or.inl ⟨he,by rw [he,L.Zjd G hG hc hn hsmall]; rfl⟩
    · exact Or.inr (Or.inl ⟨he,by rw [he,L.Zjd G hG hc hn hsmall]; change 2*(j.val+1)=2*j.val+2; omega⟩)
  · exact Or.inr (Or.inr (L.ZiY G hG hc hn hsmall hx hcut))
def Zao.Pfull (i : Fin c) : Finset V:=Finset.univ.filter (fun x=>(L.pos G hG hc hn hsmall) x≤ 2*i.val)
def Zao.Pno (i : Fin c) : Finset V:=Finset.univ.filter (fun x=>(L.pos G hG hc hn hsmall) x< 2*i.val ∨ x=L.vertex G i)
def Zao.Sfull (i : Fin c) : Finset V:=Finset.univ.filter (fun x=>2*i.val≤(L.pos G hG hc hn hsmall) x)
def Zao.Sno (i : Fin c) : Finset V:=Finset.univ.filter (fun x=>2*i.val<(L.pos G hG hc hn hsmall) x ∨ x=L.vertex G i)
@[simp] theorem Zao.Zhi (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (x : V) : x∈(L.Pfull G hG hc hn hsmall) i ↔ (L.pos G hG hc hn hsmall) x≤ 2*i.val:=by simp [Zao.Pfull]
@[simp] theorem Zao.Zhj (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (x : V) : x∈(L.Pno G hG hc hn hsmall) i ↔ (L.pos G hG hc hn hsmall) x< 2*i.val ∨ x=L.vertex G i:=by simp [Zao.Pno]
@[simp] theorem Zao.Zhk (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (x : V) : x∈(L.Sfull G hG hc hn hsmall) i ↔ 2*i.val≤(L.pos G hG hc hn hsmall) x:=by simp [Zao.Sfull]
@[simp] theorem Zao.Zhl (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (x : V) : x∈(L.Sno G hG hc hn hsmall) i ↔ 2*i.val<(L.pos G hG hc hn hsmall) x ∨ x=L.vertex G i:=by simp [Zao.Sno]
set_option maxHeartbeats 3000000 in
theorem Zao.ZhO (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) {x y : V} (hx : (L.pos G hG hc hn hsmall) x≤ 2*i.val) (hy : 2*i.val≤(L.pos G hG hc hn hsmall) y)
    (hnx : x≠L.vertex G i) (hny : y≠L.vertex G i) (hstrict : (L.pos G hG hc hn hsmall) x< 2*i.val ∨ 2*i.val<(L.pos G hG hc hn hsmall) y) : ¬G.Adj x y:=by
  intro hadj
  rcases L.Zdd G hG hc hsmall hadj with ⟨j,hxj,hyj⟩|⟨j,hxj,hyj⟩
  · have hpx:=L.Zjc G hG hc hn hsmall hxj
    have hpy:=L.Zjc G hG hc hn hsmall hyj
    omega
  · have hpx:=L.ZiX G hG hc hn hsmall j hxj
    have hpy:=L.ZiX G hG hc hn hsmall j hyj
    have hneLx : (Zgx j : Fin c)=i → x=L.vertex G (Zgx j) → False:=by
      intro he hx'; exact hnx (he ▸ hx')
    have hneRx : (ZkB j : Fin c)=i → x=L.vertex G (ZkB j) → False:=by
      intro he hx'; exact hnx (he ▸ hx')
    have hneLy : (Zgx j : Fin c)=i → y=L.vertex G (Zgx j) → False:=by
      intro he hx'; exact hny (he ▸ hx')
    have hneRy : (ZkB j : Fin c)=i → y=L.vertex G (ZkB j) → False:=by
      intro he hx'; exact hny (he ▸ hx')
    have hL : (Zgx j : Fin c).val=j.val:=rfl
    have hR : (ZkB j : Fin c).val=j.val+1:=rfl
    have hxne : (L.pos G hG hc hn hsmall) x≠2*i.val:=by
      intro hh
      rcases hpx with ⟨hex,hhx⟩|⟨hex,hhx⟩|hhx
      · exact hneLx (Fin.ext (by rw [hL]; omega)) hex
      · exact hneRx (Fin.ext (by rw [hR]; omega)) hex
      · omega
    have hyne : (L.pos G hG hc hn hsmall) y≠2*i.val:=by
      intro hh
      rcases hpy with ⟨hey,hhy⟩|⟨hey,hhy⟩|hhy
      · exact hneLy (Fin.ext (by rw [hL]; omega)) hey
      · exact hneRy (Fin.ext (by rw [hR]; omega)) hey
      · omega
    have hpxlo : 2*j.val≤(L.pos G hG hc hn hsmall) x:=by rcases hpx with ⟨_,hh⟩|⟨_,hh⟩|hh <;> omega
    have hpyhi : (L.pos G hG hc hn hsmall) y≤ 2*j.val+2:=by rcases hpy with ⟨_,hh⟩|⟨_,hh⟩|hh <;> omega
    omega
set_option maxHeartbeats 3000000 in
theorem Zao.Zmx (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : Split G ((L.Pfull G hG hc hn hsmall) i) ((L.Sno G hG hc hn hsmall) i) (L.vertex G i):=by
  constructor
  · ext x
    simp only [Finset.mem_union,L.Zhi G hG hc hn hsmall,L.Zhl G hG hc hn hsmall,Finset.mem_univ,iff_true]
    omega
  · ext x
    simp only [Finset.mem_inter,L.Zhi G hG hc hn hsmall,L.Zhl G hG hc hn hsmall,Finset.mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩; exact h2.resolve_left (by omega)
    · intro he; subst x; rw [L.Zjd G hG hc hn hsmall]; simp
  · intro x hx y hy hnx hny
    have hx':=(L.Zhi G hG hc hn hsmall i x).mp hx
    have hy':=((L.Zhl G hG hc hn hsmall i y).mp hy).resolve_right hny
    exact L.ZhO G hG hc hn hsmall i hx' hy'.le hnx hny (Or.inr hy')
set_option maxHeartbeats 3000000 in
theorem Zao.Zmy (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : Split G ((L.Pno G hG hc hn hsmall) i) ((L.Sfull G hG hc hn hsmall) i) (L.vertex G i):=by
  constructor
  · ext x
    simp only [Finset.mem_union,L.Zhj G hG hc hn hsmall,L.Zhk G hG hc hn hsmall,Finset.mem_univ,iff_true]
    omega
  · ext x
    simp only [Finset.mem_inter,L.Zhj G hG hc hn hsmall,L.Zhk G hG hc hn hsmall,Finset.mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩; exact h1.resolve_left (by omega)
    · intro he; subst x; rw [L.Zjd G hG hc hn hsmall]; simp
  · intro x hx y hy hnx hny
    have hx':=((L.Zhj G hG hc hn hsmall i x).mp hx).resolve_right hnx
    have hy':=(L.Zhk G hG hc hn hsmall i y).mp hy
    exact L.ZhO G hG hc hn hsmall i hx'.le hy' hnx hny (Or.inl hx')
set_option maxHeartbeats 3000000 in
theorem Zao.Zmw (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : Zav G ((L.Pfull G hG hc hn hsmall) i) ((L.Pno G hG hc hn hsmall) i) (L.flower G i) (L.vertex G i):=by
  constructor
  · ext x
    simp only [Finset.mem_union,L.Zhj G hG hc hn hsmall,L.Zhi G hG hc hn hsmall,←L.ZiZ G hG hc hn hsmall]
    by_cases he : x=L.vertex G i
    · rw [he,L.Zjd G hG hc hn hsmall]; simp
    · simp only [he,or_false]; omega
  · ext x
    simp only [Finset.mem_inter,L.Zhj G hG hc hn hsmall,←L.ZiZ G hG hc hn hsmall,Finset.mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩; exact h1.resolve_left (by omega)
    · intro he; subst x; rw [L.Zjd G hG hc hn hsmall]; simp
  · intro x hx y hy hnx hny
    have hx':=((L.Zhj G hG hc hn hsmall i x).mp hx).resolve_right hnx
    have hy':=L.Zjc G hG hc hn hsmall hy
    exact L.ZhO G hG hc hn hsmall i hx'.le hy'.ge hnx hny (Or.inl hx')
theorem Zao.Zar (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) : (L.Pno G hG hc hn hsmall) ⟨0,hc⟩={L.vertex G ⟨0,hc⟩}:=by
  ext x
  simp [Zao.Pno]
set_option maxHeartbeats 3000000 in
theorem Zao.Zmv (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (j : Fin (c-1)) :
    Zav G ((L.Pno G hG hc hn hsmall) (ZkB j)) ((L.Pfull G hG hc hn hsmall) (Zgx j)) (L.bead j) (L.vertex G (Zgx j)):=by
  have hl : (Zgx j : Fin c).val=j.val:=rfl
  have hr : (ZkB j : Fin c).val=j.val+1:=rfl
  have hneq : (Zgx j : Fin c)≠ZkB j:=fun h=>by have hh:=congrArg Fin.val h; omega
  constructor
  · ext x
    simp only [Finset.mem_union,L.Zhj G hG hc hn hsmall,L.Zhi G hG hc hn hsmall,hl,hr]
    constructor
    · rintro (hx|hx)
      · exact Or.inl (by omega)
      · rcases L.ZiX G hG hc hn hsmall j hx with ⟨he,hp⟩|⟨he,hp⟩|hp
        · exact Or.inl (by omega)
        · exact Or.inr he
        · exact Or.inl (by omega)
    · rintro (hx|hx)
      · by_cases he : (L.pos G hG hc hn hsmall) x≤ 2*j.val
        · exact Or.inl he
        · exact Or.inr ((L.Zja G hG hc hn hsmall j x).mp (by omega)).1
      · exact Or.inr (by rw [hx]; exact L.Zbs G j)
  · ext x
    simp only [Finset.mem_inter,L.Zhi G hG hc hn hsmall,hl,Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hx⟩
      rcases L.ZiX G hG hc hn hsmall j hx with ⟨he,hp'⟩|⟨he,hp'⟩|hp' <;> first | exact he | omega
    · intro he; subst x
      exact ⟨by rw [L.Zjd G hG hc hn hsmall,hl],L.Zbo G j⟩
  · intro x hx y hy hnx hny
    have hx':=(L.Zhi G hG hc hn hsmall _ _).mp hx
    have hy' : 2*j.val<(L.pos G hG hc hn hsmall) y:=by
      rcases L.ZiX G hG hc hn hsmall j hy with ⟨he,hp⟩|⟨he,hp⟩|hp
      · exact (hny he).elim
      · omega
      · omega
    exact L.ZhO G hG hc hn hsmall (Zgx j) hx' (by omega) hnx hny (Or.inr (by omega))
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
theorem Split.Zcv {A B : Finset V} {r : V} (h : Split G A B r) (hg : G.Connected) :
    (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected:=by
  have hu : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hg
  have hl:=h.Zcs G (Finset.mem_univ r) hu
  have hr:=h.Zct G (Finset.mem_univ r) hu
  rw [Finset.univ_inter] at hl hr; exact ⟨hl,hr⟩
theorem Zao.Zjv (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : (G.induce ((L.Pfull G hG hc hn hsmall) i:Set V)).Connected :=
  ((L.Zmx G hG hc hn hsmall i).Zcv G hG).1
theorem Zao.Zjx (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : (G.induce ((L.Pno G hG hc hn hsmall) i:Set V)).Connected :=
  ((L.Zmy G hG hc hn hsmall i).Zcv G hG).1
theorem Zao.ZmP (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : (G.induce ((L.Sfull G hG hc hn hsmall) i:Set V)).Connected :=
  ((L.Zmy G hG hc hn hsmall i).Zcv G hG).2
theorem Zao.ZmR (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) : (G.induce ((L.Sno G hG hc hn hsmall) i:Set V)).Connected :=
  ((L.Zmx G hG hc hn hsmall i).Zcv G hG).2
set_option maxHeartbeats 2000000 in
theorem Zao.ZeI (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (A : Finset V)
    (hA : ∀ j : Fin c, j≠i → (L.vertex G j∈A ↔ j.val < i.val)) :
    ((A∩ZcR G Finset.univ).erase (L.vertex G i)).card=i.val:=by
  let f : Fin i.val→V:=fun j=>L.vertex G ⟨j.val,lt_trans j.isLt i.isLt⟩
  have hf : Function.Injective f:=by
    intro x y he
    apply Fin.ext
    have hh:=congrArg Fin.val (L.ZnG G he); exact hh
  have he : (Finset.univ.image f)=((A∩ZcR G Finset.univ).erase (L.vertex G i)):=by
    ext x
    rw [Finset.mem_image,Finset.mem_erase,Finset.mem_inter]
    constructor
    · rintro ⟨j,_,rfl⟩
      have hj : (⟨j.val,lt_trans j.isLt i.isLt⟩:Fin c)≠i:=by
        intro he; have hh:=congrArg Fin.val he; exact (Nat.ne_of_lt j.isLt) hh
      exact ⟨fun h=>hj (L.ZnG G h),(hA _ hj).mpr j.isLt,L.ZnE G _⟩
    · rintro ⟨hne,hA',hc'⟩
      obtain ⟨j,hj⟩:=L.ZnF G hc'
      have hji : j≠i:=fun h=>hne (by rw [←hj,h])
      have hjl:=(hA j hji).mp (hj.symm ▸ hA')
      exact ⟨⟨j.val,hjl⟩,Finset.mem_univ _,hj⟩
  rw [←he,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
set_option maxHeartbeats 2000000 in
theorem Split.Zmc {A B : Finset V} {r : V} (h : Split G A B r)
    (hB : (G.induce (B:Set V)).Connected) :
    (ZcR G A).erase r=(A∩ZcR G Finset.univ).erase r:=by
  ext x
  rw [Finset.mem_erase,Finset.mem_erase,Finset.mem_inter]
  constructor
  · rintro ⟨hne,hc⟩
    have hx : x∈A:=(Finset.mem_filter.mp hc).1
    exact ⟨hne,hx,(h.ZcW G hx hne hB).mpr hc⟩
  · rintro ⟨hne,hx,hc⟩
    exact ⟨hne,(h.ZcW G hx hne hB).mp hc⟩
set_option maxHeartbeats 2000000 in
theorem Zao.Zjw (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) :
    ((ZcR G ((L.Pfull G hG hc hn hsmall) i)).erase (L.vertex G i)).card=i.val:=by
  rw [(L.Zmx G hG hc hn hsmall i).Zmc G (L.ZmR G hG hc hn hsmall i)]
  apply L.ZeI G hG hc hn hsmall
  intro j hji
  rw [L.Zhi G hG hc hn hsmall,L.Zjd G hG hc hn hsmall]
  have hne : j.val≠i.val:=fun h=>hji (Fin.ext h)
  omega
set_option maxHeartbeats 2000000 in
theorem Zao.Zjy (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) :
    ((ZcR G ((L.Pno G hG hc hn hsmall) i)).erase (L.vertex G i)).card=i.val:=by
  rw [(L.Zmy G hG hc hn hsmall i).Zmc G (L.ZmP G hG hc hn hsmall i)]
  apply L.ZeI G hG hc hn hsmall
  intro j hji
  rw [L.Zhj G hG hc hn hsmall,L.Zjd G hG hc hn hsmall]
  simp only [show L.vertex G j≠L.vertex G i from fun h=>hji (L.ZnG G h),or_false]
  omega
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1500000 in
theorem ZfC (T A : Finset V) (hAT : A⊆T) (r u : ↥(T:Set V)) :
    (Zge (G.induce (T:Set V)) (A.subtype fun x=>x∈(T:Set V)) r u).card=(Zge G A r.val u.val).card:=by
  let P:=A.subtype fun x=>x∈(T:Set V)
  have he : lift T P=A:=ZgK T A hAT
  have him : ((Zge (G.induce (T:Set V)) P r u).image (lift T))=Zge G A r.val u.val:=by
    ext S
    rw [Finset.mem_image,Zhq,Zhx]
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      obtain ⟨hroot,huZ⟩:=(Zhq _).mp hZ
      obtain ⟨⟨hZP,hne,hc⟩,hrZ⟩:=(Zhx _).mp hroot
      refine ⟨⟨⟨?_,Finset.card_pos.mp (by rw [ZgD]; exact Finset.card_pos.mpr hne),(Zfs G T Z).mp hc⟩,(Zhs r).mpr hrZ⟩,(Zhs u).mpr huZ⟩
      rw [←he]
      exact Finset.map_subset_map.mpr hZP
    · rintro ⟨⟨⟨hSA,hne,hc⟩,hrS⟩,huS⟩
      let Z:=S.subtype fun x=>x∈(T:Set V)
      have heZ : lift T Z=S:=ZgK T S (hSA.trans hAT)
      have hZP : Z⊆P:=by
        intro z hz
        exact (Zhs z).mp (he.symm ▸ hSA (heZ ▸ (Zhs z).mpr hz))
      have hrZ : r∈Z:=(Zhs r).mp (heZ.symm ▸ hrS)
      have huZ : u∈Z:=(Zhs u).mp (heZ.symm ▸ huS)
      exact ⟨Z,(Zhq _).mpr ⟨(Zhx _).mpr ⟨⟨hZP,⟨r,hrZ⟩,(Zfs G T Z).mpr (heZ.symm ▸ hc)⟩,hrZ⟩,huZ⟩,heZ⟩
  rw [←him,Finset.card_image_of_injOn (ZgF T).injOn]
set_option maxHeartbeats 1500000 in
theorem Zav.Ziq {T A B : Finset V} {r v : V} (h : Zav G T A B v)
    (hr : r∈A) (hrv : r≠v) :
    (Zlx G T r).card+(Zge G A r v).card =
      (Zlx G A r).card+(Zge G A r v).card*(Zlx G B v).card:=by
  let U:=G.induce (T:Set V)
  let rT : ↥(T:Set V):=⟨r,h.ZgA G hr⟩
  let vT : ↥(T:Set V):=⟨v,h.ZgA G (h.ZlL G)⟩
  have hh:=(ZmO G h).Ziq U (r:=rT) (v:=vT) (Finset.mem_subtype.mpr hr) (fun he=>hrv (congrArg Subtype.val he))
  rw [ZfG G T,ZfC G T A (h.ZgA G),ZfI G T A (h.ZgA G),
    ZfI G T B (h.ZkD G)] at hh
  exact hh
set_option maxHeartbeats 1500000 in
theorem Zav.Zim {T A B : Finset V} {r v : V} (h : Zav G T A B v)
    (hr : r∈A) (hrv : r≠v) :
    (ZaY G T r).card+(Zlx G A r).card+
      (Zge G A r v).card*(Zlx G B v).card=
    (ZaY G A v).card+(ZaY G B v).card+
      (Zlx G A v).card*(Zlx G B v).card+(Zge G A r v).card:=by
  have h1:=h.ZcQ G
  have h2:=h.Ziq G hr hrv
  have h3:=ZbN G T r
  omega
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zav.Zbt {T A B : Finset V} {u v : V} (h : Zav G T A B u)
    (hv : v∈B) (hne : v≠u)
    (hh : (Zlx G B u).card=(Zlx G B v).card)
    (hs : (ZaY G B u).card+1=(Zlx G B u).card) :
    let q : ℝ:=(Zge G B v u).card
    let p : ℝ:=(Zlx G B v).card-q
    ((Zlx G T v).card:ℝ)=p+q*((Zlx G A u).card:ℝ) ∧
      ((ZaY G T v).card:ℝ)=((ZaY G A u).card:ℝ)+(q-1)+p*((Zlx G A u).card:ℝ):=by
  dsimp
  have h1:=(h.symm G).Ziq G hv hne
  have h2:=(h.symm G).Zim G hv hne
  have h1' : ((Zlx G T v).card:ℝ)+((Zge G B v u).card:ℝ)=
      ((Zlx G B v).card:ℝ)+((Zge G B v u).card:ℝ)*((Zlx G A u).card:ℝ):=by exact_mod_cast h1
  have h2' : ((ZaY G T v).card:ℝ)+((Zlx G B v).card:ℝ)+
      ((Zge G B v u).card:ℝ)*((Zlx G A u).card:ℝ)=
      ((ZaY G B u).card:ℝ)+((ZaY G A u).card:ℝ)+
      ((Zlx G B u).card:ℝ)*((Zlx G A u).card:ℝ)+((Zge G B v u).card:ℝ):=by exact_mod_cast h2
  have hhr : ((Zlx G B u).card:ℝ)=((Zlx G B v).card:ℝ):=by exact_mod_cast hh
  have hsr : ((ZaY G B u).card:ℝ)+1=((Zlx G B u).card:ℝ):=by exact_mod_cast hs
  rw [hhr] at h2' hsr
  constructor <;> linarith [mul_sub ((Zlx G B v).card:ℝ) ((Zge G B v u).card:ℝ) ((Zlx G A u).card:ℝ)]
set_option maxHeartbeats 2000000 in
theorem Zmg (r : V) : (Zlx G {r} r).card=1:=by
  have he : Zlx G {r} r={{r}}:=by
    ext S
    rw [Zhx,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hs,_,_⟩,hr⟩
      exact Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr hr)
    · rintro rfl
      exact ⟨⟨Finset.Subset.rfl,⟨r,by simp⟩,by rw [Finset.coe_singleton]; exact Zmf G r⟩,by simp⟩
  rw [he,Finset.card_singleton]
set_option maxHeartbeats 2000000 in
theorem Zme (r : V) : (ZaY G {r} r).card=0:=by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hC,hn⟩:=(Finset.mem_filter.mp hS)
  obtain ⟨hsub,hne,_⟩:=(Zhn G).mp hC
  obtain ⟨x,hx⟩:=hne
  have hxr:=Finset.mem_singleton.mp (hsub hx)
  exact hn (hxr ▸ hx)
set_option maxHeartbeats 2000000 in
theorem Zix {u v : V} (ha : G.Adj u v) : (Zlx G {u,v} u).card=2:=by
  have he : Zlx G {u,v} u={{u},{u,v}}:=by
    ext S
    rw [Zhx,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hsub,_,_⟩,hu⟩
      by_cases hv : v∈S
      · exact Or.inr (Finset.Subset.antisymm hsub (by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx; exact hu; exact Finset.mem_singleton.mp hx ▸ hv))
      · exact Or.inl (Finset.Subset.antisymm (by intro x hx; rcases Finset.mem_insert.mp (hsub hx) with he|he; exact Finset.mem_singleton.mpr he; exact (hv (Finset.mem_singleton.mp he ▸ hx)).elim) (Finset.singleton_subset_iff.mpr hu))
    · rintro (rfl|rfl)
      · exact ⟨⟨by simp,⟨u,by simp⟩,by rw [Finset.coe_singleton]; exact Zmf G u⟩,by simp⟩
      · exact ⟨⟨Finset.Subset.rfl,⟨u,by simp⟩,(Ziv ha.ne).mpr ha⟩,by simp⟩
  rw [he,Finset.card_pair]
  intro he
  have h : v∈({u}:Finset V):=by rw [he]; simp
  exact ha.ne (Finset.mem_singleton.mp h).symm
set_option maxHeartbeats 2000000 in
theorem Ziu {u v : V} (hne : u≠v) : (ZaY G {u,v} u).card=1:=by
  have he : ZaY G {u,v} u={{v}}:=by
    ext S
    rw [ZaY,Finset.mem_filter,Zhn,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hsub,hne',_⟩,hu⟩
      refine Finset.Subset.antisymm ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with he|he
        · exact (hu (he ▸ hx)).elim
        · exact he
      · obtain ⟨x,hx⟩:=hne'
        rcases Finset.mem_insert.mp (hsub hx) with he|he
        · exact (hu (he ▸ hx)).elim
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp he ▸ hx)
    · rintro rfl
      exact ⟨⟨by simp,⟨v,by simp⟩,by rw [Finset.coe_singleton]; exact Zmf G v⟩,by simpa using hne⟩
  rw [he,Finset.card_singleton]
set_option maxHeartbeats 2000000 in
theorem Ziw {u v : V} (ha : G.Adj u v) : (Zge G {u,v} v u).card=1:=by
  have he : Zge G {u,v} v u={{u,v}}:=by
    ext S
    rw [Zhq,Zhx,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hsub,_,_⟩,hv⟩,hu⟩
      exact Finset.Subset.antisymm hsub (by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx; exact hu; exact Finset.mem_singleton.mp hx ▸ hv)
    · rintro rfl
      exact ⟨⟨⟨Finset.Subset.rfl,⟨u,by simp⟩,(Ziv ha.ne).mpr ha⟩,by simp⟩,by simp⟩
  rw [he,Finset.card_singleton]
set_option maxHeartbeats 2000000 in
theorem Zav.Zde {T A : Finset V} {u v : V} (h : Zav G T A {u,v} u) (ha : G.Adj u v) :
    ((Zlx G T v).card:ℝ)=1+((Zlx G A u).card:ℝ) ∧
      ((ZaY G T v).card:ℝ)=((ZaY G A u).card:ℝ)+((Zlx G A u).card:ℝ):=by
  have hU:=Zix G ha
  have hV : (Zlx G {u,v} v).card=2:=by rw [Finset.pair_comm]; exact Zix G ha.symm
  have hS:=Ziu G ha.ne
  have hJ:=Ziw G ha
  have hh:=h.Zbt G (by simp) ha.ne.symm (hU.trans hV.symm) (by omega)
  rw [hV,hJ] at hh
  norm_num at hh
  exact hh
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
theorem Zao.Zaq (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) : (L.Pfull G hG hc hn hsmall) ⟨0,hc⟩=L.flower G ⟨0,hc⟩:=by
  ext x
  rw [L.Zhi G hG hc hn hsmall,←L.ZiZ G hG hc hn hsmall]
  simp
theorem Zao.Zeh (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (he : (L.flower G i).card=1) :
    L.flower G i={L.vertex G i}:=by
  symm; apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Zgv G _))
  change (L.flower G i).card≤({L.vertex G i}:Finset V).card; rw [he,Finset.card_singleton]
theorem Zao.Zap (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) (he : L.flower G i={L.vertex G i}) :
    (L.Pfull G hG hc hn hsmall) i=(L.Pno G hG hc hn hsmall) i:=by
  have h:=L.Zmw G hG hc hn hsmall i
  rw [←h.cover,he,Finset.union_singleton,Finset.insert_eq_of_mem (h.ZlL G)]
set_option maxHeartbeats 2000000 in
theorem Zao.Zbp (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (j : Fin (c-1)) (h2 : (L.bead j).card=2) :
    L.bead j={L.vertex G (Zgx j),L.vertex G (ZkB j)}:=by
  have hs : ({L.vertex G (Zgx j),L.vertex G (ZkB j)}:Finset V)⊆L.bead j:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact L.Zbo G j
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact L.Zbs G j
  apply (Finset.eq_of_subset_of_card_le hs ?_).symm
  rw [h2,Finset.card_pair]
  intro h
  have hh:=congrArg Fin.val (L.ZnG G h)
  change j.val=j.val+1 at hh
  omega
set_option maxHeartbeats 2000000 in
theorem Zao.Zbi (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (j : Fin (c-1)) (h2 : (L.bead j).card=2) :
    G.Adj (L.vertex G (Zgx j)) (L.vertex G (ZkB j)):=by
  have hconn:=(L.bead_max j).2.1.1
  rw [L.Zbp G hG hc hn hsmall j h2] at hconn
  apply (Ziv ?_).mp hconn
  intro h
  have hh:=congrArg Fin.val (L.ZnG G h)
  change j.val=j.val+1 at hh
  omega
def Zas (G : SimpleGraph V) (A : Finset V) (r : V) (a l : ℕ) : Prop :=
  A.card=a+l ∧
  ((Zlx G A r).card:ℝ)=prefH (a:ℝ) (l:ℝ) ∧
  ((ZaY G A r).card:ℝ)=prefS (a:ℝ) (l:ℝ)
set_option maxHeartbeats 2000000 in
theorem Zao.ZjD (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {a : ℕ}
    (ha : 1≤ a) (hcard : (L.flower G ⟨0,hc⟩).card=a)
    (e : G.induce (L.flower G ⟨0,hc⟩:Set V) ≃g Zen a)
    (he : e ⟨L.vertex G ⟨0,hc⟩,Zgv G _⟩=none) :
    Zas G ((L.Pfull G hG hc hn hsmall) ⟨0,hc⟩) (L.vertex G ⟨0,hc⟩) a 0:=by
  rw [L.Zaq G hG hc hn hsmall]
  have hrr:=ZfZ e ⟨L.vertex G ⟨0,hc⟩,Zgv G _⟩
  have hss:=ZfT e ⟨L.vertex G ⟨0,hc⟩,Zgv G _⟩
  rw [he,ZfG] at hrr
  rw [he,Zfu] at hss
  unfold Zas
  rw [hcard,←hrr,←hss,ZeF ha,ZeB ha]
  simp [prefH,prefS,Zeo,Zez,X]
set_option maxHeartbeats 2000000 in
theorem Zao.Zju (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {a : ℕ} (j : Fin (c-1))
    (h2 : (L.bead j).card=2)
    (hs : Zas G ((L.Pfull G hG hc hn hsmall) (Zgx j)) (L.vertex G (Zgx j)) a j.val) :
    Zas G ((L.Pno G hG hc hn hsmall) (ZkB j)) (L.vertex G (ZkB j)) a (j.val+1):=by
  have h:=L.Zmv G hG hc hn hsmall j
  have hcard:=h.Zmb G
  rw [h2,hs.1] at hcard
  rw [L.Zbp G hG hc hn hsmall j h2] at h
  have hstep:=h.Zde G (L.Zbi G hG hc hn hsmall j h2)
  rw [hs.2.1,hs.2.2] at hstep
  have hrec:=ZjA (a:ℝ) (j.val:ℝ)
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,hrec.1]; exact hstep.1
  · rw [Nat.cast_add,Nat.cast_one,hrec.2]; exact hstep.2
set_option maxHeartbeats 2000000 in
theorem Zao.Zid (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {a : ℕ} (i : Fin c)
    (ha : 1≤ a) (hcard : (L.flower G ⟨0,hc⟩).card=a)
    (e : G.induce (L.flower G ⟨0,hc⟩:Set V) ≃g Zen a)
    (he : e ⟨L.vertex G ⟨0,hc⟩,Zgv G _⟩=none)
    (hedge : ∀ j : Fin (c-1), j.val < i.val → (L.bead j).card=2)
    (hflower : ∀ j : Fin c, 0< j.val → j.val ≤ i.val → L.flower G j={L.vertex G j}) :
    Zas G ((L.Pfull G hG hc hn hsmall) i) (L.vertex G i) a i.val:=by
  have hrec (n : ℕ) : ∀ k : Fin c, k.val=n → k.val ≤ i.val → Zas G ((L.Pfull G hG hc hn hsmall) k) (L.vertex G k) a k.val:=by
    induction n with
    | zero =>
      intro k hk _
      have h : k=⟨0,hc⟩:=Fin.ext hk
      subst k
      exact L.ZjD G hG hc hn hsmall ha hcard e he
    | succ n ih =>
      intro k hk hki
      let j : Fin (c-1):=⟨n,by have hh:=k.isLt; omega⟩
      have hl : (Zgx j : Fin c).val=n:=rfl
      have hr : ZkB j=k:=Fin.ext (by change n+1=k.val; omega)
      have hprior:=ih (Zgx j) hl (by omega)
      have hj : j.val < i.val:=by change n < i.val; omega
      have hnext:=L.Zju G hG hc hn hsmall j (hedge j hj) hprior
      rw [hr] at hnext
      have hval : j.val+1=k.val:=by change n+1=k.val; omega
      rw [hval] at hnext
      rw [L.Zap G hG hc hn hsmall k (hflower k (by omega) hki)]
      exact hnext
  exact hrec i.val i rfl le_rfl
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Split.ZjB {A B : Finset V} {r : V} (h : Split G A B r)
    (hA : (G.induce (A:Set V)).Connected) (hB : (G.induce (B:Set V)).Connected)
    (hB2 : 2≤ B.card) {a l : ℕ} (ha : 2≤ a) (hl : 1≤ l) (hsize : A.card=a+l)
    (hcut : ((ZcR G A).erase r).card=l)
    (hgain : prefS (a:ℝ) (l:ℝ)+((Zlx G B r).card:ℝ)*prefH (a:ℝ) (l:ℝ) <
      ((ZaY G A r).card:ℝ)+((Zlx G B r).card:ℝ)*((Zlx G A r).card:ℝ)) :
    ∃ K : SimpleGraph V,K.Connected∧(ZcR K Finset.univ).card=(ZcR G Finset.univ).card∧
      (Zcj K Finset.univ).card<(Zcj G Finset.univ).card:=by
  let rA : ↥(A:Set V):=⟨r,h.ZlL G⟩
  have he : Fintype.card ↥(A:Set V)=Fintype.card (Fin (l+1)⊕Fin (a-1)):=by
    rw [show Fintype.card ↥(A:Set V)=A.card from Fintype.card_coe A,Zjz (by omega),hsize]
  let e:=Zll he rA (Zjo a l)
  let P:=Zjn a l
  let K:=P.comap e
  let iso : K≃g P:=SimpleGraph.Iso.comap e P
  have hr : iso rA=Zjo a l:=Zlm he _ _
  have hK:=iso.connected_iff.mpr (Zjr (by omega))
  have hKcut : ((ZcR K Finset.univ).erase rA).card=l:=by
    rw [←ZfX iso rA,hr,Zjs ha hl]
  have hKr : ((Zlx K Finset.univ rA).card:ℝ)=prefH (a:ℝ) (l:ℝ):=by
    rw [←ZfZ iso rA,hr,ZjC (by omega)]
  have hKs : ((ZaY K Finset.univ rA).card:ℝ)=prefS (a:ℝ) (l:ℝ):=by
    rw [←ZfT iso rA,hr,Zjq (by omega)]
  have hnc:=h.Zkj G K hK hB (by omega) hB2
  have hgc:=h.ZcT G hA hB (by omega) hB2
  have hN:=h.Zki G K
  have hG:=h.ZcQ G
  refine ⟨Zkb G A K,h.Zkh G K hK hB,by rw [hnc,hgc,hKcut,hcut],?_⟩
  have hN' : ((Zcj (Zkb G A K) Finset.univ).card:ℝ)=
      ((ZaY K Finset.univ rA).card:ℝ)+((ZaY G B r).card:ℝ)+
        ((Zlx K Finset.univ rA).card:ℝ)*((Zlx G B r).card:ℝ):=by exact_mod_cast hN
  have hG' : ((Zcj G Finset.univ).card:ℝ)=
      ((ZaY G A r).card:ℝ)+((ZaY G B r).card:ℝ)+
        ((Zlx G A r).card:ℝ)*((Zlx G B r).card:ℝ):=by exact_mod_cast hG
  rw [hKr,hKs] at hN'
  exact_mod_cast (show ((Zcj (Zkb G A K) Finset.univ).card:ℝ)<((Zcj G Finset.univ).card:ℝ) from by nlinarith)
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zab.Zif {B : Finset V} {u v : V} {hu : u∈B} {hv : v∈B} {hpos : 0< B.card}
    (h : Zab G B u v hu hv hpos) (h3 : 3≤ B.card) :
    let t : ℝ:=((B.card-2:ℕ):ℝ)
    let q : ℝ:=(Zge G B v u).card
    let p : ℝ:=(Zlx G B v).card-q
    (Zlx G B u).card=(Zlx G B v).card ∧
    (ZaY G B u).card+1=(Zlx G B u).card ∧
    p+q-2=X t+2*t ∧ t≤ q-1:=by
  obtain ⟨e,he,hanti⟩:=h
  let k:=B.card
  let uB : ↥(B:Set V):=⟨u,hu⟩
  let vB : ↥(B:Set V):=⟨v,hv⟩
  have hu0 : e uB=⟨0,hpos⟩:=he
  have hv0 : 0<(e vB).val:=by change 0<(e ⟨v,hv⟩).val; omega
  have hk2 : 2≤ k:=by dsimp [k]; omega
  have hrU:=Zld hk2 (e uB)
  have hrV:=Zld hk2 (e vB)
  rw [ZfZ e,ZfG] at hrU hrV
  have hC:=ZkS (k-1)
  have hk : k-1+1=k:=by dsimp [k]; omega
  rw [hk,ZfU e,Zfv] at hC
  have havoid:=ZbN G B u
  have hJ:=(ZkY hk2 (e vB) hv0).mpr hanti
  rw [←hu0,ZfY e,ZfB,Zgk G] at hJ
  change 2*(Zlx G B u).card=B.card*(B.card-1)+2 at hrU
  change 2*(Zlx G B v).card=B.card*(B.card-1)+2 at hrV
  change (Zcj G B).card=(B.card-1)*B.card+1 at hC
  rw [Nat.mul_comm (B.card-1) B.card] at hC
  dsimp
  refine ⟨by omega,?_,?_,?_⟩
  · omega
  · have hr : 2*((Zlx G B v).card:ℝ)=(B.card:ℝ)*((B.card-1:ℕ):ℝ)+2:=by exact_mod_cast hrV
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hr
    rw [Nat.cast_sub (by omega)]
    unfold X
    nlinarith
  · have hq : B.card-2≤(B.card-1)^2/4:=by
      apply (Nat.le_div_iff_mul_le (by decide : 0< 4)).mpr
      have h1 : B.card-1=B.card-2+1:=by omega
      rw [h1]
      nlinarith [sq_nonneg ((B.card-2:ℤ)-1)]
    have hqn : B.card-2+1≤(Zge G B v u).card:=by rw [hJ]; dsimp [Q,k]; omega
    have hqr : ((B.card-2:ℕ):ℝ)+1≤((Zge G B v u).card:ℝ):=by exact_mod_cast hqn
    linarith
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
set_option maxHeartbeats 2500000 in
theorem Zao.Zbg (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (j : Fin (c-1)) {a : ℕ}
    (ha : 2≤ a) (hB3 : 3≤(L.bead j).card)
    (hs : Zas G ((L.Pfull G hG hc hn hsmall) (Zgx j)) (L.vertex G (Zgx j)) a j.val)
    (hanti : Zab G (L.bead j) (L.vertex G (Zgx j)) (L.vertex G (ZkB j))
       (L.Zbo G j) (L.Zbs G j) (by omega))
    (hR3 : 2≤(Zlx G ((L.Sfull G hG hc hn hsmall) (ZkB j)) (L.vertex G (ZkB j))).card)
    (hRa : a≤(Zlx G ((L.Sfull G hG hc hn hsmall) (ZkB j)) (L.vertex G (ZkB j))).card)
    (hR2 : 2≤((L.Sfull G hG hc hn hsmall) (ZkB j)).card) :
    ∃ K : SimpleGraph V,K.Connected∧(ZcR K Finset.univ).card=(ZcR G Finset.univ).card∧
      (Zcj K Finset.univ).card<(Zcj G Finset.univ).card:=by
  let i:=ZkB j
  let u:=L.vertex G (Zgx j)
  let v:=L.vertex G i
  let D:=L.bead j
  let t:=D.card-2
  let R : ℝ:=(Zlx G ((L.Sfull G hG hc hn hsmall) i) v).card
  let q : ℝ:=(Zge G D v u).card
  let p : ℝ:=(Zlx G D v).card-q
  have hne : v≠u:=by
    intro he
    have hh:=congrArg Fin.val (L.ZnG G he)
    change j.val+1=j.val at hh
    omega
  have hsp:=L.Zmv G hG hc hn hsmall j
  have hnum:=hanti.Zif G hB3
  change (Zlx G D u).card=(Zlx G D v).card ∧
    (ZaY G D u).card+1=(Zlx G D u).card ∧ p+q-2=X (t:ℝ)+2*(t:ℝ) ∧ (t:ℝ)≤ q-1 at hnum
  have hstep:=hsp.Zbt G (L.Zbs G j) hne hnum.1 hnum.2.1
  change ((Zlx G ((L.Pno G hG hc hn hsmall) i) v).card:ℝ)=p+q*((Zlx G ((L.Pfull G hG hc hn hsmall) (Zgx j)) u).card:ℝ) ∧
      ((ZaY G ((L.Pno G hG hc hn hsmall) i) v).card:ℝ)=((ZaY G ((L.Pfull G hG hc hn hsmall) (Zgx j)) u).card:ℝ)+(q-1)+p*((Zlx G ((L.Pfull G hG hc hn hsmall) (Zgx j)) u).card:ℝ) at hstep
  rw [hs.2.1,hs.2.2] at hstep
  have hh : ((Zlx G ((L.Pno G hG hc hn hsmall) i) v).card:ℝ)=beadH (a:ℝ) (j.val:ℝ) p q:=hstep.1
  have hsa : ((ZaY G ((L.Pno G hG hc hn hsmall) i) v).card:ℝ)=beadS (a:ℝ) (j.val:ℝ) p q:=hstep.2
  have gain:=Zbr a (j.val:ℝ) (t:ℝ) p q R ha (by positivity)
    (by exact_mod_cast (show 1≤ t by dsimp [t,D]; omega)) (by dsimp [R,i,v]; exact_mod_cast hR3) (by dsimp [R,i,v]; exact_mod_cast hRa) hnum.2.2.1 hnum.2.2.2
  have gain' : prefS ((a+t:ℕ):ℝ) ((j.val+1:ℕ):ℝ)+R*prefH ((a+t:ℕ):ℝ) ((j.val+1:ℕ):ℝ) <
      ((ZaY G ((L.Pno G hG hc hn hsmall) i) v).card:ℝ)+R*((Zlx G ((L.Pno G hG hc hn hsmall) i) v).card:ℝ):=by
    rw [hh,hsa]
    simpa only [Nat.cast_add,Nat.cast_one] using gain
  have hsize:=hsp.Zmb G
  change ((L.Pfull G hG hc hn hsmall) (Zgx j)).card+D.card=((L.Pno G hG hc hn hsmall) i).card+1 at hsize
  rw [hs.1] at hsize
  have hsz : ((L.Pno G hG hc hn hsmall) i).card=(a+t)+(j.val+1):=by have hDb : 3≤ D.card:=hB3; dsimp [t]; omega
  have hcut : ((ZcR G ((L.Pno G hG hc hn hsmall) i)).erase v).card=j.val+1:=L.Zjy G hG hc hn hsmall i
  exact (L.Zmy G hG hc hn hsmall i).ZjB G
    (L.Zjx G hG hc hn hsmall i) (L.ZmP G hG hc hn hsmall i) hR2
    (by omega) (by omega) hsz hcut gain'
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
set_option maxHeartbeats 2500000 in
theorem Zao.Zbh (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (i : Fin c) {a b : ℕ}
    (ha : 2≤ a) (hi : 1 ≤ i.val) (hb : 2≤ b)
    (hcard : (L.flower G i).card=b)
    (e : G.induce (L.flower G i:Set V)≃g Zen b)
    (he : e ⟨L.vertex G i,Zgv G _⟩=none)
    (hs : Zas G ((L.Pno G hG hc hn hsmall) i) (L.vertex G i) a i.val)
    (hR3 : 3≤(Zlx G ((L.Sno G hG hc hn hsmall) i) (L.vertex G i)).card)
    (hRa : Zeo (a:ℝ)≤((Zlx G ((L.Sno G hG hc hn hsmall) i) (L.vertex G i)).card:ℝ))
    (hR2 : 2≤((L.Sno G hG hc hn hsmall) i).card) :
    ∃ K : SimpleGraph V,K.Connected∧(ZcR K Finset.univ).card=(ZcR G Finset.univ).card∧
      (Zcj K Finset.univ).card<(Zcj G Finset.univ).card:=by
  let r:=L.vertex G i
  let F:=L.flower G i
  let m:=b-1
  let R : ℝ:=(Zlx G ((L.Sno G hG hc hn hsmall) i) r).card
  have h1:=ZfZ e ⟨r,Zgv G _⟩
  have h2:=ZfT e ⟨r,Zgv G _⟩
  rw [he,ZfG] at h1
  rw [he,Zfu] at h2
  have hF1 : ((Zlx G F r).card:ℝ)=Zeo (b:ℝ):=by rw [←h1,ZeF (by omega)]; rfl
  have hF2 : ((ZaY G F r).card:ℝ)=Zez (b:ℝ):=by rw [←h2,ZeB (by omega)]; rfl
  have hsp:=L.Zmw G hG hc hn hsmall i
  have hr:=hsp.ZlH G
  have hv:=hsp.Zbb G
  have hr' : ((Zlx G ((L.Pfull G hG hc hn hsmall) i) r).card:ℝ)=((Zlx G ((L.Pno G hG hc hn hsmall) i) r).card:ℝ)*((Zlx G F r).card:ℝ):=by exact_mod_cast hr
  have hv' : ((ZaY G ((L.Pfull G hG hc hn hsmall) i) r).card:ℝ)=((ZaY G ((L.Pno G hG hc hn hsmall) i) r).card:ℝ)+((ZaY G F r).card:ℝ):=by exact_mod_cast hv
  rw [hs.2.1,hF1] at hr'
  rw [hs.2.2,hF2] at hv'
  have gain:=ZbM a m (i.val:ℝ) R ha (by dsimp [m]; omega)
      (by exact_mod_cast hi) (by dsimp [R,r]; exact_mod_cast hR3) hRa
  have he' : (m:ℝ)+1=(b:ℝ):=by dsimp [m]; rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  rw [he',←Nat.cast_add] at gain
  have hgain : prefS ((a+m:ℕ):ℝ) (i.val:ℝ)+R*prefH ((a+m:ℕ):ℝ) (i.val:ℝ) <
      ((ZaY G ((L.Pfull G hG hc hn hsmall) i) r).card:ℝ)+R*((Zlx G ((L.Pfull G hG hc hn hsmall) i) r).card:ℝ):=by
    rw [hr',hv',←mul_assoc]; exact gain
  have hsz:=hsp.Zmb G
  rw [hs.1,hcard] at hsz
  have hsize : ((L.Pfull G hG hc hn hsmall) i).card=(a+m)+i.val:=by dsimp [m]; omega
  exact (L.Zmx G hG hc hn hsmall i).ZjB G
      (L.Zjv G hG hc hn hsmall i) (L.ZmR G hG hc hn hsmall i)
      hR2 (by omega) hi hsize (L.Zjw G hG hc hn hsmall i) hgain
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 1500000 in
theorem Zav.ZlN {T A B : Finset V} {v r : V} (h : Zav G T A B r)
    (hv : v∈A) (hA : (G.induce (A:Set V)).Connected)
    (hB : (G.induce (B:Set V)).Connected) :
    (Zlx G B r).card≤(Zlx G T v).card ∧
    (v≠r → (Zlx G B r).card<(Zlx G T v).card):=by
  have hBpos:=ZlE G hB (h.ZlT G)
  have hApos:=ZlE G hA (h.ZlL G)
  have hB1 : 1≤(Zlx G B r).card:=by have h:=Finset.card_pos.mpr ⟨r,h.ZlT G⟩; omega
  have hA1 : 1≤(Zlx G A r).card:=by have h:=Finset.card_pos.mpr ⟨r,h.ZlL G⟩; omega
  by_cases he : v=r
  · subst v
    rw [h.ZlH G]
    exact ⟨by nlinarith,fun hn=>(hn rfl).elim⟩
  · have hJ:=Zgi G hA hv (h.ZlL G)
    have hlt : (Zge G A v r).card<(Zlx G A v).card:=by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun S hS=>(Zhq _).mp hS |>.1,?_⟩
      intro hh
      have hmem : {v}∈Zlx G A v:=(Zhx G).mpr
        ⟨⟨Finset.singleton_subset_iff.mpr hv,⟨v,by simp⟩,by rw [Finset.coe_singleton]; exact Zmf G v⟩,by simp⟩
      have hcontra:=(Zhq G).mp (hh.symm ▸ hmem)
      exact he (Finset.mem_singleton.mp hcontra.2).symm
    have hr:=h.Ziq G hv he
    have hp : (Zlx G B r).card≤(Zge G A v r).card*(Zlx G B r).card:=by nlinarith
    exact ⟨by omega,fun _=>by omega⟩
set_option maxHeartbeats 1500000 in
theorem Split.ZkA {A B T : Finset V} {r : V} (h : Split G A B r) (hr : r∈T) :
    Zav G T (T∩A) (T∩B) r:=by
  constructor
  · rw [←Finset.inter_union_distrib_left,h.cover,Finset.inter_univ]
  · ext x
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx,ha⟩,_,hb⟩
      exact h.Zdi G ha hb
    · rintro rfl
      exact ⟨⟨hr,h.ZlL G⟩,hr,h.ZlT G⟩
  · intro x hx y hy hnx hny
    exact h.nocross x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hnx hny
set_option maxHeartbeats 1500000 in
theorem Split.ZlO {A B T : Finset V} {r v : V} (h : Split G A B r)
    (hT : (G.induce (T:Set V)).Connected) (hr : r∈T) (hBT : B⊆T)
    (hv : v∈T∩A) :
    (Zlx G B r).card≤(Zlx G T v).card ∧
      (v≠r → (Zlx G B r).card<(Zlx G T v).card):=by
  have hs:=h.ZkA G hr
  have hLA:=h.Zcs G hr hT
  have hLB:=h.Zct G hr hT
  have he : T∩B=B:=Finset.inter_eq_right.mpr hBT
  have hh:=hs.ZlN G hv hLA hLB
  rwa [he] at hh
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
set_option maxHeartbeats 1500000 in
theorem Zao.ZmQ (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {i j : Fin c} (hij : i.val ≤ j.val) :
    L.flower G j⊆(L.Sfull G hG hc hn hsmall) i ∧
      (Zlx G (L.flower G j) (L.vertex G j)).card≤(Zlx G ((L.Sfull G hG hc hn hsmall) i) (L.vertex G i)).card ∧
      (i≠j → (Zlx G (L.flower G j) (L.vertex G j)).card<(Zlx G ((L.Sfull G hG hc hn hsmall) i) (L.vertex G i)).card):=by
  have hsub : L.flower G j⊆(L.Sfull G hG hc hn hsmall) i:=by
    intro x hx
    rw [L.Zhk G hG hc hn hsmall,L.Zjc G hG hc hn hsmall hx]
    omega
  have hs:=(Zei G hG (L.vertex G j)).symm G
  have hv : L.vertex G i∈(L.Sfull G hG hc hn hsmall) i∩ZdA G (L.vertex G j):=by
    refine Finset.mem_inter.mpr ⟨?_,ZdB G _ (L.ZnE G i)⟩
    rw [L.Zhk G hG hc hn hsmall,L.Zjd G hG hc hn hsmall]
  have hw:=hs.ZlO G (L.ZmP G hG hc hn hsmall i) (hsub (Zgv G _)) hsub hv
  exact ⟨hsub,hw.1,fun hne=>hw.2 (fun he=>hne (L.ZnG G he))⟩
set_option maxHeartbeats 1500000 in
theorem Zao.ZmS (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) {i j : Fin c} (hij : i.val < j.val) :
    L.flower G j⊆(L.Sno G hG hc hn hsmall) i ∧
      (Zlx G (L.flower G j) (L.vertex G j)).card<(Zlx G ((L.Sno G hG hc hn hsmall) i) (L.vertex G i)).card:=by
  have hsub : L.flower G j⊆(L.Sno G hG hc hn hsmall) i:=by
    intro x hx
    rw [L.Zhl G hG hc hn hsmall,L.Zjc G hG hc hn hsmall hx]
    exact Or.inl (by omega)
  have hs:=(Zei G hG (L.vertex G j)).symm G
  have hv : L.vertex G i∈(L.Sno G hG hc hn hsmall) i∩ZdA G (L.vertex G j):=by
    refine Finset.mem_inter.mpr ⟨?_,ZdB G _ (L.ZnE G i)⟩
    rw [L.Zhl G hG hc hn hsmall]
    exact Or.inr rfl
  have hw:=hs.ZlO G (L.ZmR G hG hc hn hsmall i) (hsub (Zgv G _)) hsub hv
  exact ⟨hsub,hw.2 (fun he=>by have hh:=congrArg Fin.val (L.ZnG G he); omega)⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
set_option maxHeartbeats 2500000 in
theorem Zao.Zie (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (hc2 : 2≤ c)
    (hmin : ∀ K : SimpleGraph V, K.Connected → (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card)
    (hanti : ∀ j : Fin (c-1), ∀ hB3 : 3≤(L.bead j).card,
      Zab G (L.bead j) (L.vertex G (Zgx j)) (L.vertex G (ZkB j))
       (L.Zbo G j) (L.Zbs G j) (by omega))
    (hflower : ∀ i : Fin c, 2≤(L.flower G i).card →
      ∃ e : G.induce (L.flower G i:Set V) ≃g Zen (L.flower G i).card,
        e ⟨L.vertex G i,Zgv G _⟩=none)
    (ha : 2≤(L.flower G ⟨0,hc⟩).card)
    (hab : (L.flower G ⟨0,hc⟩).card≤(L.flower G ⟨c-1,by omega⟩).card) :
    (∀ j : Fin (c-1), (L.bead j).card=2) ∧
      (∀ i : Fin c, 0 < i.val → i.val < c-1 → L.flower G i={L.vertex G i}):=by
  let s : Fin c:=⟨c-1,by omega⟩
  let a:=(L.flower G ⟨0,hc⟩).card
  let b:=(L.flower G s).card
  have ha2 : 2≤ a:=ha
  have hab' : a≤ b:=hab
  have hb2 : 2≤ b:=ha2.trans hab'
  obtain ⟨eb,heb⟩:=hflower s hb2
  have hr:=ZfZ eb ⟨L.vertex G s,Zgv G _⟩
  rw [heb,ZfG] at hr
  have hr' : ((Zlx G (L.flower G s) (L.vertex G s)).card:ℝ)=Zeo (b:ℝ):=by
    rw [←hr,ZeF (by omega)]; rfl
  have har : (2:ℝ)≤ a:=by exact_mod_cast ha2
  have habr : (a:ℝ)≤ b:=by exact_mod_cast hab'
  have hHa : (a:ℝ)≤ Zeo (a:ℝ):=by unfold Zeo X; nlinarith [mul_nonneg (show 0≤(a:ℝ)-1 by linarith) (show 0≤(a:ℝ)-2 by linarith)]
  have hHab : Zeo (a:ℝ)≤ Zeo (b:ℝ):=by unfold Zeo X; nlinarith [mul_nonneg (sub_nonneg.mpr habr) (show 0≤(a:ℝ)+b-1 by linarith)]
  have hR2 : a≤(Zlx G (L.flower G s) (L.vertex G s)).card:=by
    exact_mod_cast (show (a:ℝ)≤((Zlx G (L.flower G s) (L.vertex G s)).card:ℝ) from hr'.symm ▸ hHa.trans hHab)
  have hstep (j : Fin (c-1)) (hs : Zas G ((L.Pfull G hG hc hn hsmall) (Zgx j)) (L.vertex G (Zgx j)) a j.val) :
      (L.bead j).card=2 ∧ ( (ZkB j : Fin c).val < c-1 →
      L.flower G (ZkB j)={L.vertex G (ZkB j)} ∧
      Zas G ((L.Pfull G hG hc hn hsmall) (ZkB j)) (L.vertex G (ZkB j)) a (j.val+1)):=by
    let i:=ZkB j
    have hi : i.val ≤ s.val:=by have hh:=i.isLt; dsimp [s]; omega
    have hS:=L.ZmQ G hG hc hn hsmall hi
    have hSR2 : a≤(Zlx G ((L.Sfull G hG hc hn hsmall) i) (L.vertex G i)).card:=hR2.trans hS.2.1
    have hScard : 2≤((L.Sfull G hG hc hn hsmall) i).card:=hb2.trans (Finset.card_le_card hS.1)
    have hB2 : 2≤(L.bead j).card:=(L.bead_max j).2.2.1
    have he : (L.bead j).card=2:=by
      by_contra hne
      have h3 : 3≤(L.bead j).card:=by omega
      obtain ⟨K,hK,hkc,hlt⟩:=L.Zbg G hG hc hn hsmall j ha2 h3 hs (hanti j h3) (ha2.trans hSR2) hSR2 hScard
      exact (not_lt_of_ge (hmin K hK hkc)) hlt
    refine ⟨he,?_⟩
    intro hilt
    have hils : i.val < s.val:=hilt
    have hN:=L.ZmS G hG hc hn hsmall hils
    have hNcard : 2≤((L.Sno G hG hc hn hsmall) i).card:=hb2.trans (Finset.card_le_card hN.1)
    have hNR3 : 3≤(Zlx G ((L.Sno G hG hc hn hsmall) i) (L.vertex G i)).card:=by omega
    have hNRa : Zeo (a:ℝ)≤((Zlx G ((L.Sno G hG hc hn hsmall) i) (L.vertex G i)).card:ℝ):=by
      rw [←hr'] at hHab
      exact hHab.trans (by exact_mod_cast hN.2.le)
    have hpn:=L.Zju G hG hc hn hsmall j he hs
    have hs1 : (L.flower G i).card=1:=by
      have h1 : 0 < (L.flower G i).card:=Finset.card_pos.mpr ⟨L.vertex G i,Zgv G _⟩
      by_contra hne
      have h2 : 2≤(L.flower G i).card:=by omega
      obtain ⟨e,he⟩:=hflower i h2
      have hi1 : 1 ≤ i.val:=by change 1≤ j.val+1; omega
      have hpn' : Zas G ((L.Pno G hG hc hn hsmall) i) (L.vertex G i) a i.val:=hpn
      obtain ⟨K,hK,hkc,hlt⟩:=L.Zbh G hG hc hn hsmall i ha2 hi1 h2 rfl e he hpn' hNR3 hNRa hNcard
      exact (not_lt_of_ge (hmin K hK hkc)) hlt
    have hsingle:=L.Zeh G hG hc hn hsmall i hs1
    refine ⟨hsingle,?_⟩
    rw [L.Zap G hG hc hn hsmall i hsingle]
    exact hpn
  obtain ⟨e,he⟩:=hflower ⟨0,hc⟩ ha
  have hzero:=L.ZjD G hG hc hn hsmall (by omega : 1≤ a) rfl e he
  have hrec (n : ℕ) : ∀ j : Fin (c-1), j.val=n →
      Zas G ((L.Pfull G hG hc hn hsmall) (Zgx j)) (L.vertex G (Zgx j)) a j.val:=by
    induction n with
    | zero =>
      intro j hj
      have hl : Zgx j=⟨0,hc⟩:=Fin.ext hj
      rw [hl,hj]
      exact hzero
    | succ n ih =>
      intro j hj
      let k : Fin (c-1):=⟨n,by have hh:=j.isLt; omega⟩
      have hk : k.val=n:=rfl
      have hp:=ih k hk
      have hl : ZkB k=Zgx j:=Fin.ext (by change n+1=j.val; omega)
      have hv : (ZkB k : Fin c).val < c-1:=by change n+1 < c-1; have hh:=j.isLt; omega
      have hnext:=((hstep k hp).2 hv).2
      rw [hl] at hnext
      have hval : k.val+1=j.val:=by change n+1=j.val; omega
      rwa [hval] at hnext
  refine ⟨fun j=>(hstep j (hrec j.val j rfl)).1,?_⟩
  intro i hi hil
  let j : Fin (c-1):=⟨i.val-1,by omega⟩
  have hri : ZkB j=i:=Fin.ext (by change i.val-1+1=i.val; omega)
  have hh:=(hstep j (hrec j.val j rfl)).2 (by rw [hri]; exact hil)
  rw [hri] at hh
  exact hh.1
end
end CutGraph
namespace CutGraph
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {c : ℕ} (L : Zao G c)
variable (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V)
variable (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
set_option maxHeartbeats 2500000 in
theorem Zao.Zic (hG : G.Connected) (hc : 0< c) (hn : 2≤ Fintype.card V) (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) (hc2 : 2≤ c)
    (hedge : ∀ j : Fin (c-1), (L.bead j).card=2)
    (hflower : ∀ i : Fin c, 0 < i.val → i.val < c-1 → L.flower G i={L.vertex G i})
    {a b : ℕ}
    (eL : G.induce (L.flower G ⟨0,hc⟩:Set V) ≃g Zen a)
    (heL : eL ⟨L.vertex G ⟨0,hc⟩,Zgv G _⟩=none)
    (eR : G.induce (L.flower G ⟨c-1,by omega⟩:Set V) ≃g Zen b)
    (heR : eR ⟨L.vertex G ⟨c-1,by omega⟩,Zgv G _⟩=none) :
    Nonempty (ZbT a c b hc ≃g G):=by
  let z : Fin c:=⟨0,hc⟩
  let s : Fin c:=⟨c-1,by omega⟩
  have hzs : z≠s:=by intro h; have hv:=congrArg Fin.val h; change 0=c-1 at hv; omega
  let f : Fin c⊕(Fin (a-1)⊕Fin (b-1))→V:=fun x=>match x with
    | Sum.inl i => L.vertex G i
    | Sum.inr (Sum.inl p) => (eL.symm (some p)).val
    | Sum.inr (Sum.inr q) => (eR.symm (some q)).val
  have hL (p : Option (Fin (a-1))) : f (Zgy (b:=b) hc p)=(eL.symm p).val:=by
    cases p with
    | none =>
      change L.vertex G z=(eL.symm none).val
      have he : eL.symm none=⟨L.vertex G z,Zgv G _⟩:=by rw [←heL]; exact eL.toEquiv.symm_apply_apply _
      rw [he]
    | some p => rfl
  have hR (p : Option (Fin (b-1))) : f (ZkC (a:=a) hc p)=(eR.symm p).val:=by
    cases p with
    | none =>
      change L.vertex G s=(eR.symm none).val
      have he : eR.symm none=⟨L.vertex G s,Zgv G _⟩:=by rw [←heR]; exact eR.toEquiv.symm_apply_apply _
      rw [he]
    | some p => rfl
  have hLnc (p : Fin (a-1)) : (eL.symm (some p)).val∉ZcR G Finset.univ:=by
    intro hcut
    have h:=Finset.mem_inter.mpr ⟨(eL.symm (some p)).property,hcut⟩
    change (eL.symm (some p)).val∈L.flower G z∩ZcR G Finset.univ at h
    rw [L.ZdO G z,Finset.mem_singleton] at h
    have h' : eL.symm (some p)=⟨L.vertex G z,Zgv G _⟩:=Subtype.ext h
    have hp : some p=none:=by
      calc some p = eL (eL.symm (some p)):=(eL.toEquiv.apply_symm_apply _).symm
        _ = none:=by rw [h',heL]
    exact Option.some_ne_none p hp
  have hRnc (p : Fin (b-1)) : (eR.symm (some p)).val∉ZcR G Finset.univ:=by
    intro hcut
    have h:=Finset.mem_inter.mpr ⟨(eR.symm (some p)).property,hcut⟩
    change (eR.symm (some p)).val∈L.flower G s∩ZcR G Finset.univ at h
    rw [L.ZdO G s,Finset.mem_singleton] at h
    have h' : eR.symm (some p)=⟨L.vertex G s,Zgv G _⟩:=Subtype.ext h
    have hp : some p=none:=by
      calc some p = eR (eR.symm (some p)):=(eR.toEquiv.apply_symm_apply _).symm
        _ = none:=by rw [h',heR]
    exact Option.some_ne_none p hp
  have hLR (p : Fin (a-1)) (q : Fin (b-1)) : (eL.symm (some p)).val≠(eR.symm (some q)).val:=by
    intro h
    exact hzs (L.Zej G hG (show (eL.symm (some p)).val∈L.flower G z from (eL.symm _).property)
      (by rw [h]; exact (eR.symm _).property))
  have hfinj : Function.Injective f:=by
    rintro (i|(p|q)) (j|(u|v)) hh
    · exact congrArg Sum.inl (L.ZnG G hh)
    · exact (hLnc u (by change L.vertex G i=(eL.symm (some u)).val at hh; rw [←hh]; exact L.ZnE G i)).elim
    · exact (hRnc v (by change L.vertex G i=(eR.symm (some v)).val at hh; rw [←hh]; exact L.ZnE G i)).elim
    · exact (hLnc p (by change (eL.symm (some p)).val=L.vertex G j at hh; rw [hh]; exact L.ZnE G j)).elim
    · have hp : some p=some u:=eL.symm.toEquiv.injective (Subtype.ext hh)
      exact congrArg (fun x=>Sum.inr (Sum.inl x)) (Option.some.inj hp)
    · exact (hLR p v hh).elim
    · exact (hRnc q (by change (eR.symm (some q)).val=L.vertex G j at hh; rw [hh]; exact L.ZnE G j)).elim
    · exact (hLR u q hh.symm).elim
    · have hp : some q=some v:=eR.symm.toEquiv.injective (Subtype.ext hh)
      exact congrArg (fun x=>Sum.inr (Sum.inr x)) (Option.some.inj hp)
  have hfsurj : Function.Surjective f:=by
    intro x
    rcases L.ZnH G hG hc hn hsmall x with ⟨i,hx⟩|⟨j,hx⟩
    · by_cases hi : i=z
      · subst i
        let p:=eL ⟨x,hx⟩
        refine ⟨Zgy (b:=b) hc p,?_⟩
        rw [hL]
        exact congrArg Subtype.val (eL.toEquiv.symm_apply_apply _)
      · by_cases hs : i=s
        · subst i
          let p:=eR ⟨x,hx⟩
          refine ⟨ZkC (a:=a) hc p,?_⟩
          rw [hR]
          exact congrArg Subtype.val (eR.toEquiv.symm_apply_apply _)
        · have hi0 : 0 < i.val:=by
            by_contra! hh
            exact hi (Fin.ext (by dsimp [z]; omega))
          have his : i.val < c-1:=by
            have hh:=i.isLt
            by_contra! hn'
            exact hs (Fin.ext (by dsimp [s]; omega))
          rw [hflower i hi0 his,Finset.mem_singleton] at hx
          exact ⟨Sum.inl i,hx.symm⟩
    · rw [L.Zbp G hG hc hn hsmall j (hedge j),Finset.mem_insert,Finset.mem_singleton] at hx
      exact hx.elim (fun h=>⟨Sum.inl (Zgx j),h.symm⟩) (fun h=>⟨Sum.inl (ZkB j),h.symm⟩)
  have hpath {i j : Fin c} (hij : j.val=i.val+1) : G.Adj (L.vertex G i) (L.vertex G j):=by
    let k : Fin (c-1):=⟨i.val,by have hh:=j.isLt; omega⟩
    have hi : Zgx k=i:=rfl
    have hj : ZkB k=j:=Fin.ext hij.symm
    have h:=L.Zbi G hG hc hn hsmall k (hedge k)
    rwa [hi,hj] at h
  have hadjL (p q : Option (Fin (a-1))) : G.Adj (f (Zgy (b:=b) hc p)) (f (Zgy (b:=b) hc q)) ↔ (Zen a).Adj p q:=by
    rw [hL,hL]
    exact eL.symm.map_rel_iff
  have hadjR (p q : Option (Fin (b-1))) : G.Adj (f (ZkC (a:=a) hc p)) (f (ZkC (a:=a) hc q)) ↔ (Zen b).Adj p q:=by
    rw [hR,hR]
    exact eR.symm.map_rel_iff
  have hcpath (i j : Fin c) (hij : j.val=i.val+1) : (ZbT a c b hc).Adj (Sum.inl i) (Sum.inl j):=by
    rw [ZbT,SimpleGraph.fromRel_adj]
    refine ⟨fun h=>by have hh:=congrArg Fin.val (Sum.inl.inj h); omega,Or.inl (Or.inl ⟨i,j,rfl,rfl,hij⟩)⟩
  have hcL (p q : Option (Fin (a-1))) (h : (Zen a).Adj p q) :
      (ZbT a c b hc).Adj (Zgy (b:=b) hc p) (Zgy (b:=b) hc q):=by
    have hn : Zgy (b:=b) hc p≠Zgy (b:=b) hc q:=by
      intro he
      have hh:=congrArg f he
      rw [hL,hL] at hh
      exact h.ne (eL.symm.toEquiv.injective (Subtype.ext hh))
    rw [Zen,SimpleGraph.fromRel_adj] at h
    rw [ZbT,SimpleGraph.fromRel_adj]
    rcases h.2 with h|h
    · exact ⟨hn,Or.inl (Or.inr (Or.inl ⟨p,q,h,rfl,rfl⟩))⟩
    · exact ⟨hn,Or.inr (Or.inr (Or.inl ⟨q,p,h,rfl,rfl⟩))⟩
  have hcR (p q : Option (Fin (b-1))) (h : (Zen b).Adj p q) :
      (ZbT a c b hc).Adj (ZkC (a:=a) hc p) (ZkC (a:=a) hc q):=by
    have hn : ZkC (a:=a) hc p≠ZkC (a:=a) hc q:=by
      intro he
      have hh:=congrArg f he
      rw [hR,hR] at hh
      exact h.ne (eR.symm.toEquiv.injective (Subtype.ext hh))
    rw [Zen,SimpleGraph.fromRel_adj] at h
    rw [ZbT,SimpleGraph.fromRel_adj]
    rcases h.2 with h|h
    · exact ⟨hn,Or.inl (Or.inr (Or.inr ⟨p,q,h,rfl,rfl⟩))⟩
    · exact ⟨hn,Or.inr (Or.inr (Or.inr ⟨q,p,h,rfl,rfl⟩))⟩
  let e:=Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  refine ⟨{toEquiv:=e,map_rel_iff':=?_}⟩
  intro x y
  change G.Adj (f x) (f y) ↔ (ZbT a c b hc).Adj x y
  constructor
  · intro hxy
    rcases L.Zdd G hG hc hsmall hxy with ⟨i,hx,hy⟩|⟨j,hx,hy⟩
    · by_cases hi : i=z
      · subst i
        let p:=eL ⟨f x,hx⟩
        let q:=eL ⟨f y,hy⟩
        have hp : f (Zgy (b:=b) hc p)=f x:=by rw [hL]; exact congrArg Subtype.val (eL.toEquiv.symm_apply_apply _)
        have hq : f (Zgy (b:=b) hc q)=f y:=by rw [hL]; exact congrArg Subtype.val (eL.toEquiv.symm_apply_apply _)
        have hpa:=hfinj hp
        have hqa:=hfinj hq
        exact hpa ▸ hqa ▸ hcL p q ((hadjL p q).mp (hp.symm ▸ hq.symm ▸ hxy))
      · by_cases hs : i=s
        · subst i
          let p:=eR ⟨f x,hx⟩
          let q:=eR ⟨f y,hy⟩
          have hp : f (ZkC (a:=a) hc p)=f x:=by rw [hR]; exact congrArg Subtype.val (eR.toEquiv.symm_apply_apply _)
          have hq : f (ZkC (a:=a) hc q)=f y:=by rw [hR]; exact congrArg Subtype.val (eR.toEquiv.symm_apply_apply _)
          have hpa:=hfinj hp
          have hqa:=hfinj hq
          exact hpa ▸ hqa ▸ hcR p q ((hadjR p q).mp (hp.symm ▸ hq.symm ▸ hxy))
        · have hi0 : 0 < i.val:=by by_contra! hh; exact hi (Fin.ext (by dsimp [z]; omega))
          have his : i.val < c-1:=by have hh:=i.isLt; by_contra! hn'; exact hs (Fin.ext (by dsimp [s]; omega))
          rw [hflower i hi0 his,Finset.mem_singleton] at hx hy
          exact (hxy.ne (hx.trans hy.symm)).elim
    · rw [L.Zbp G hG hc hn hsmall j (hedge j),Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact (hxy.ne (hx.trans hy.symm)).elim
      · have hp : x=Sum.inl (Zgx j):=hfinj hx
        have hq : y=Sum.inl (ZkB j):=hfinj hy
        rw [hp,hq]; exact hcpath _ _ rfl
      · have hp : x=Sum.inl (ZkB j):=hfinj hx
        have hq : y=Sum.inl (Zgx j):=hfinj hy
        rw [hp,hq]; exact (hcpath _ _ rfl).symm
      · exact (hxy.ne (hx.trans hy.symm)).elim
  · intro hxy
    have hfwd (x y : Fin c⊕(Fin (a-1)⊕Fin (b-1))) :
      ((∃ i j : Fin c,x=Sum.inl i∧y=Sum.inl j∧j.val=i.val+1)∨
        (∃ p q,Zew a p q∧x=Zgy (b:=b) hc p∧y=Zgy (b:=b) hc q)∨
        (∃ p q,Zew b p q∧x=ZkC (a:=a) hc p∧y=ZkC (a:=a) hc q)) →
      x≠y → G.Adj (f x) (f y):=by
      intro h hne
      rcases h with ⟨i,j,rfl,rfl,hij⟩|⟨p,q,hpq,rfl,rfl⟩|⟨p,q,hpq,rfl,rfl⟩
      · exact hpath hij
      · apply (hadjL p q).mpr
        rw [Zen,SimpleGraph.fromRel_adj]
        exact ⟨fun he=>hne (congrArg (Zgy (b:=b) hc) he),Or.inl hpq⟩
      · apply (hadjR p q).mpr
        rw [Zen,SimpleGraph.fromRel_adj]
        exact ⟨fun he=>hne (congrArg (ZkC (a:=a) hc) he),Or.inl hpq⟩
    rw [ZbT,SimpleGraph.fromRel_adj] at hxy
    exact hxy.2.elim (fun h=>hfwd x y h hxy.1) (fun h=>(hfwd y x h hxy.1.symm).symm)
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
def Zak : Prop :=
  ∀ K : SimpleGraph V, K.Connected → (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card
set_option maxHeartbeats 2500000 in
theorem Zhz (hG : G.Connected) (hmin : Zak G)
    {B : Finset V} (hB : Zal G Finset.univ B) (h3 : 3≤ B.card)
    {u v : V} (hne : u≠v) (hc : B∩ZcR G Finset.univ={u,v}) :
    ∀ hu : u∈B, ∀ hv : v∈B, Zab G B u v hu hv (by omega):=by
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨C⟩:=Zbw G Finset.univ B hU hB
  have ha : C.active G={u,v}:=(C.ZaB G hB.2.1 hB.2.2.1).trans hc
  obtain ⟨K,hK,hcut,hN,hanti⟩:=C.Znu G hB.2.1 h3 hne ha
  exact hanti (Nat.le_antisymm hN (hmin K hK (congrArg Finset.card hcut)))
set_option maxHeartbeats 2500000 in
theorem ZhF (hG : G.Connected) (hmin : Zak G)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) :
    ∀ B, Zal G Finset.univ B → ∀ u∈B, ∀ v∈B,
      u∈ZcR G Finset.univ → v∈ZcR G Finset.univ →
      (Zlx G B u).card=(Zlx G B v).card:=by
  intro B hB u hu v hv huc hvc
  by_cases he : u=v
  · rw [he]
  · have hpair:=ZcZ G (hsmall B hB) hu hv huc hvc he
    by_cases h3 : 3≤ B.card
    · have h:=Zhz G hG hmin hB h3 he hpair hu hv
      exact (h.Zif G h3).1
    · have h2 : B.card=2:=by have hh:=hB.2.2.1; omega
      have hb : B={u,v}:=by
        apply (Finset.eq_of_subset_of_card_le (show ({u,v}:Finset V)⊆B from Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩) (by rw [h2,Finset.card_pair he])).symm
      have hconn:=hB.2.1.1
      rw [hb] at hconn
      have hadj:=(Ziv he).mp hconn
      rw [hb,Zix G hadj,Finset.pair_comm,Zix G hadj.symm]
set_option maxHeartbeats 2500000 in
theorem Zao.Zdf (hc2 : 2≤ c) (L : Zao G c)
    (hG : G.Connected)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) :
    2≤(L.flower G ⟨0,by omega⟩).card ∧ 2≤(L.flower G ⟨c-1,by omega⟩).card:=by
  let z : Fin c:=⟨0,by omega⟩
  let z' : Fin c:=⟨1,by omega⟩
  let s : Fin c:=⟨c-1,by omega⟩
  let s' : Fin c:=⟨c-2,by omega⟩
  have hzz' : (pathGraph c).Adj z z':=pathGraph_adj.mpr (Or.inl rfl)
  have hss' : (pathGraph c).Adj s s':=pathGraph_adj.mpr (Or.inr (by dsimp [s,s']; omega))
  constructor
  · exact Zgw G hG hsmall (L.order z) (L.order z') (L.order.map_rel_iff.mpr hzz')
      (by intro t h; obtain ⟨i,rfl⟩:=L.order.toEquiv.surjective t
          have hi:=pathGraph_adj.mp (L.order.map_rel_iff.mp h)
          exact congrArg (fun j=>L.order j) (Fin.ext (by dsimp [z,z'] at hi ⊢; omega)))
  · exact Zgw G hG hsmall (L.order s) (L.order s') (L.order.map_rel_iff.mpr hss')
      (by intro t h; obtain ⟨i,rfl⟩:=L.order.toEquiv.surjective t
          have hi:=pathGraph_adj.mp (L.order.map_rel_iff.mp h)
          have hh:=i.isLt
          exact congrArg (fun j=>L.order j) (Fin.ext (by dsimp [s,s'] at hi ⊢; omega)))
set_option maxHeartbeats 2500000 in
theorem ZhD (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hmin : Zak G)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    {c : ℕ} (hc : (ZcR G Finset.univ).card=c) (hc2 : 2≤ c) :
    ∃ L : Zao G c, (L.flower G ⟨0,by omega⟩).card≤(L.flower G ⟨c-1,by omega⟩).card:=by
  have hcn:=Finset.card_pos.mp (show 0 < (ZcR G Finset.univ).card by omega)
  have hsym:=ZhF G hG hmin hsmall
  have hh:=ZcP G hG hn hcn hsmall hsym hmin
  rw [hc] at hh
  obtain ⟨e⟩:=hh
  let L:=Zgl G e hsmall
  by_cases hab : (L.flower G ⟨0,by omega⟩).card≤(L.flower G ⟨c-1,by omega⟩).card
  · exact ⟨L,hab⟩
  · let L':=Zgl G ((ZiJ c).trans e) hsmall
    refine ⟨L',?_⟩
    have hz : L'.vertex G ⟨0,by omega⟩=L.vertex G ⟨c-1,by omega⟩:=by
      change (e ((ZiJ c) ⟨0,by omega⟩)).val=(e ⟨c-1,by omega⟩).val
      rfl
    have hs : L'.vertex G ⟨c-1,by omega⟩=L.vertex G ⟨0,by omega⟩:=by
      change (e ((ZiJ c) ⟨c-1,by omega⟩)).val=(e ⟨0,by omega⟩).val
      exact congrArg (fun j=>(e j).val) (Fin.ext (by change c-1-(c-1)=0; omega))
    change (Zgn G (L'.vertex G ⟨0,by omega⟩)).card≤(Zgn G (L'.vertex G ⟨c-1,by omega⟩)).card
    rw [hz,hs]
    exact (not_le.mp hab).le
set_option maxHeartbeats 2500000 in
theorem Zao.Zbj (L : Zao G c) (hG : G.Connected) (hmin : Zak G) :
    ∀ j : Fin (c-1), ∀ h3 : 3≤(L.bead j).card,
      Zab G (L.bead j) (L.vertex G (Zgx j)) (L.vertex G (ZkB j))
       (L.Zbo G j) (L.Zbs G j) (by omega):=by
  intro j h3
  have hne : L.vertex G (Zgx j)≠L.vertex G (ZkB j):=by
    intro he
    have hh:=congrArg Fin.val (L.ZnG G he)
    change j.val=j.val+1 at hh
    omega
  exact Zhz G hG hmin (L.bead_max j) h3 hne (L.Zbl G j) _ _
set_option maxHeartbeats 2500000 in
theorem ZhA (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hmin : Zak G)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    {c : ℕ} (hc : (ZcR G Finset.univ).card=c) (hc3 : 3≤ c) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧Nonempty (ZbT a c b (by omega) ≃g G):=by
  obtain ⟨L,hab⟩:=ZhD G hG hn hmin hsmall hc (by omega)
  have hends:=L.Zdf G (by omega) hG hsmall
  have hf (i : Fin c) (hi : 2≤(L.flower G i).card) :
      ∃ e : G.induce (L.flower G i:Set V) ≃g Zen (L.flower G i).card,
        e ⟨L.vertex G i,Zgv G _⟩=none:=by
    have hR2 : 2≤(ZdA G (L.vertex G i)).card:=by
      have hh:=Finset.card_le_card (ZdB G (L.vertex G i)); omega
    have hR4:=ZdC G hG hsmall (by omega) _ (L.ZnE G i)
    exact Zgp G _ hG hi hR2 hR4 hmin
  have hnormal:=L.Zie G hG (by omega) hn hsmall (by omega) hmin (L.Zbj G hG hmin) hf hends.1 hab
  obtain ⟨eL,heL⟩:=hf ⟨0,by omega⟩ hends.1
  obtain ⟨eR,heR⟩:=hf ⟨c-1,by omega⟩ hends.2
  exact ⟨_,_,hends.1,hab,L.Zic G hG (by omega) hn hsmall (by omega) hnormal.1 hnormal.2 eL heL eR heR⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2500000 in
theorem ZdF (m : ℕ) (hm : 2 ≤ m) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧a+b=m+2∧ZbV 1 a b=ZdE m:=by
  by_cases h4 : m≤ 4
  · interval_cases m
    · exact ⟨2,2,by decide,by decide,by decide,by norm_num [ZbV,ZdE,T,X,delta]⟩
    · exact ⟨2,3,by decide,by decide,by decide,by norm_num [ZbV,ZdE,T,X,delta]⟩
    · exact ⟨3,3,by decide,by decide,by decide,by norm_num [ZbV,ZdE,T,X,delta]⟩
  · refine ⟨2,m,by decide,hm,by omega,?_⟩
    unfold ZdE
    rw [if_neg h4]
    have hne : (m:ℝ)≠3:=by exact_mod_cast (show m≠3 by omega)
    unfold ZbV delta
    rw [if_neg hne]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    norm_num [T,X]
    ring
set_option maxHeartbeats 2500000 in
theorem ZhB (hG : G.Connected) (hmin : Zak G)
    (hn : 3≤ Fintype.card V) (hc : (ZcR G Finset.univ).card=1) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧Nonempty (G ≃g ZbT a 1 b (by decide)):=by
  obtain ⟨r,hcut⟩:=Finset.card_eq_one.mp hc
  have hr : r∈ZcR G Finset.univ:=by rw [hcut]; simp
  have hU : (G.induce ((Finset.univ:Finset V):Set V)).Connected:=by
    rw [Finset.coe_univ]; exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
  obtain ⟨F⟩:=ZdG G r Finset.univ (Finset.mem_univ r) hU (by rw [Finset.card_univ]; omega)
    (by intro x hx hne h; rw [hcut,Finset.mem_singleton] at h; exact hne h)
  have hlen:=F.ZiC G r hr
  have hpos:=F.ZiE G r
  have hsum:=F.ZiF G r
  rw [Finset.card_univ] at hsum
  have hm : 2≤ F.parts.sum:=by omega
  have hopt:=ZdW F.parts hlen hpos
  have hw:=F.ZnM G r 1 (by norm_num)
  have hN:=ZbN G Finset.univ r
  have hNr : ((Zcj G Finset.univ).card:ℝ)=((ZaY G Finset.univ r).card:ℝ)+((Zlx G Finset.univ r).card:ℝ):=by exact_mod_cast hN
  obtain ⟨a,b,ha,hab,habs,hval⟩:=ZdF F.parts.sum hm
  obtain ⟨K,hK,hKcut,hKval⟩:=Zcb (V:=V) a 1 b (by decide) ha (ha.trans hab) (by omega)
  have hminr : ((Zcj G Finset.univ).card:ℝ)≤((Zcj K Finset.univ).card:ℝ):=by exact_mod_cast hmin K hK (hKcut.trans hc.symm)
  norm_num only [Nat.cast_one] at hKval
  rw [hval] at hKval
  have hEq : ZdE F.parts.sum=ZdI 1 F.parts:=by linarith only [hopt.1,hw,hNr,hminr,hKval]
  have hEqW : ZdI 1 F.parts=((Zcj G Finset.univ).card:ℝ):=by linarith only [hopt.1,hw,hNr,hminr,hKval,hEq]
  rw [ZdJ,one_mul,hNr] at hEqW
  have hs:=F.ZaX G r
  have hh:=F.Zln G r
  have hse : ((ZaY G Finset.univ r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum:=by linarith only [hEqW,hs,hh]
  have hhe : ((Zlx G Finset.univ r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod:=by linarith only [hEqW,hs,hh]
  rcases hopt.2 hEq with ⟨hm4,ho⟩|⟨hm5,hperm⟩
  · have hstar (x y : V) : G.Adj x y ↔ x≠y∧(x=r∨y=r) :=
      F.ZaD G r ho x (Finset.mem_univ x) y (Finset.mem_univ y)
    have hcases : Fintype.card V=3∨Fintype.card V=4∨Fintype.card V=5:=by omega
    rcases hcases with h3|h4|h5
    · exact ⟨2,2,by decide,by decide,ZmG G r 2 2 (by decide) (by decide) (by decide) (by decide) (by omega) hstar⟩
    · exact ⟨2,3,by decide,by decide,ZmG G r 2 3 (by decide) (by decide) (by decide) (by decide) (by omega) hstar⟩
    · exact ⟨3,3,by decide,by decide,ZmG G r 3 3 (by decide) (by decide) (by decide) (by decide) (by omega) hstar⟩
  · exact F.ZnA G r hse hhe hm5 hperm
end
end CutGraph
namespace CutArithmetic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
theorem Zdr (k : ℕ) :
    let m:=(k+4:ℕ)
    T (m:ℝ)-m < 3*((2:ℝ)^m-1-T (m:ℝ)):=by
  induction k with
  | zero => norm_num [T]
  | succ k ih =>
    dsimp at ih ⊢
    have he : k+1+4=k+4+1:=by omega
    rw [he,pow_succ]
    push_cast
    push_cast at ih
    unfold T at *
    have hk : 0≤(k:ℝ):=by positivity
    nlinarith [sq_nonneg (k:ℝ)]
set_option maxHeartbeats 2000000 in
theorem ZdZ (R : ℝ) (m : ℕ) (hR : 3≤ R) (hm : 3 ≤ m) :
    Zdy R m≤(m:ℝ)+R*2^m ∧
      (Zdy R m=(m:ℝ)+R*2^m → m=3∧R=3):=by
  by_cases h3 : m=3
  · subst m
    norm_num [Zdy,T]
    exact ⟨by linarith,fun h=>by linarith⟩
  · have h:=Zdr (m-4)
    have he : m-4+4=m:=by omega
    dsimp at h
    rw [he] at h
    have hp:=Zdq (m-3)
    have hep : m-3+3=m:=by omega
    dsimp at hp
    rw [hep] at hp
    have hprod:=mul_nonneg (show 0≤ R-3 by linarith) (show 0≤(2:ℝ)^m-1-T (m:ℝ) by linarith [hp.1])
    unfold Zdy
    rw [if_neg (by omega : m≠2)]
    exact ⟨by nlinarith,fun he=>by exfalso; nlinarith⟩
set_option maxHeartbeats 2000000 in
theorem ZdQ (R : ℝ) (l : List ℕ)
    (hR : 3≤ R) (hl : l≠[]) (hp : ∀ x∈l,1≤ x) :
    Zdy R l.sum≤ ZdI R l ∧
    (Zdy R l.sum=ZdI R l →
      (l=[l.sum] ∧ l.sum≠2) ∨ l=[1,1] ∨ (l.sum=3 ∧ (∀ x∈l,x=1) ∧ R=3)):=by
  by_cases hbig : ∃ x∈l,2≤ x
  · have h:=ZdT R l (by linarith) hp hbig
    have hm : 2≤ l.sum:=by
      obtain ⟨x,hx,hx2⟩:=hbig
      exact hx2.trans (List.le_sum_of_mem hx)
    have hg : Zdy R l.sum≤ ZdI R [l.sum]:=by
      rw [Zeg]
      unfold Zdy
      split <;> linarith
    refine ⟨hg.trans h.1,fun he=>?_⟩
    have hlen : l.length< 2:=by
      by_contra! hh
      have hs:=h.2 hh
      linarith
    cases l with
    | nil => exact (hl rfl).elim
    | cons x t =>
      have ht : t=[]:=List.length_eq_zero_iff.mp (by change t.length+1< 2 at hlen; omega)
      subst t
      left
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero,true_and]
      intro he2
      subst x
      norm_num [Zdy,Zeg,T] at he
  · have ho : ∀ x∈l,x=1:=by
      intro x hx
      have h1:=hp x hx
      by_contra hh
      exact hbig ⟨x,hx,by omega⟩
    have h:=ZdK R l ho
    have hVal:=h.1
    rw [←h.2] at hVal
    have hpos : 0< l.sum:=by
      rw [h.2]
      exact List.length_pos_iff.mpr hl
    by_cases hm : 3≤ l.sum
    · have hs:=ZdZ R l.sum hR hm
      rw [←hVal] at hs
      exact ⟨hs.1,fun he=>Or.inr (Or.inr ⟨(hs.2 he).1,ho,(hs.2 he).2⟩)⟩
    · have hsum : l.sum=1 ∨ l.sum=2:=by omega
      rcases hsum with hsum|hsum
      · have hlen : l.length=1:=h.2.symm.trans hsum
        obtain ⟨x,hx⟩:=List.length_eq_one_iff.mp hlen
        have hx1:=ho x (by simp [hx])
        subst l; subst x
        norm_num [Zdy,Zeg,T]
      · have hlen : l.length=2:=h.2.symm.trans hsum
        cases l with
        | nil => simp at hlen
        | cons x t =>
          cases t with
          | nil => simp at hlen
          | cons y t =>
            have ht : t=[]:=List.length_eq_zero_iff.mp (by change t.length+1+1=2 at hlen; omega)
            subst t
            have hx1:=ho x (by simp)
            have hy1:=ho y (by simp)
            subst x; subst y
            norm_num [Zdy,ZdI,T]
end
end CutArithmetic
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2000000 in
theorem Zgu (hG : G.Connected) (r : V)
    (hF2 : 2≤(Zgn G r).card) (hR2 : 2≤(ZdA G r).card)
    (hR4 : 3≤(Zlx G (ZdA G r) r).card)
    (hmin : ∀ K : SimpleGraph V, K.Connected →
      (ZcR K Finset.univ).card=(ZcR G Finset.univ).card →
      (Zcj G Finset.univ).card≤(Zcj K Finset.univ).card) :
    ∃ F : Zaj G r (Zgn G r),
      ((ZaY G (Zgn G r) r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum ∧
      ((Zlx G (Zgn G r) r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod ∧
      ((F.parts=[(Zgn G r).card-1] ∧ (Zgn G r).card-1≠2) ∨ F.parts=[1,1] ∨ (F.parts.sum=3 ∧ (∀ m∈F.parts,m=1) ∧ (Zlx G (ZdA G r) r).card=3)):=by
  let A:=Zgn G r
  let B:=ZdA G r
  let R : ℝ:=(Zlx G B r).card
  let rA : ↥(A:Set V):=⟨r,Zgv G r⟩
  let K:=Zep ↥(A:Set V) rA
  let G':=Zkb G A K
  have hs:=Zei G hG r
  have hA:=ZdM G hG r
  have hB:=Zef G hG r
  obtain ⟨F⟩:=ZdG G r A (Zgv G r) hA hF2 (ZdV G hG r)
  have hK:=Zet rA
  have hG':=hs.Zkh G K hK hB
  have hAcut : ((ZcR G A).erase r).card=0:=by
    apply Finset.card_eq_zero.mpr
    ext x
    simp only [Finset.mem_erase,Finset.notMem_empty,iff_false,not_and]
    intro hne hc
    exact ZdV G hG r x (ZcS G A hc) hne hc
  have hh:=hs.ZcT G hA hB hF2 hR2
  rw [hAcut] at hh
  have hKcut:=hs.Zkj G K hK hB hF2 hR2
  rw [Zeu rA] at hKcut
  have hcutEq : (ZcR G' Finset.univ).card=(ZcR G Finset.univ).card:=hKcut.trans hh.symm
  have hcomp:=hmin G' hG' hcutEq
  have hKcount:=hs.Zki G K
  rw [Zev rA,Zes rA] at hKcount
  have hAc : Fintype.card ↥(A:Set V)=A.card:=Fintype.card_coe A
  rw [hAc] at hKcount
  have hGcount:=hs.ZcQ G
  rw [hKcount,hGcount] at hcomp
  change (ZaY G A r).card+(ZaY G B r).card+(Zlx G A r).card*(Zlx G B r).card≤
    (ZaY (Zen A.card) Finset.univ none).card+(ZaY G B r).card+(Zlx (Zen A.card) Finset.univ none).card*(Zlx G B r).card at hcomp
  change 3≤(Zlx G B r).card at hR4
  change 2≤ A.card at hF2
  have hcomp' :
    ((ZaY G A r).card:ℝ)+R*((Zlx G A r).card:ℝ)≤
    ((ZaY (Zen A.card) Finset.univ none).card:ℝ)+R*((Zlx (Zen A.card) Finset.univ none).card:ℝ):=by
    have hh : (ZaY G A r).card+(Zlx G A r).card*(Zlx G B r).card≤
      (ZaY (Zen A.card) Finset.univ none).card+(Zlx (Zen A.card) Finset.univ none).card*(Zlx G B r).card:=by omega
    have hc : ((ZaY G A r).card:ℝ)+((Zlx G A r).card:ℝ)*R≤
      ((ZaY (Zen A.card) Finset.univ none).card:ℝ)+((Zlx (Zen A.card) Finset.univ none).card:ℝ)*R:=by dsimp [R]; exact_mod_cast hh
    linarith
  have he : A.card-1+1=A.card:=by omega
  have hw:=Zdz (A.card-1) R
  rw [he] at hw
  rw [←hw] at hcomp'
  have hR : 3≤ R:=by dsimp [R]; exact_mod_cast hR4
  have hlow:=F.ZnM G r R (by linarith)
  have hg:=ZdQ R F.parts hR (F.ZiD G r) (F.ZiE G r)
  rw [F.ZiF G r] at hg
  have heF : Zdy R (A.card-1)=ZdI R F.parts:=by linarith [hg.1]
  have heW : ZdI R F.parts=((ZaY G A r).card:ℝ)+R*((Zlx G A r).card:ℝ):=by linarith
  rw [ZdJ] at heW
  have hroot:=F.Zln G r
  have havoid:=F.ZaX G r
  have hRp : 0< R:=by linarith
  have hprod : 0≤ R*(((Zlx G A r).card:ℝ)-(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod):=mul_nonneg hRp.le (sub_nonneg.mpr hroot)
  have hrootEq : ((Zlx G A r).card:ℝ)=(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod:=by
    by_contra hn
    have hm:=mul_pos hRp (show 0<((Zlx G A r).card:ℝ)-(F.parts.map (fun m : ℕ=>1+T (m:ℝ))).prod by exact sub_pos.mpr (lt_of_le_of_ne hroot (fun he=>hn he.symm)))
    nlinarith only [hm,heW,havoid]
  have havoidEq : ((ZaY G A r).card:ℝ)=(F.parts.map (fun m : ℕ=>T (m:ℝ))).sum:=by rw [hrootEq] at heW; linarith
  have hcases:=hg.2 heF
  refine ⟨F,havoidEq,hrootEq,?_⟩
  rcases hcases with h|h|⟨hm,ho,hR_eq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨?_,ho,?_⟩)
    · rwa [F.ZiF G r]
    · dsimp [R,B] at hR_eq; exact_mod_cast hR_eq
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option maxHeartbeats 2500000 in
theorem ZdD (hG : G.Connected) {r s : V}
    (hr : r∈ZcR G Finset.univ) (hs : s∈ZcR G Finset.univ) (hne : r≠s)
    (hFs : 2≤(Zgn G s).card) :
    3≤(ZdA G r).card ∧ 3≤(Zlx G (ZdA G r) r).card:=by
  have hdis:=Zgq G hG hr hs hne
  have hrF : r∉Zgn G s:=fun hm=>Finset.disjoint_left.mp hdis (Zgv G r) hm
  have hsub : insert r (Zgn G s)⊆ZdA G r:=by
    apply Finset.insert_subset_iff.mpr
    refine ⟨(Zei G hG r).ZlT G,?_⟩
    intro x hx
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_univ _,fun h=>Finset.disjoint_left.mp hdis (Finset.mem_erase.mp h).2 hx⟩
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hrF] at hcard
  have hroot:=ZlE G (Zef G hG r) ((Zei G hG r).ZlT G)
  exact ⟨by omega,by omega⟩
set_option maxHeartbeats 2500000 in
theorem ZhE (hG : G.Connected) (hmin : Zak G)
    (hc : (ZcR G Finset.univ).card=2) (r : V)
    (hF2 : 2≤(Zgn G r).card) (hRcard : 3≤(ZdA G r).card)
    (hR3 : 3≤(Zlx G (ZdA G r) r).card) :
    ∃ e : G.induce (Zgn G r:Set V) ≃g Zen (Zgn G r).card,
      e ⟨r,Zgv G r⟩=none:=by
  obtain ⟨F,hs,hh,hp⟩:=Zgu G hG r hF2 (by omega) hR3 hmin
  rcases hp with hp|hp|⟨h3,ho,hR⟩
  · exact F.Zij G r (Zgv G r) hF2 hs hh (Or.inl hp)
  · exact F.Zij G r (Zgv G r) hF2 hs hh (Or.inr hp)
  · exfalso
    have hA4 : (Zgn G r).card=4:=by have h:=F.ZiF G r; omega
    have hB3 : (ZdA G r).card=3:=by
      have h:=ZlE G (Zef G hG r) ((Zei G hG r).ZlT G); omega
    have hsplit:=Zei G hG r
    have hn6 : Fintype.card V=6:=by have h:=hsplit.ZbO G; omega
    have hN:=Zcn G (ZdA G r) (Zef G hG r)
    rw [hB3] at hN
    have hdecomp:=ZbN G (ZdA G r) r
    have hAvo : 3≤(ZaY G (ZdA G r) r).card:=by omega
    have hweight:=F.ZnM G r 3 (by norm_num)
    have hval:=(ZdK 3 F.parts ho)
    have hlen : F.parts.length=3:=hval.2.symm.trans h3
    rw [hlen] at hval
    have hval27 : ZdI 3 F.parts=27:=by norm_num at hval; exact hval.1
    have hNlow:=hsplit.ZcQ G
    rw [hR] at hNlow
    have hNlow' : ((Zcj G Finset.univ).card:ℝ)=
      ((ZaY G (Zgn G r) r).card:ℝ)+((ZaY G (ZdA G r) r).card:ℝ)+3*((Zlx G (Zgn G r) r).card:ℝ):=by
      exact_mod_cast (show (Zcj G Finset.univ).card=(ZaY G (Zgn G r) r).card+(ZaY G (ZdA G r) r).card+3*(Zlx G (Zgn G r) r).card from by omega)
    have hAvor : (3:ℝ)≤((ZaY G (ZdA G r) r).card:ℝ):=by exact_mod_cast hAvo
    obtain ⟨K,hK,hKcut,hKcount⟩:=Zcb (V:=V) 3 2 3 (by decide) (by decide) (by decide) (by omega)
    have hKval : ZbV 2 3 3=28:=by norm_num [ZbV,T,X,delta]
    norm_num only [Nat.cast_ofNat] at hKcount; rw [hKval] at hKcount
    have hminN : ((Zcj G Finset.univ).card:ℝ)≤((Zcj K Finset.univ).card:ℝ):=by exact_mod_cast hmin K hK (hKcut.trans hc.symm)
    rw [hval27] at hweight
    linarith
set_option maxHeartbeats 2500000 in
theorem ZhC (hG : G.Connected) (hn : 2≤ Fintype.card V)
    (hmin : Zak G)
    (hsmall : ∀ B, Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2)
    (hc : (ZcR G Finset.univ).card=2) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧Nonempty (ZbT a 2 b (by decide) ≃g G):=by
  obtain ⟨L,hab⟩:=ZhD G hG hn hmin hsmall hc (by decide)
  have hends:=L.Zdf G (by decide) hG hsmall
  let z : Fin 2:=0
  let s : Fin 2:=1
  have hnz : L.vertex G z≠L.vertex G s:=fun hh=>by have h:=L.ZnG G hh; exact (by decide : z≠s) h
  have hzR:=ZdD G hG (L.ZnE G z) (L.ZnE G s) hnz hends.2
  have hsR:=ZdD G hG (L.ZnE G s) (L.ZnE G z) hnz.symm hends.1
  obtain ⟨eL,heL⟩:=ZhE G hG hmin hc (L.vertex G z) hends.1 hzR.1 hzR.2
  obtain ⟨eR,heR⟩:=ZhE G hG hmin hc (L.vertex G s) hends.2 hsR.1 hsR.2
  have hf (i : Fin 2) (_ : 2≤(L.flower G i).card) :
      ∃ e : G.induce (L.flower G i:Set V) ≃g Zen (L.flower G i).card,
        e ⟨L.vertex G i,Zgv G _⟩=none:=by
    fin_cases i
    · exact ⟨eL,heL⟩
    · exact ⟨eR,heR⟩
  have hnormal:=L.Zie G hG (by decide) hn hsmall (by decide) hmin (L.Zbj G hG hmin) hf hends.1 hab
  exact ⟨_,_,hends.1,hab,L.Zic G hG (by decide) hn hsmall (by decide) hnormal.1 hnormal.2 eL heL eR heR⟩
end
end CutGraph
namespace CutGraph
open SimpleGraph CutArithmetic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000 in
theorem Zdm {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    ∃ K : SimpleGraph (Fin n),K.Connected∧(ZcR K Finset.univ).card=(ZcR G Finset.univ).card∧
      Zak K ∧ (Zcj K Finset.univ).card≤(Zcj G Finset.univ).card:=by
  let P (k : ℕ):=∃ H : SimpleGraph (Fin n),H.Connected∧(ZcR H Finset.univ).card=(ZcR G Finset.univ).card∧(Zcj H Finset.univ).card=k
  have hP : ∃ k,P k:=⟨_,G,hG,rfl,rfl⟩
  obtain ⟨K,hK,hkc,hkn⟩:=Nat.find_spec hP
  have hmin : Zak K:=by
    intro H hH hhc
    rw [hkn]
    exact Nat.find_min' hP ⟨H,hH,hhc.trans hkc,rfl⟩
  exact ⟨K,hK,hkc,hmin,hmin G hG hkc.symm⟩
set_option maxHeartbeats 2500000 in
theorem ZhH {n c : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hmin : Zak G) (hc1 : 1≤ c) (hcn : c≤ n-2) (hc : (ZcR G Finset.univ).card=c)
    (hsmall : ∀ B,Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧a+b+c-2=n∧Nonempty (G ≃g ZbT a c b (by omega)):=by
  have hn3 : 3≤ Fintype.card (Fin n):=by rw [Fintype.card_fin]; omega
  have hn2 : 2≤ Fintype.card (Fin n):=by omega
  have hex : ∃ a b : ℕ,2≤ a∧a≤ b∧Nonempty (G ≃g ZbT a c b (by omega)):=by
    by_cases h1 : c=1
    · have hc':=hc.trans h1
      subst h1
      exact ZhB G hG hmin hn3 hc'
    · by_cases h2 : c=2
      · have hc':=hc.trans h2
        subst h2
        obtain ⟨a,b,ha,hab,⟨e⟩⟩:=ZhC G hG hn2 hmin hsmall hc'
        exact ⟨a,b,ha,hab,⟨e.symm⟩⟩
      · obtain ⟨a,b,ha,hab,⟨e⟩⟩:=ZhA G hG hn2 hmin hsmall hc (by omega)
        exact ⟨a,b,ha,hab,⟨e.symm⟩⟩
  obtain ⟨a,b,ha,hab,⟨e⟩⟩:=hex
  have he:=Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin,Zcd a c b ha (ha.trans hab)] at he
  exact ⟨a,b,ha,hab,he.symm,⟨e⟩⟩
def Zad (n : ℕ) : Prop :=
  ∀ (K : SimpleGraph (Fin n)), K.Connected → 1≤(ZcR K Finset.univ).card →
    (ZcR K Finset.univ).card≤ n-2 →
    ∃ a b : ℕ,2≤ a∧a≤ b∧a+b=(ZhR K Finset.univ).card+2∧
      ZbV ((ZcR K Finset.univ).card:ℝ) a b≤((Zcj K Finset.univ).card:ℝ)
set_option maxHeartbeats 2500000 in
theorem ZnK {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hmin : Zak G) (hc : 1≤(ZcR G Finset.univ).card)
    (ih : ∀ d < n,Zad d) :
    ∀ B,Zal G Finset.univ B → (B∩ZcR G Finset.univ).card≤ 2:=by
  intro B hB
  by_contra! h3
  obtain ⟨a,b,ha,hb,hab,hlt⟩:=ZhJ G hG hB (by omega)
    (by intro d hd K hK hc1 hc2
        have hd' : d < n:=by simpa only [Fintype.card_fin] using hd
        obtain ⟨a,b,ha,hab,hs,hN⟩:=ih d hd' K hK hc1 hc2
        exact ⟨a,b,ha,ha.trans hab,hs,hN⟩)
  let c:=(ZcR G Finset.univ).card
  have htotal:=ZcY G
  have hsz : Fintype.card (Fin n)=a+b+c-2:=by dsimp [c]; omega
  obtain ⟨K,hK,hkc,hkn⟩:=Zcb (V:=Fin n) a c b (by exact hc) ha hb hsz
  have hminr : ((Zcj G Finset.univ).card:ℝ)≤((Zcj K Finset.univ).card:ℝ):=by exact_mod_cast hmin K hK hkc
  rw [hkn] at hminr
  exact (not_lt_of_ge hminr) hlt
set_option maxHeartbeats 2500000 in
theorem ZeH (n : ℕ) : Zad n:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hG hc1 hcn
    obtain ⟨K,hK,hkc,hmin,hNK⟩:=Zdm G hG
    have hcK : 1≤(ZcR K Finset.univ).card:=by omega
    have hcnK : (ZcR K Finset.univ).card≤ n-2:=by omega
    have hsmall:=ZnK K hK hmin hcK ih
    let c:=(ZcR K Finset.univ).card
    obtain ⟨a,b,ha,hab,hsize,⟨e⟩⟩:=ZhH K hK hmin hcK hcnK rfl hsmall
    have hN:=ZfU e
    have hNr : ((Zcj (ZbT a c b (by omega)) Finset.univ).card:ℝ)=((Zcj K Finset.univ).card:ℝ):=by exact_mod_cast hN
    rw [ZbZ a c b (by omega) (by omega) (by omega)] at hNr
    have hnon:=ZcY G
    have htotal:=ZcY K
    have horder : a+b=(ZhR G Finset.univ).card+2:=by rw [Fintype.card_fin] at hnon htotal; omega
    have hNK' : ((Zcj K Finset.univ).card:ℝ)≤((Zcj G Finset.univ).card:ℝ):=by exact_mod_cast hNK
    refine ⟨a,b,ha,hab,horder,?_⟩
    have hc' : c=(ZcR G Finset.univ).card:=hkc
    rw [←hc',hNr]
    exact hNK'
theorem ZhG {n c : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hmin : Zak G) (hc1 : 1≤ c) (hcn : c≤ n-2) (hc : (ZcR G Finset.univ).card=c) :
    ∃ a b : ℕ,2≤ a∧a≤ b∧a+b+c-2=n∧Nonempty (G ≃g ZbT a c b (by omega)):=by
  exact ZhH G hG hmin hc1 hcn hc
    (ZnK G hG hmin (by omega) (fun d _=>ZeH d))
end
end CutGraph
namespace OMA.S_fewest_connected_induced_subgraphs_cut_vertices
open scoped Classical
theorem connectedSets_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    connectedSets G=(CutGraph.Zcj G Finset.univ).card:=by
  unfold connectedSets CutGraph.Zcj
  simp
theorem cutVertices_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    cutVertices G=(CutGraph.ZcR G Finset.univ).card:=by
  unfold cutVertices CutGraph.ZcR
  congr 1
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Finset.coe_erase,Finset.coe_univ,Set.compl_eq_univ_diff]
theorem chain_eq (a c b : ℕ) (hc : 0< c) : chain a c b hc=CutGraph.ZbT a c b hc:=rfl
open CutGraph CutArithmetic
set_option maxHeartbeats 1000000 in
theorem chainMin_lower (n c : ℕ) (hc : 1≤ c) (hcn : c≤ n-2)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hcut : cutVertices G=c) :
    chainMin n c hc≤ connectedSets G:=by
  have hc':=(cutVertices_eq G).symm.trans hcut
  obtain ⟨a,b,ha,hab,hsize,hN⟩:=ZeH n G hG (by omega) (by omega)
  have htotal:=ZcY G
  rw [Fintype.card_fin,hc'] at htotal
  rw [hc'] at hN
  have hsum : a+b=n-c+2:=by omega
  have hNs : ((connectedSets (chain a c b hc)):ℝ)=ZbV (c:ℝ) (a:ℝ) (b:ℝ):=by
    rw [connectedSets_eq,chain_eq,ZbZ a c b hc (by omega) (by omega)]
  have hN' : connectedSets (chain a c b hc)≤ connectedSets G:=by
    rw [connectedSets_eq G]
    exact_mod_cast hNs.trans_le hN
  exact (Nat.sInf_le (show connectedSets (chain a c b hc)∈{N | ∃ a b : ℕ, 2≤ a ∧ a≤ b ∧ a+b=n-c+2 ∧ N=connectedSets (chain a c b hc)} from
    ⟨a,b,ha,hab,hsum,rfl⟩)).trans hN'
set_option maxHeartbeats 1000000 in
theorem verified_main : ∀ (n c : ℕ) (hc : 1 ≤ c), 3 ≤ n → c ≤ n - 2 → ∀ G : SimpleGraph (Fin n), G.Connected →
    cutVertices G = c →
    chainMin n c hc ≤ connectedSets G ∧
      (connectedSets G = chainMin n c hc →
        ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b + c - 2 = n ∧ Nonempty (G ≃g chain a c b hc)):=by
  intro n c hc hn hcn G hG hcut
  refine ⟨chainMin_lower n c hc hcn G hG hcut,?_⟩
  intro he
  have hc':=(cutVertices_eq G).symm.trans hcut
  have hmin : Zak G:=by
    intro K hK hkc
    have hKcut : cutVertices K=c:=(cutVertices_eq K).trans (hkc.trans hc')
    have hbound:=chainMin_lower n c hc hcn K hK hKcut
    rw [←connectedSets_eq G,←connectedSets_eq K,he]
    exact hbound
  obtain ⟨a,b,ha,hab,hsize,⟨e⟩⟩:=ZhG G hG hmin hc hcn hc'
  exact ⟨a,b,ha,ha.trans hab,hsize,⟨by rw [chain_eq]; exact e⟩⟩
end OMA.S_fewest_connected_induced_subgraphs_cut_vertices
theorem OMA.solution : type_of% @OMA.S_fewest_connected_induced_subgraphs_cut_vertices.main:=by
  exact OMA.S_fewest_connected_induced_subgraphs_cut_vertices.verified_main
