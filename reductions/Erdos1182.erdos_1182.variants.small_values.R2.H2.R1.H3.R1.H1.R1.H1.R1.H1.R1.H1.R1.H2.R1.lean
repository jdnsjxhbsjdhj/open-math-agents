import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! For an independent seven-set, two singleton and two double attachments
with pairwise disjoint private neighborhoods leave only three four-cycle
models and two stars centered on a double attachment. All other
triangle-free four-vertex cores admit the required copy. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem disjoint_gate (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (g : Fin 11 ↪ Fin 21) (hp : (∀ i j : Fin 11, i<j → 4≤j.val →
        (C.Adj (g i) (g j) ↔
          (i.val=0 ∧ j.val=4) ∨ (i.val=1 ∧ j.val=5) ∨
          (i.val=2 ∧ (j.val=6 ∨ j.val=7)) ∨
          (i.val=3 ∧ (j.val=8 ∨ j.val=9))))) :
    (((C.Adj (g 0) (g 2) ∧ C.Adj (g 0) (g 3) ∧ C.Adj (g 1) (g 2) ∧ C.Adj (g 1) (g 3)) ∨
        (C.Adj (g 0) (g 2) ∧ C.Adj (g 1) (g 2) ∧ C.Adj (g 2) (g 3)) ∨
        (C.Adj (g 0) (g 1) ∧ C.Adj (g 0) (g 3) ∧ C.Adj (g 1) (g 2) ∧ C.Adj (g 2) (g 3)) ∨
        (C.Adj (g 0) (g 1) ∧ C.Adj (g 0) (g 2) ∧ C.Adj (g 1) (g 3) ∧ C.Adj (g 2) (g 3)) ∨
        (C.Adj (g 0) (g 3) ∧ C.Adj (g 1) (g 3) ∧ C.Adj (g 2) (g 3)))) ∨
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let pairBit (i j:Fin 4):Fin 6 :=
    (![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]] : Fin 4→Fin 4→Fin 6) i j
  let core (e:Fin 64) (i j:Fin 4):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 64):Prop := ∀ i j k:Fin 4, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI (e:Fin 64) : Decidable (triFree e) := by unfold triFree;infer_instance
  let extra (i j:Fin 11):Prop :=
    (i.val=0 ∧ j.val=4) ∨ (i.val=1 ∧ j.val=5) ∨
    (i.val=2 ∧ (j.val=6 ∨ j.val=7)) ∨ (i.val=3 ∧ (j.val=8 ∨ j.val=9))
  letI (i j:Fin 11) : Decidable (extra i j) := by unfold extra;infer_instance
  let edge (e:Fin 64) (i j:Fin 11):Bool :=
    if i=j then false else if (max i j).val<4 then core e (Fin.ofNat 4 (min i j).val) (Fin.ofNat 4 (max i j).val) else decide (extra (min i j) (max i j))
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool := (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 64) (n:Nat):Prop := Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI (e:Fin 64) (n:Nat) : Decidable (good e n) := by unfold good;infer_instance
  let bad (e:Fin 64):Prop := e=30∨e=42∨e=45∨e=51∨e=52
  letI (e:Fin 64) : Decidable (bad e) := by unfold bad;infer_instance
  let row : Fin 64 → Nat := fun e => (#[11345492195110,11628743902480,11345042359840,11628708906790,11345544497200,11486438115640,11626552448545,11626552432165,11272027919905,11628691150630,11626837657120,0,11272027919905,11486438115640,11626552448545,0,11272530057265,11486420359480,11345042359840,11628708906790,11485101770800,0,11484816562225,0,11626837657120,11626837640740,11626837657120,0,11485101770800,0,0,0,11344092038950,11343085405990,11343085405990,11343085405990,11343083235640,11343083235640,0,0,11270356174630,11270356174630,0,0,11270955829030,0,0,0,11270354004280,11270354004280,11343969158950,0,0,0,0,0,0,0,0,0,0,0,0,0] : Array Nat)[e.val]!
  have checked : ∀ e:Fin 64, triFree e → good e (row e) ∨ bad e := by decide +revert
  let f (i:Fin 4):Fin 11 := Fin.castLE (by decide) i
  let p : Fin 6→Bool := ![decide (C.Adj (g 0) (g 1)),decide (C.Adj (g 0) (g 2)),decide (C.Adj (g 0) (g 3)),
    decide (C.Adj (g 1) (g 2)),decide (C.Adj (g 1) (g 3)),decide (C.Adj (g 2) (g 3))]
  let rawEncode (p : Fin 6→Bool) : Fin 64 :=
    Fin.ofNat 64 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0))
  have spec (p:Fin 6→Bool) (i:Fin 6) : (rawEncode p).val.testBit i.val=p i := by decide +revert
  let e := rawEncode p
  have hc : ∀ i j:Fin 4, core e i j=true ↔ C.Adj (g (f i)) (g (f j)) := by
    intro i j
    have he : core e i j = if i=j then false else p (pairBit i j) := by unfold core e;rw [spec]
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [p,pairBit,f,Fin.castLE] <;> exact adj_comm C _ _
  have htri : triFree e := by
    intro i j k h
    have hi := (hc i j).mp h.1
    have hj := (hc i k).mp h.2.1
    have hk := (hc j k).mp h.2.2
    exact (C.isIndepSet_neighborSet_of_triangleFree ht (g (f i))) hi hj hk.ne hk
  rcases checked e htri with hh|hb
  · right
    have ord (i j:Fin 11) (hij:i<j) (had:C.Adj (g i) (g j)) : edge e i j=true := by
      simp only [edge,if_neg hij.ne,min_eq_left hij.le,max_eq_right hij.le]
      by_cases hj:j.val<4
      · have hi:i.val<4:=by omega
        rw [if_pos hj]
        apply (hc _ _).mpr
        have hi':f (Fin.ofNat 4 i.val)=i:=by apply Fin.ext; exact Nat.mod_eq_of_lt hi
        have hj':f (Fin.ofNat 4 j.val)=j:=by apply Fin.ext; exact Nat.mod_eq_of_lt hj
        change C.Adj (g (f (Fin.ofNat 4 i.val))) (g (f (Fin.ofNat 4 j.val)))
        rw [hi',hj']; exact had
      · rw [if_neg hj]
        exact decide_eq_true ((hp i j hij (by omega)).mp had)
    have he (i j:Fin 11) (ha:C.Adj (g i) (g j)):edge e i j=true:=by
      by_cases hij:i<j
      · exact ord i j hij ha
      · have hn:i≠j:=fun h=>ha.ne (congrArg g h)
        have hs:edge e i j=edge e j i:=by
          simp only [edge,if_neg hn,if_neg (Ne.symm hn)]
          rw [min_comm,max_comm]
        rw [hs]
        exact ord j i (lt_of_le_of_ne (le_of_not_gt hij) hn.symm) ha.symm
    let F:Fin 11 ↪ Fin 21:=⟨g ∘ decode (row e),g.injective.comp hh.1⟩
    refine ⟨⟨⟨F,?_⟩,F.injective⟩⟩
    intro i j h
    obtain ⟨hne,hbit⟩:=h
    exact ⟨F.injective.ne hne,fun ha=>Bool.noConfusion (hbit.symm.trans (hh.2 i j (he _ _ ha)))⟩
  · left
    rcases hb with h|h|h|h|h
    · left
      refine ⟨(hc 0 2).mp (by rw [h]; decide),(hc 0 3).mp (by rw [h]; decide),(hc 1 2).mp (by rw [h]; decide),(hc 1 3).mp (by rw [h]; decide)⟩
    · right; left
      refine ⟨(hc 0 2).mp (by rw [h]; decide),(hc 1 2).mp (by rw [h]; decide),(hc 2 3).mp (by rw [h]; decide)⟩
    · right; right; left
      refine ⟨(hc 0 1).mp (by rw [h]; decide),(hc 0 3).mp (by rw [h]; decide),(hc 1 2).mp (by rw [h]; decide),(hc 2 3).mp (by rw [h]; decide)⟩
    · right; right; right; left
      refine ⟨(hc 0 1).mp (by rw [h]; decide),(hc 0 2).mp (by rw [h]; decide),(hc 1 3).mp (by rw [h]; decide),(hc 2 3).mp (by rw [h]; decide)⟩
    · right; right; right; right
      refine ⟨(hc 0 3).mp (by rw [h]; decide),(hc 1 3).mp (by rw [h]; decide),(hc 2 3).mp (by rw [h]; decide)⟩

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤7) →
    (∃ S : Finset (Fin 21), S.card=7 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ (S : Finset (Fin 21)) (x : Fin 4 ↪ Fin 21), S.card=7 → C.IsIndepSet (S : Set (Fin 21)) →
      (∀ i, x i∉S) → (∀ i : Fin 3, (S.filter (C.Adj (x (Fin.ofNat 4 i.val)))).card=1) →
      (1≤(S.filter (C.Adj (x 3))).card ∧ (S.filter (C.Adj (x 3))).card≤2) →
      ((S.filter (C.Adj (x 3))).card=2 →
        ¬(C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 3) ∧ C.Adj (x 2) (x 3))) → False) →
    (∀ g : Fin 11 ↪ Fin 21, (∀ i j : Fin 11, i<j → 4≤j.val →
        (C.Adj (g i) (g j) ↔
          (i.val=0 ∧ j.val=4) ∨ (i.val=1 ∧ j.val=5) ∨
          (i.val=2 ∧ (j.val=6 ∨ j.val=7)) ∨
          (i.val=3 ∧ (j.val=8 ∨ j.val=9)))) → False) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤7) →
    (∃ S : Finset (Fin 21), S.card=7 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ (S : Finset (Fin 21)) (x : Fin 4 ↪ Fin 21), S.card=7 → C.IsIndepSet (S : Set (Fin 21)) →
      (∀ i, x i∉S) → (∀ i : Fin 3, (S.filter (C.Adj (x (Fin.ofNat 4 i.val)))).card=1) →
      (1≤(S.filter (C.Adj (x 3))).card ∧ (S.filter (C.Adj (x 3))).card≤2) →
      ((S.filter (C.Adj (x 3))).card=2 →
        ¬(C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 3) ∧ C.Adj (x 2) (x 3))) → False) →
    (∃ g : Fin 11 ↪ Fin 21, (∀ i j : Fin 11, i<j → 4≤j.val →
        (C.Adj (g i) (g j) ↔
          (i.val=0 ∧ j.val=4) ∨ (i.val=1 ∧ j.val=5) ∨
          (i.val=2 ∧ (j.val=6 ∨ j.val=7)) ∨
          (i.val=3 ∧ (j.val=8 ∨ j.val=9))))) →
    (∀ g : Fin 11 ↪ Fin 21, (∀ i j : Fin 11, i<j → 4≤j.val →
        (C.Adj (g i) (g j) ↔
          (i.val=0 ∧ j.val=4) ∨ (i.val=1 ∧ j.val=5) ∨
          (i.val=2 ∧ (j.val=6 ∨ j.val=7)) ∨
          (i.val=3 ∧ (j.val=8 ∨ j.val=9)))) → ((C.Adj (g 0) (g 2) ∧ C.Adj (g 0) (g 3) ∧ C.Adj (g 1) (g 2) ∧ C.Adj (g 1) (g 3)) ∨
        (C.Adj (g 0) (g 2) ∧ C.Adj (g 1) (g 2) ∧ C.Adj (g 2) (g 3)) ∨
        (C.Adj (g 0) (g 1) ∧ C.Adj (g 0) (g 3) ∧ C.Adj (g 1) (g 2) ∧ C.Adj (g 2) (g 3)) ∨
        (C.Adj (g 0) (g 1) ∧ C.Adj (g 0) (g 2) ∧ C.Adj (g 1) (g 3) ∧ C.Adj (g 2) (g 3)) ∨
        (C.Adj (g 0) (g 3) ∧ C.Adj (g 1) (g 3) ∧ C.Adj (g 2) (g 3)))) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 C ht hd ha h7 hn
  by_cases hex : ∃ g : Fin 11 ↪ Fin 21, (∀ i j : Fin 11, i<j → 4≤j.val →
        (C.Adj (g i) (g j) ↔
          (i.val=0 ∧ j.val=4) ∨ (i.val=1 ∧ j.val=5) ∨
          (i.val=2 ∧ (j.val=6 ∨ j.val=7)) ∨
          (i.val=3 ∧ (j.val=8 ∨ j.val=9))))
  · by_contra hbad
    apply hbad
    exact h2 C ht hd ha h7 hn hex (fun g hp => (disjoint_gate C ht g hp).resolve_right hbad)
  · exact h1 C ht hd ha h7 hn (fun g hp => hex ⟨g,hp⟩)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
