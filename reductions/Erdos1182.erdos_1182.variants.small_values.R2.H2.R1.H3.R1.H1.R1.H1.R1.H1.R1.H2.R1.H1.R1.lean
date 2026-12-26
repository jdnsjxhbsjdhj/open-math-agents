import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Three pairwise independent exterior vertices of attachment size three.
The sorted incidence columns have 38 possibilities when the other eight
vertices are independent. Fifteen types admit the required copy. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem three_columns (l : List Nat) (hl:l.length=8) (hs:l.Pairwise (·≤·))
    (hr:∀ a∈l,a<8) (hw:∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) :
    l∈([[0, 0, 0, 0, 0, 7, 7, 7], [0, 0, 0, 0, 1, 6, 7, 7], [0, 0, 0, 0, 2, 5, 7, 7], [0, 0, 0, 0, 3, 4, 7, 7], [0, 0, 0, 0, 3, 5, 6, 7], [0, 0, 0, 1, 2, 4, 7, 7], [0, 0, 0, 1, 2, 5, 6, 7], [0, 0, 0, 1, 3, 4, 6, 7], [0, 0, 0, 1, 3, 5, 6, 6], [0, 0, 0, 2, 3, 4, 5, 7], [0, 0, 0, 2, 3, 5, 5, 6], [0, 0, 0, 3, 3, 4, 5, 6], [0, 0, 1, 2, 3, 4, 5, 6], [0, 1, 1, 1, 2, 4, 6, 6], [0, 1, 1, 2, 2, 4, 4, 7], [0, 1, 1, 2, 2, 4, 5, 6], [0, 1, 1, 2, 3, 4, 4, 6], [0, 1, 2, 2, 2, 4, 5, 5], [0, 1, 2, 2, 3, 4, 4, 5], [0, 1, 2, 3, 3, 4, 4, 4], [1, 1, 1, 2, 2, 4, 4, 6], [1, 1, 2, 2, 2, 4, 4, 5], [1, 1, 2, 2, 3, 4, 4, 4]]:List (List Nat)) ∨
      ∃ f:Fin 11 ↪ Fin 11, ∀ i j:Fin 11,
        (if (f i).val<8 then (if (f j).val<8 then false else (l[(f i).val]!).testBit ((f j).val-8))
          else if (f j).val<8 then (l[(f j).val]!).testBit ((f i).val-8) else false)=true →
        (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val)=true := by
  let cap (l:List Nat):Bool := (List.range 3).all fun i=>decide ((l.filter (fun a=>a.testBit i)).length≤3)
  let gen : Nat→Nat→List (List Nat) := fun n=>Nat.rec (fun _=>[[]]) (fun _ g lo=>
    ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
      ((g a).map (List.cons a)).filter cap) n
  have gen_complete (l:List Nat) (lo:Nat) (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<8)
      (hw:cap l=true) : l∈gen l.length lo := by
    induction l generalizing lo with
    | nil => simp [gen]
    | cons a l ih =>
      have ha := hr a (by simp)
      have hs' := List.pairwise_cons.mp hs
      have hw' : cap l=true := by
        unfold cap at hw ⊢
        apply List.all_eq_true.mpr
        intro i hi
        have h := List.all_eq_true.mp hw i hi
        simp only [decide_eq_true_eq] at h ⊢
        simp only [List.filter_cons] at h
        split at h <;> simp_all <;> omega
      have hL := ih a hs'.2 (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
      simp only [List.length_cons,gen,List.mem_flatMap,List.mem_filter,List.mem_map]
      exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩
  let bad : List (List Nat) := [[0, 0, 0, 0, 0, 7, 7, 7], [0, 0, 0, 0, 1, 6, 7, 7], [0, 0, 0, 0, 2, 5, 7, 7], [0, 0, 0, 0, 3, 4, 7, 7], [0, 0, 0, 0, 3, 5, 6, 7], [0, 0, 0, 1, 2, 4, 7, 7], [0, 0, 0, 1, 2, 5, 6, 7], [0, 0, 0, 1, 3, 4, 6, 7], [0, 0, 0, 1, 3, 5, 6, 6], [0, 0, 0, 2, 3, 4, 5, 7], [0, 0, 0, 2, 3, 5, 5, 6], [0, 0, 0, 3, 3, 4, 5, 6], [0, 0, 1, 2, 3, 4, 5, 6], [0, 1, 1, 1, 2, 4, 6, 6], [0, 1, 1, 2, 2, 4, 4, 7], [0, 1, 1, 2, 2, 4, 5, 6], [0, 1, 1, 2, 3, 4, 4, 6], [0, 1, 2, 2, 2, 4, 5, 5], [0, 1, 2, 2, 3, 4, 4, 5], [0, 1, 2, 3, 3, 4, 4, 4], [1, 1, 1, 2, 2, 4, 4, 6], [1, 1, 2, 2, 2, 4, 4, 5], [1, 1, 2, 2, 3, 4, 4, 4]]
  let cert : List Nat → Nat := fun l=>
    if l=[0, 0, 0, 1, 1, 6, 6, 7] then 2284981823125 else
    if l=[0, 0, 0, 2, 2, 5, 5, 7] then 2284982871685 else
    if l=[0, 0, 0, 3, 3, 4, 4, 7] then 2293607404675 else
    if l=[0, 0, 1, 1, 1, 6, 6, 6] then 1118629439125 else
    if l=[0, 0, 1, 1, 2, 4, 6, 7] then 1113781150870 else
    if l=[0, 0, 1, 1, 2, 5, 6, 6] then 1132103811970 else
    if l=[0, 0, 1, 1, 3, 4, 6, 6] then 1132371137410 else
    if l=[0, 0, 1, 2, 2, 4, 5, 7] then 1118093943430 else
    if l=[0, 0, 1, 2, 2, 5, 5, 6] then 1117288638085 else
    if l=[0, 0, 1, 2, 3, 4, 4, 7] then 1126181606020 else
    if l=[0, 0, 1, 3, 3, 4, 4, 6] then 1125913171075 else
    if l=[0, 0, 2, 2, 2, 5, 5, 5] then 1118630487685 else
    if l=[0, 0, 2, 2, 3, 4, 5, 5] then 1113782003590 else
    if l=[0, 0, 2, 3, 3, 4, 4, 5] then 1125913171075 else
    if l=[0, 0, 3, 3, 3, 4, 4, 4] then 1130761655170 else
    0
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let adjB (l:List Nat) (i j:Fin 11):Bool :=
    if i.val<8 then (if j.val<8 then false else (l[i.val]!).testBit (j.val-8))
      else if j.val<8 then (l[j.val]!).testBit (i.val-8) else false
  let ok (l:List Nat) : Prop :=
    Function.Injective (decode (cert l)) ∧ ∀ i j:Fin 11,
      adjB l (decode (cert l) i) (decode (cert l) j)=true →
        (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val)=true
  letI (l:List Nat) : Decidable (ok l) := by unfold ok;infer_instance
  have checked : (gen 8 0).all (fun l=>decide ((∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) → l∈bad ∨ ok l))=true := by decide
  have hcap : cap l=true := by
    unfold cap
    apply List.all_eq_true.mpr
    intro i hi
    exact decide_eq_true ((hw ⟨i,List.mem_range.mp hi⟩).le)
  have hm := gen_complete l 0 hs (fun a h=>⟨Nat.zero_le _,hr a h⟩) hcap
  rw [hl] at hm
  have h := (of_decide_eq_true (List.all_eq_true.mp checked l hm)) hw
  rcases h with hb|hg
  · exact Or.inl hb
  · exact Or.inr ⟨⟨decode (cert l),hg.1⟩,hg.2⟩

theorem three_threes_gate (C : SimpleGraph (Fin 21)) (g:Fin 11 ↪ Fin 21)
    (l:List Nat) (hp:l.length=8 ∧ l.Pairwise (·≤·) ∧ (∀ a∈l,a<8) ∧
      (∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) ∧
      (∀ i j:Fin 11,C.Adj (g i) (g j) ↔
        (if i.val<8 then (if j.val<8 then false else (l[i.val]!).testBit (j.val-8))
          else if j.val<8 then (l[j.val]!).testBit (i.val-8) else false)=true)) :
    l∈([[0, 0, 0, 0, 0, 7, 7, 7], [0, 0, 0, 0, 1, 6, 7, 7], [0, 0, 0, 0, 2, 5, 7, 7], [0, 0, 0, 0, 3, 4, 7, 7], [0, 0, 0, 0, 3, 5, 6, 7], [0, 0, 0, 1, 2, 4, 7, 7], [0, 0, 0, 1, 2, 5, 6, 7], [0, 0, 0, 1, 3, 4, 6, 7], [0, 0, 0, 1, 3, 5, 6, 6], [0, 0, 0, 2, 3, 4, 5, 7], [0, 0, 0, 2, 3, 5, 5, 6], [0, 0, 0, 3, 3, 4, 5, 6], [0, 0, 1, 2, 3, 4, 5, 6], [0, 1, 1, 1, 2, 4, 6, 6], [0, 1, 1, 2, 2, 4, 4, 7], [0, 1, 1, 2, 2, 4, 5, 6], [0, 1, 1, 2, 3, 4, 4, 6], [0, 1, 2, 2, 2, 4, 5, 5], [0, 1, 2, 2, 3, 4, 4, 5], [0, 1, 2, 3, 3, 4, 4, 4], [1, 1, 1, 2, 2, 4, 4, 6], [1, 1, 2, 2, 2, 4, 4, 5], [1, 1, 2, 2, 3, 4, 4, 4]]:List (List Nat)) ∨ ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  obtain ⟨hn,hs,hr,hw,he⟩:=hp
  rcases three_columns l hn hs hr hw with hb|⟨f,hf⟩
  · exact Or.inl hb
  · right
    let F : Fin 11 ↪ Fin 21 := f.trans g
    refine ⟨⟨⟨F,?_⟩,F.injective⟩⟩
    intro i j h
    exact ⟨F.injective.ne h.1,fun ha=>Bool.noConfusion (h.2.symm.trans (hf i j ((he _ _).mp ha)))⟩

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤1) →
    (∀ (g:Fin 11 ↪ Fin 21) (l:List Nat), (l.length=8 ∧ l.Pairwise (·≤·) ∧ (∀ a∈l,a<8) ∧
      (∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) ∧
      (∀ i j:Fin 11,C.Adj (g i) (g j) ↔
        (if i.val<8 then (if j.val<8 then false else (l[i.val]!).testBit (j.val-8))
          else if j.val<8 then (l[j.val]!).testBit (i.val-8) else false)=true)) → False) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤1) →
    (∃ (g:Fin 11 ↪ Fin 21) (l:List Nat), l.length=8 ∧ l.Pairwise (·≤·) ∧ (∀ a∈l,a<8) ∧
      (∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) ∧
      (∀ i j:Fin 11,C.Adj (g i) (g j) ↔
        (if i.val<8 then (if j.val<8 then false else (l[i.val]!).testBit (j.val-8))
          else if j.val<8 then (l[j.val]!).testBit (i.val-8) else false)=true)) →
    (∀ (g:Fin 11 ↪ Fin 21) (l:List Nat), (l.length=8 ∧ l.Pairwise (·≤·) ∧ (∀ a∈l,a<8) ∧
      (∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) ∧
      (∀ i j:Fin 11,C.Adj (g i) (g j) ↔
        (if i.val<8 then (if j.val<8 then false else (l[i.val]!).testBit (j.val-8))
          else if j.val<8 then (l[j.val]!).testBit (i.val-8) else false)=true)) → l∈([[0, 0, 0, 0, 0, 7, 7, 7], [0, 0, 0, 0, 1, 6, 7, 7], [0, 0, 0, 0, 2, 5, 7, 7], [0, 0, 0, 0, 3, 4, 7, 7], [0, 0, 0, 0, 3, 5, 6, 7], [0, 0, 0, 1, 2, 4, 7, 7], [0, 0, 0, 1, 2, 5, 6, 7], [0, 0, 0, 1, 3, 4, 6, 7], [0, 0, 0, 1, 3, 5, 6, 6], [0, 0, 0, 2, 3, 4, 5, 7], [0, 0, 0, 2, 3, 5, 5, 6], [0, 0, 0, 3, 3, 4, 5, 6], [0, 0, 1, 2, 3, 4, 5, 6], [0, 1, 1, 1, 2, 4, 6, 6], [0, 1, 1, 2, 2, 4, 4, 7], [0, 1, 1, 2, 2, 4, 5, 6], [0, 1, 1, 2, 3, 4, 4, 6], [0, 1, 2, 2, 2, 4, 5, 5], [0, 1, 2, 2, 3, 4, 4, 5], [0, 1, 2, 3, 3, 4, 4, 4], [1, 1, 1, 2, 2, 4, 4, 6], [1, 1, 2, 2, 2, 4, 4, 5], [1, 1, 2, 2, 3, 4, 4, 4]]:List (List Nat))) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 C ht hd ha he hl
  by_cases hx : ∃ (g:Fin 11 ↪ Fin 21) (l:List Nat), l.length=8 ∧ l.Pairwise (·≤·) ∧ (∀ a∈l,a<8) ∧
      (∀ i:Fin 3,(l.filter (fun a=>a.testBit i.val)).length=3) ∧
      (∀ i j:Fin 11,C.Adj (g i) (g j) ↔
        (if i.val<8 then (if j.val<8 then false else (l[i.val]!).testBit (j.val-8))
          else if j.val<8 then (l[j.val]!).testBit (i.val-8) else false)=true)
  · by_contra hno
    exact hno (h2 C ht hd ha he hl hx (fun g l hp=>(three_threes_gate C g l hp).resolve_right hno))
  · exact h1 C ht hd ha he hl (fun g l hp=>hx ⟨g,l,hp⟩)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
