import OMAReductions.R_Erdos564_erdos_564_R1_H2_R1_H2_R1

open Finset

namespace TripleBound

def Mono {V : Type} (g : Finset V → Bool) (r : ℕ) (c : Bool) (S : Finset V) :=
  ∀ e ⊆ S, e.card = r → g e = c

theorem extend {V : Type} [DecidableEq V] {g : Finset V → Bool} {r : ℕ}
    {c : Bool} {T S : Finset V} {x : V}
    (link : Mono (fun e => g (insert x e)) r c T)
    (sub : S ⊆ T) (old : Mono g (r+1) c S) :
    Mono g (r+1) c (insert x S) := by
  intro e he ec
  by_cases h : x ∈ e
  · have hs : e.erase x ⊆ S := by
      intro y hy
      obtain ⟨ne, mem⟩ := mem_erase.mp hy
      exact (mem_insert.mp (he mem)).resolve_left ne
    simpa only [insert_erase h] using link _ (hs.trans sub)
      (by rw [card_erase_of_mem h, ec, Nat.add_sub_cancel])
  · apply old e _ ec
    intro y hy
    exact (mem_insert.mp (he hy)).resolve_left (by rintro rfl; exact h hy)

def Bound (r a b : ℕ) : Prop :=
  ∃ m : ℕ, ∀ {V : Type} [DecidableEq V] (g : Finset V → Bool) (U : Finset V),
    m ≤ U.card → ∃ S ⊆ U, ∃ c : Bool, S.card = (if c then a else b) ∧ Mono g r c S

theorem ram (r a b : ℕ) : Bound r a b := by
  induction r generalizing a b with
  | zero =>
    refine ⟨max a b, ?_⟩
    intro V inst g U hu
    obtain ⟨S,hs,sc⟩ := exists_subset_card_eq
      (show (if g ∅ then a else b) ≤ U.card from
        le_trans (by split <;> simp) hu)
    refine ⟨S,hs,g ∅,sc,?_⟩
    intro e _ ec
    rw [card_eq_zero.mp ec]
  | succ r lower =>
    induction a generalizing b with
    | zero =>
      refine ⟨0, ?_⟩
      intro V inst g U _
      exact ⟨∅,empty_subset _,true,rfl,by intro e he; simp [subset_empty.mp he]⟩
    | succ a left =>
      induction b with
      | zero =>
        refine ⟨0, ?_⟩
        intro V inst g U _
        exact ⟨∅,empty_subset _,false,rfl,by intro e he; simp [subset_empty.mp he]⟩
      | succ b right =>
        obtain ⟨p,hp⟩ := left (b+1)
        obtain ⟨q,hq⟩ := right
        obtain ⟨m,hm⟩ := lower p q
        refine ⟨m+1, ?_⟩
        intro V inst g U hu
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
        obtain ⟨T,ht,c,tc,link⟩ := hm (fun e => g (insert x e)) (U.erase x)
          (by rw [card_erase_of_mem hx]; omega)
        have tu := ht.trans (erase_subset x U)
        have miss : x ∉ T := fun h => notMem_erase x U (ht h)
        cases c
        · obtain ⟨S,hs,d,sc,old⟩ := hq g T (le_of_eq tc.symm)
          cases d
          · exact ⟨insert x S,insert_subset hx (hs.trans tu),false,
              (card_insert_of_notMem (fun h => miss (hs h))).trans (congrArg Nat.succ sc),
              extend link hs old⟩
          · exact ⟨S,hs.trans tu,true,sc,old⟩
        · obtain ⟨S,hs,d,sc,old⟩ := hp g T (le_of_eq tc.symm)
          cases d
          · exact ⟨S,hs.trans tu,false,sc,old⟩
          · exact ⟨insert x S,insert_subset hx (hs.trans tu),true,
              (card_insert_of_notMem (fun h => miss (hs h))).trans (congrArg Nat.succ sc),
              extend link hs old⟩

end TripleBound

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1.H1 := by
  intro n
  obtain ⟨m,hm⟩ := TripleBound.ram 3 n n
  refine ⟨m, ?_⟩
  intro g
  obtain ⟨S,_,c,sc,h⟩ := hm g univ (by simp)
  exact ⟨S,by simpa using sc,c,h⟩
