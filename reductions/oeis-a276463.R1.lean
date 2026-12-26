import OMAStatements.S_oeis_a276463
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a276463_R1
open Finset OMA.S_oeis_a276463
open scoped Classical
noncomputable section

def H1 : Prop :=
  ∀ B : ℕ, ∃ J > B, ∀ C : ℕ, ∃ N : ℕ,
    C < ((range N).filter fun i => B < A276457 i ∧ A276457 i ≤ J).card

def H2 : Prop :=
  let E := fun k N : ℕ =>
    ((range N).filter fun i => A276457 i ≤ k ∧ k < A276457 (i+1)).card
  ∀ k : ℕ, ∃ K : ℕ, ∀ N : ℕ,
    E (k+2) N + K * E k N ≤ (K+1) * E (k+1) N + K

lemma short (p l : List ℕ) (h : l.length < p.length) : cnt p l = 0 := by
  induction l with
  | nil => rw [cnt]
  | cons x t ih =>
    have hn : ¬p.isPrefixOf (x::t) := fun hx =>
      (not_le.mpr h) (List.isPrefixOf_iff_prefix.mp hx).length_le
    rw [cnt, if_neg hn]
    exact ih (by simp only [List.length_cons] at h; omega)

lemma more (p s l : List ℕ) (hp : p ≠ []) :
    cnt p l < cnt p (l ++ (p ++ s)) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    change ∀ t : List ℕ, t.length < l.length → cnt p t < cnt p (t ++ (p ++ s)) at ih
    cases l with
    | nil =>
      cases p with
      | nil => contradiction
      | cons x t =>
        have h := List.isPrefixOf_iff_prefix.mpr (List.prefix_append (x::t) s)
        simp only [List.nil_append,List.cons_append] at h ⊢
        rw [cnt, cnt, if_pos h]
        omega
    | cons x t =>
      rw [List.cons_append,cnt,cnt]
      by_cases h : p.isPrefixOf (x::t)
      · have hl := List.isPrefixOf_iff_prefix.mp h
        have hp' := List.isPrefixOf_iff_prefix.mpr
          (hl.trans (List.prefix_append _ (p++s)))
        rw [List.cons_append] at hp'
        have len := hl.length_le
        simp only [List.length_cons] at len
        rw [if_pos h,if_pos hp',List.drop_append_of_le_length (by omega)]
        exact Nat.add_lt_add_left (ih _ (by simp)) _
      · rw [if_neg h]
        split
        next he =>
          have len : (x::t).length < p.length := by
            by_contra! le
            apply h
            rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
            have eq := List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp he)
            rw [← List.cons_append, List.take_append_of_le_length le] at eq
            exact eq
          rw [short p t (by simp only [List.length_cons] at len; omega)]
          omega
        next => exact ih t (by simp)

lemma size (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms,ih]

lemma step (n : ℕ) :
    A276457 (n+1) = cnt (dig (A276457 n)) ((terms n).dropLast.flatMap dig) := by
  unfold A276457
  rw [terms,List.getD_eq_getElem?_getD,List.getElem?_append_right (size n).le]
  simp [size]

lemma lastTerm (n : ℕ) : terms n = (terms n).dropLast ++ [A276457 n] := by
  cases n with
  | zero => simp [A276457,terms]
  | succ n => rw [step,terms,List.dropLast_concat]; rfl

lemma earlier (i j : ℕ) (h : i < j) :
    ∃ t : List ℕ, (terms j).dropLast = terms i ++ t := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[],by rw [terms,List.dropLast_concat,List.append_nil]⟩
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t ++ [A276457 n],by
      rw [terms,List.dropLast_concat,← List.append_assoc,← ht,← lastTerm]⟩

lemma growing (i j : ℕ) (h : i < j) (e : A276457 i = A276457 j) :
    A276457 (i+1) < A276457 (j+1) := by
  have nz : dig (A276457 i) ≠ [] := by
    unfold dig
    split
    · simp
    next hn => simpa using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr hn
  obtain ⟨t,ht⟩ := earlier i j h
  rw [lastTerm i] at ht
  rw [step,step j,← e,ht]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]
  exact more _ _ _ nz

lemma pairs : Function.Injective (fun i : ℕ => (A276457 i,A276457 (i+1))) := by
  intro i j h
  obtain ⟨he,ht⟩ := Prod.mk.inj h
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((growing i j lt he).ne ht).elim
  · exact eq
  · exact ((growing j i gt he.symm).ne ht.symm).elim

lemma box (J N : ℕ) :
    ((range N).filter fun i => A276457 i ≤ J ∧ A276457 (i+1) ≤ J).card ≤ (J+1)^2 := by
  let R := range (J+1)
  have h : (R ×ˢ R).card = (J+1)^2 := by simp [R,sq]
  rw [← h]
  apply card_le_card_of_injOn _ _ pairs.injOn
  intro i hi
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hi
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx), mem_range.mpr (Nat.lt_succ_of_le hy)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276463.main := by
  intro tails curve m
  cases m with
  | zero => exact ⟨0, by simp [A276457,terms]⟩
  | succ m =>
    by_contra! missing
    let crossing := fun k N : ℕ =>
      (range N).filter fun i => A276457 i ≤ k ∧ k < A276457 (i+1)
    let E := fun k N => (crossing k N).card
    have cap (j : ℕ) (hj : m ≤ j) : ∃ C : ℕ, ∀ N : ℕ,
        E (j+1) N ≤ E j N + C ∧ E j N ≤ E m N + C := by
      induction j,hj using Nat.le_induction with
      | base =>
        refine ⟨0, fun N => ⟨?_, le_rfl⟩⟩
        change (crossing (m+1) N).card ≤ (crossing m N).card
        apply card_le_card
        intro i hi
        obtain ⟨hn,hx,hy⟩ := mem_filter.mp hi
        have := missing i
        exact mem_filter.mpr ⟨hn,by omega,by omega⟩
      | succ k _ ih =>
        obtain ⟨C,hC⟩ := ih
        obtain ⟨K,hK⟩ := curve k
        refine ⟨K*C+K+C+C, fun N => ?_⟩
        obtain ⟨h₁,h₂⟩ := hC N
        have h₃ : E (k+1+1) N + K * E k N ≤ (K+1) * E (k+1) N + K := hK N
        have h₄ := Nat.mul_le_mul_left K h₁
        rw [add_mul,one_mul] at h₃
        rw [mul_add] at h₄
        constructor <;> omega
    obtain ⟨J,hJ,hband⟩ := tails m
    obtain ⟨C,hC⟩ := cap J hJ.le
    obtain ⟨N,hN⟩ := hband (C+(J+1)^2)
    let A := (range N).filter fun i => m < A276457 i ∧ A276457 i ≤ J
    let L := (range N).filter fun i => A276457 i ≤ J ∧ A276457 (i+1) ≤ J
    have dis : Disjoint A (crossing m N) := by
      apply disjoint_left.mpr
      intro i hi he
      exact (not_le.mpr (mem_filter.mp hi).2.1) (mem_filter.mp he).2.1
    have incl : A ∪ crossing m N ⊆ crossing J N ∪ L := by
      intro i hi
      have src : i ∈ range N ∧ A276457 i ≤ J := by
        rcases mem_union.mp hi with h|h
        · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
        · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1.trans hJ.le⟩
      rcases le_or_gt (A276457 (i+1)) J with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨src.1,src.2,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨src.1,src.2,h⟩)
    have rel : A.card + E m N ≤ E J N + (J+1)^2 := by
      change A.card + (crossing m N).card ≤ _
      rw [← card_union_of_disjoint dis]
      exact (card_le_card incl).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (box J N) _))
    change C+(J+1)^2 < A.card at hN
    have := (hC N).2
    omega

end
end OMA.R_oeis_a276463_R1
