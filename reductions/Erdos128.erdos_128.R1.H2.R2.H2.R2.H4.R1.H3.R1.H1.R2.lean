import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H1.R2 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H1
-- Credit: @erubboli

/-!
A necessary local condition at a minimum-edge half of a counterexample.
Write S for the half, T for its complement, d(v) for degree into S and
c(A,B) for the number of ordered adjacencies from A to B. For independent
A ⊆ S and B ⊆ T, not necessarily of equal size, we prove

  |B| ∑_{a∈A} d(a) + min(|A|,|B|) c(A,B) ≤ |A| ∑_{b∈B} d(b).

This uses an optimal equal-size subexchange, rather than individual swaps.
In particular every crossing edge strictly increases d. The threshold
t = max_{a∈S} d(a) satisfies 2n/25 < t < 17n/100. The remaining two
structural cases split at n/8 and are not claimed here.
The induced-edge and total-edge identities come from @bigdegenenergy,
https://github.com/lefttosolve2/open-math-agents/pull/260573.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R2

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard
  two_mul_edgeSet_ncard ncard_neighborSet_eq_card_filter)

variable {V : Type} [DecidableEq V]

lemma cheapest (f : V → ℕ) (k : ℕ) (A : Finset V) (h : k ≤ #A) :
    ∃ U ⊆ A, #U = k ∧ #A * (∑ x ∈ U, f x) ≤ k * ∑ x ∈ A, f x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_or_lt_of_le h with he|hlt
    · exact ⟨A,Subset.rfl,he.symm,by rw [he]⟩
    obtain ⟨v,hv,hmax⟩ := exists_max_image A f (card_pos.mp (by omega))
    have hcard := card_erase_of_mem hv
    obtain ⟨U,hu,hk,hle⟩ := ih _ (erase_ssubset hv) (by omega)
    refine ⟨U,hu.trans (erase_subset _ _),hk,?_⟩
    have hb : ∑ x ∈ U, f x ≤ k*f v := by
      simpa [hk] using sum_le_sum (s := U) (fun x hx => hmax x (mem_erase.mp (hu hx)).2)
    rw [show #A = #(A.erase v)+1 by omega, add_mul, one_mul,← sum_erase_add A f hv,mul_add]
    exact Nat.add_le_add hle hb

lemma dearest (f : V → ℕ) (k : ℕ) (A : Finset V) (h : k ≤ #A) :
    ∃ U ⊆ A, #U = k ∧ k * (∑ x ∈ A, f x) ≤ #A * ∑ x ∈ U, f x := by
  obtain ⟨W,hw,hc,he⟩ := cheapest f (#A-k) A (by omega)
  have hh := card_sdiff_add_card_eq_card hw
  refine ⟨A \ W,sdiff_subset,by omega,?_⟩
  rw [Nat.sub_mul] at he
  have ht := Nat.mul_le_mul_right (∑ x ∈ A, f x) h
  have hs := congrArg (fun z => #A*z) (sum_sdiff (f := f) hw)
  rw [mul_add] at hs
  omega

section Exchange

variable (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V → Finset V → ℕ)
    (hc : ∀ A B, c A B = ∑ u ∈ A, #(B.filter (G.Adj u)))

include hc

omit [DecidableEq V] in
lemma flip (A B : Finset V) : c A B = c B A := by
  rw [hc,hc]
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm]

lemma add_left {A B : Finset V} (hd : Disjoint A B) (S : Finset V) :
    c (A ∪ B) S = c A S + c B S := by rw [hc,hc,hc,sum_union hd]

lemma add_right {A B : Finset V} (hd : Disjoint A B) (S : Finset V) :
    c S (A ∪ B) = c S A + c S B := by
  rw [flip G c hc,add_left G c hc hd,flip G c hc A,flip G c hc B]

lemma block {A B : Finset V} (hd : Disjoint A B) :
    c (A ∪ B) (A ∪ B) = c A A + c B B + 2*c A B := by
  rw [add_left G c hc hd,add_right G c hc hd,add_right G c hc hd,flip G c hc B A]
  omega

omit [DecidableEq V] in
lemma independent {A : Finset V} (h : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) : c A A = 0 := by
  rw [hc]
  refine sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro v hv
  exact h u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2

lemma swap {S T : Finset V} (st : Disjoint S T)
    (opt : ∀ U : Finset V, #U = #S → c S S ≤ c U U)
    (A B : Finset V) (ha : A ⊆ S) (hb : B ⊆ T)
    (ia : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (ib : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (same : #A = #B) : c A S + c B A ≤ c B S := by
  let R := S \ A
  have ra : Disjoint R A := sdiff_disjoint
  have rb : Disjoint R B := st.mono sdiff_subset hb
  have split : R ∪ A = S := sdiff_union_of_subset ha
  have eq : #R + #A = #S := card_sdiff_add_card_eq_card ha
  have h := opt (R ∪ B) (by rw [card_union_of_disjoint rb]; omega)
  rw [block G c hc rb,independent G c hc ib] at h
  have h' := block G c hc ra
  rw [split,independent G c hc ia] at h'
  have aa := add_right G c hc ra A
  have ba := add_right G c hc ra B
  rw [split,independent G c hc ia,flip G c hc A R] at aa
  rw [split,flip G c hc B R] at ba
  omega

lemma exchange {S T : Finset V} (st : Disjoint S T)
    (opt : ∀ U : Finset V, #U = #S → c S S ≤ c U U)
    (A B : Finset V) (ha : A ⊆ S) (hb : B ⊆ T)
    (ia : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (ib : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    #B * c A S + min #A #B * c A B ≤ #A * c B S := by
  rw [flip G c hc A B]
  rcases le_total #A #B with hab|hba
  · obtain ⟨U,hu,he,hle⟩ := cheapest (fun x => #((S \ A).filter (G.Adj x))) #A B hab
    have h := swap G c hc st opt A U ha (hu.trans hb) ia
      (fun u h v k => ib u (hu h) v (hu k)) he.symm
    rw [← hc,← hc] at hle
    have split (W : Finset V) : c W S = c W (S \ A) + c W A := by
      have h := add_right G c hc (show Disjoint (S \ A) A from sdiff_disjoint) W
      rwa [sdiff_union_of_subset ha] at h
    rw [split U] at h
    rw [min_eq_left hab,split B,mul_add]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_left _ (by omega : c A S ≤ c U (S \ A))).trans hle) _
  · obtain ⟨U,hu,he,hle⟩ := dearest (fun x => #(S.filter (G.Adj x)) + #(B.filter (G.Adj x))) #B A hba
    have h := swap G c hc st opt U B (hu.trans ha) hb
      (fun u h v k => ia u (hu h) v (hu k)) ib he
    rw [sum_add_distrib,sum_add_distrib,← hc,← hc,← hc,← hc] at hle
    rw [flip G c hc B U] at h
    rw [min_eq_right hba,flip G c hc B A,← mul_add]
    exact hle.trans (Nat.mul_le_mul_left _ h)

end Exchange

lemma threshold {n e s t d i j c : ℕ} (hn : 12 ≤ n) (he : 8*e ≤ n^2)
    (hsize : s=n/2) (hcomp : t+s=n) (hpart : 2*e=i+j+2*c)
    (hi : n^2 < 25*i) (hj : n^2 < 25*j) (hupper : i ≤ s*d) (hlower : t*d ≤ c) :
    2*n < 25*d ∧ 100*d < 17*n := by
  have hs : 2*s ≤ n := by omega
  have ht : n ≤ 2*t := by omega
  have hpos : 0 < n := by omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := n)
    nlinarith only [hi,hupper,Nat.mul_le_mul_right d hs]
  · apply Nat.lt_of_mul_lt_mul_left (a := n)
    nlinarith only [hi,hj,he,hpart,hlower,Nat.mul_le_mul_right d ht]

/-- The low internal-degree threshold. -/
def H1 : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (S T : Finset W) (t : ℕ),
    let n := Fintype.card W
    let e := G.edgeSet.ncard
    let c (A B : Finset W) := ∑ u ∈ A, #(B.filter (G.Adj u))
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    (∀ I : Set W, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ u v, ¬ G.Adj u v → 2*(G.neighborSet u ∪ G.neighborSet v).ncard < n) →
    (∀ v, 87*n < 500*(G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → n ≤ 2*((G.neighborSet u).ncard+(G.neighborSet v).ncard) ∧
      100*((G.neighborSet u).ncard+(G.neighborSet v).ncard) < 71*n) →
    Disjoint S T → S ∪ T = univ → #S = n/2 → n^2 < 25*c S S → n^2 < 25*c T T →
    2*n < 25*t → 100*t < 17*n → 8*t ≤ n →
    (∀ v ∈ S, #(S.filter (G.Adj v)) ≤ t) → (∀ v ∈ T, t ≤ #(S.filter (G.Adj v))) →
    (∀ A B : Finset W, A ⊆ S → B ⊆ T →
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
      #B * c A S + min #A #B * c A B ≤ #A * c B S) →
    ∃ U : Set W, 2*U.ncard+1 ≥ n ∧ 50*(G.induce U).edgeSet.ncard ≤ n^2

/-- The high internal-degree threshold. -/
def H2 : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (S T : Finset W) (t : ℕ),
    let n := Fintype.card W
    let e := G.edgeSet.ncard
    let c (A B : Finset W) := ∑ u ∈ A, #(B.filter (G.Adj u))
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    (∀ I : Set W, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ u v, ¬ G.Adj u v → 2*(G.neighborSet u ∪ G.neighborSet v).ncard < n) →
    (∀ v, 87*n < 500*(G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → n ≤ 2*((G.neighborSet u).ncard+(G.neighborSet v).ncard) ∧
      100*((G.neighborSet u).ncard+(G.neighborSet v).ncard) < 71*n) →
    Disjoint S T → S ∪ T = univ → #S = n/2 → n^2 < 25*c S S → n^2 < 25*c T T →
    2*n < 25*t → 100*t < 17*n → n < 8*t →
    (∀ v ∈ S, #(S.filter (G.Adj v)) ≤ t) → (∀ v ∈ T, t ≤ #(S.filter (G.Adj v))) →
    (∀ A B : Finset W, A ⊆ S → B ⊆ T →
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
      #B * c A S + min #A #B * c A B ≤ #A * c B S) →
    ∃ U : Set W, 2*U.ncard+1 ≥ n ∧ 50*(G.induce U).edgeSet.ncard ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1.H1 := by
  classical
  intro h₁ h₂ V fv G n e tf hn hlo hhi _ _ alpha _ pair _ _ _ mind _ edges _ _ _
  by_contra hno
  let c (A B : Finset V) := ∑ u ∈ A, #(B.filter (G.Adj u))
  have hc (A B : Finset V) : c A B = ∑ u ∈ A, #(B.filter (G.Adj u)) := rfl
  have hi (A : Finset V) : 2 * (G.induce (A : Set V)).edgeSet.ncard = c A A :=
    two_mul_induce_edgeSet_ncard G A
  have dense (A : Finset V) (hA : n ≤ 2*#A+1) : n^2 < 25*c A A := by
    rw [← hi]
    by_contra! ht
    exact hno ⟨(A : Set V),by rwa [Set.ncard_coe_finset],by omega⟩
  have ok : (univ.powersetCard (n/2) : Finset (Finset V)).Nonempty := by
    apply powersetCard_nonempty.mpr
    rw [card_univ]
    exact Nat.div_le_self _ _
  obtain ⟨S,hs,hmin⟩ := exists_min_image _ (fun A => c A A) ok
  have sz := (mem_powersetCard.mp hs).2
  have opt (U : Finset V) (hu : #U = #S) : c S S ≤ c U U :=
    hmin U (mem_powersetCard.mpr ⟨subset_univ _,hu.trans sz⟩)
  let T := univ \ S
  have dis : Disjoint S T := disjoint_sdiff
  have both : S ∪ T = univ := union_sdiff_of_subset (subset_univ _)
  have sz' : #T + #S = n := by
    rw [add_comm,← card_union_of_disjoint dis,both,card_univ]
  have cut : 2*e = c S S + c T T + 2*c S T := by
    have h := block G c hc dis
    rw [both] at h
    have hU : 2*e = c univ univ := by
      rw [hc]
      exact (two_mul_edgeSet_ncard G).trans (sum_congr rfl fun v _ => ncard_neighborSet_eq_card_filter G v)
    exact hU.trans h
  have hS := dense S (by omega)
  have hT := dense T (by omega)
  obtain ⟨u,hu,hupper⟩ := exists_max_image S (fun v => #(S.filter (G.Adj v)))
    (card_pos.mp (by omega))
  let t := #(S.filter (G.Adj u))
  have exch := exchange G c hc dis opt
  have lower (v : V) (hv : v ∈ T) : t ≤ #(S.filter (G.Adj v)) := by
    have sing (w : V) : ∀ x ∈ ({w} : Finset V), ∀ y ∈ ({w} : Finset V), ¬G.Adj x y := by
      simp
    have h := exch {u} {v} (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv) (sing u) (sing v)
    simp only [card_singleton,min_self,one_mul,hc,sum_singleton] at h
    exact (Nat.le_add_right _ _).trans h
  have hmax : c S S ≤ #S*t := by
    simpa [c,t] using sum_le_sum (s := S) (fun v hv => hupper v hv)
  have hmin' : #T*t ≤ c S T := by
    rw [flip G c hc S T]
    simpa [c] using sum_le_sum (s := T) (fun v hv => lower v hv)
  obtain ⟨ht1,ht2⟩ := threshold hn hhi sz sz' cut hS hT hmax hmin'
  rcases le_or_gt (8*t) n with h|h
  · exact hno (h₁ V G S T t tf hn hlo hhi alpha pair mind edges dis both sz hS hT
      ht1 ht2 h hupper lower exch)
  · exact hno (h₂ V G S T t tf hn hlo hhi alpha pair mind edges dis both sz hS hT
      ht1 ht2 h hupper lower exch)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R2
