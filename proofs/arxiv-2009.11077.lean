-- Credit: @GusEllerm
import OMAStatements.S_arxiv_2009_11077
import Mathlib

noncomputable section


namespace OMA.Arxiv2009.CSSS
open OMA.S_arxiv_2009_11077
def eulerIndep {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  open scoped Classical in
  ∑ s : Finset (Fin n),if G.IsIndepSet (s : Set (Fin n)) then (-1 : ℤ) ^ s.card else 0
section Core
open Finset
abbrev czd {W : Type} (G : SimpleGraph W) (A : Finset W) : Prop :=
  G.IsIndepSet (A : Set W)
def HasForbiddenCycle' {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ k : ℕ,0 < k /\ ∃ v : Fin (3 * k) ↪ W,∀ i j,
    G.Adj (v i) (v j) ↔ (i.val + 1) % (3 * k) = j.val \/ (j.val + 1) % (3 * k) = i.val
lemma czf {W : Type} (G : SimpleGraph W) (S : Set W)
    (h : HasForbiddenCycle' (G.induce S)) : HasForbiddenCycle' G :=
  let ⟨k,hk,v,hv⟩ := h;⟨k,hk,v.trans (Function.Embedding.subtype S),hv⟩
structure Counter {V : Type} (G : SimpleGraph V) where
  sign : ℤ
  sign_eq : sign = 1 \/ sign = -1
def Counter.neg {V : Type} {G : SimpleGraph V} (g : Counter G) : Counter G :=
  ⟨-g.sign,by rcases g.sign_eq with h | h <;> simp [h]⟩
lemma Counter.abs_sign {V : Type} {G : SimpleGraph V} (g : Counter G) : |g.sign| = 1 := by rcases g.sign_eq with h | h <;> simp [h]
lemma Counter.sign_ne_zero {V : Type} {G : SimpleGraph V} (g : Counter G) : g.sign ≠ 0 := by rcases g.sign_eq with h | h <;> simp [h]
lemma cz3 {α : Type*} [DecidableEq α] {Z A B : Finset α}
    (h : Z ⊆ A ∪ B) : Z = (Z ∩ A) ∪ (Z ∩ B) := by ext x;grind
lemma cz4 {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ Z ∈ s.powerset,(-1 : ℤ) ^ #Z = if s = ∅ then 1 else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha _ =>
    rw [powerset_insert,sum_union (by rw [disjoint_left];intro x hx hxi;rcases mem_image.mp hxi with ⟨y,_,rfl⟩;grind)]
    rw [sum_image (λ x hx y hy h => by
      simpa [erase_insert (show a ∉ x by grind),erase_insert (show a ∉ y by grind)] using congrArg (·.erase a) h)]
    have hc : ∀ x ∈ t.powerset,(-1 : ℤ) ^ #(insert a x) = -((-1 : ℤ) ^ #x) := λ x hx => by
      rw [card_insert_of_notMem (by grind),pow_succ];ring
    rw [sum_congr rfl hc,sum_neg_distrib];simp [insert_ne_empty]
lemma cz9 {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty)
    (f : Finset α -> ℤ) (c : ℤ) (hf : f s = 0) (ho : ∀ Z ⊆ s,Z ≠ s -> f Z = c) :
    ∑ Z ∈ s.powerset,(-1 : ℤ) ^ #Z * f Z = -((-1 : ℤ) ^ #s * c) := by
  have h1 := cz4 s;rw [if_neg hs.ne_empty,← add_sum_erase _ _ (mem_powerset_self s)] at h1;rw [← add_sum_erase _ _ (mem_powerset_self s),hf,mul_zero,zero_add]
  have h2 : ∑ Z ∈ s.powerset.erase s,(-1 : ℤ) ^ #Z * f Z = (∑ Z ∈ s.powerset.erase s,(-1 : ℤ) ^ #Z) * c := by rw [sum_mul];exact sum_congr rfl λ Z hZ => by rw [ho Z (mem_powerset.mp (mem_of_mem_erase hZ)) (ne_of_mem_erase hZ)]
  rw [h2];have h3 : ∑ Z ∈ s.powerset.erase s,(-1 : ℤ) ^ #Z = -((-1 : ℤ) ^ #s) := by linarith
  rw [h3];ring
lemma czk {α β : Type*} {P : Finset α} {Q : Finset β} {E : α -> β -> Prop}
    (hP : ∀ p ∈ P,∃ p' ∈ P,∃ q' ∈ Q,p' ≠ p /\ E p' q')
    (hQ : ∀ q ∈ Q,∃ p' ∈ P,∃ q' ∈ Q,q' ≠ q /\ E p' q') (hPne : P.Nonempty) :
    ∃ p1 ∈ P,∃ p2 ∈ P,∃ q1 ∈ Q,∃ q2 ∈ Q,p1 ≠ p2 /\ q1 ≠ q2 /\ E p1 q1 /\ E p2 q2 := by
  rcases hPne with ⟨p0,hp0⟩;rcases hP p0 hp0 with ⟨p1,hp1,q1,hq1,_,hE1⟩;rcases hP p1 hp1 with ⟨p2,hp2,q2,hq2,hp21,hE2⟩
  by_cases hq21 : q2 = q1
  . rcases hQ q1 hq1 with ⟨p3,hp3,q3,hq3,hq31,hE3⟩
    by_cases hp31 : p3 = p1
    . exact ⟨p2,hp2,p3,hp3,q1,hq1,q3,hq3,hp31 ▸ hp21,hq31.symm,hq21 ▸ hE2,hE3⟩
    . exact ⟨p1,hp1,p3,hp3,q1,hq1,q3,hq3,Ne.symm hp31,hq31.symm,hE1,hE3⟩
  . exact ⟨p1,hp1,p2,hp2,q1,hq1,q2,hq2,hp21.symm,Ne.symm hq21,hE1,hE2⟩
lemma czw {m : ℕ} (hm : 0 < m) (f : Fin m -> Fin 3)
    (hstep : ∀ i j : Fin m,(i.val + 1) % m = j.val -> f j = f i + 1) : 3 ∣ m := by
  have hval : ∀ r,(hr : r < m) -> (f ⟨r,hr⟩).val = ((f ⟨0,hm⟩).val + r) % 3 := by
    intro r;induction r with
    | zero => intro _;rw [add_zero,Nat.mod_eq_of_lt (f _).isLt]
    | succ r ih =>
      intro hr
      have h1 : (f ⟨r + 1,hr⟩).val = ((f ⟨r,by omega⟩).val + 1) % 3 := by rw [hstep ⟨r,by omega⟩ ⟨r + 1,hr⟩ (Nat.mod_eq_of_lt hr),Fin.val_add];rfl
      rw [h1,ih (by omega),Nat.add_mod,Nat.mod_mod,← Nat.add_mod,Nat.add_assoc]
  have hw : (f ⟨0,hm⟩).val = ((f ⟨m - 1,by omega⟩).val + 1) % 3 := by rw [hstep ⟨m - 1,by omega⟩ ⟨0,hm⟩ (by rw [show m - 1 + 1 = m by omega,Nat.mod_self]),Fin.val_add];rfl
  rw [hval (m - 1) (by omega),Nat.add_mod,Nat.mod_mod,← Nat.add_mod,
    show (f ⟨0,hm⟩).val + (m - 1) + 1 = (f ⟨0,hm⟩).val + m by omega] at hw
  have := (f ⟨0,hm⟩).isLt;exact Nat.dvd_of_mod_eq_zero (by omega)
def IsPart {α : Type*} [DecidableEq α] (D : Finset α) (P ℋ : Finset (Finset α)) : Prop :=
  (∀ p ∈ P,p.Nonempty /\ p ⊆ D) /\ (∀ u ∈ D,∃ p ∈ P,u ∈ p) ∧
  (∀ p ∈ P,∀ q ∈ P,p ≠ q -> Disjoint p q) ∧
  (∀ u ∈ D,∀ v ∈ D,u ≠ v -> ((∃ p ∈ P,u ∈ p /\ v ∈ p) ↔ ¬ ∃ B ∈ ℋ,u ∈ B /\ v ∈ B))
lemma IsPart.exists_mem_of_diff {α : Type*} [DecidableEq α] {D : Finset α}
    {P ℋ : Finset (Finset α)} (hP : IsPart D P ℋ) {p1 p2 : Finset α} {x1 x2 : α}
    (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (h12 : p1 ≠ p2) (hx1 : x1 ∈ p1) (hx2 : x2 ∈ p2) :
    ∃ B ∈ ℋ,x1 ∈ B /\ x2 ∈ B := by
  have hx12 : x1 ≠ x2 := λ e => by have := hP.2.2.1 p1 hp1 p2 hp2 h12;grind [= disjoint_left,= mem_compl]
  by_contra hno;rcases (hP.2.2.2 x1 ((hP.1 p1 hp1).2 hx1) x2 ((hP.1 p2 hp2).2 hx2) hx12).mpr hno with ⟨p,hp,h1,h2⟩;have e1 : p = p1 := by by_contra h;have := hP.2.2.1 p hp p1 hp1 h;grind [= disjoint_left,= mem_compl]
  have e2 : p = p2 := by by_contra h;have := hP.2.2.1 p hp p2 hp2 h;grind [= disjoint_left,= mem_compl]
  exact h12 (e1.symm.trans e2)
variable {V : Type} [Fintype V] [DecidableEq V]
def cz0 (G : SimpleGraph V) (X Y : Finset V) : ℤ :=
  open scoped Classical in
  ∑ A : Finset V,if czd G A /\ X ⊆ A /\ Disjoint A Y then (-1 : ℤ) ^ #A else 0
lemma czg {n : ℕ} (G : SimpleGraph (Fin n)) :
    cz0 G ∅ ∅ = eulerIndep G := by classical simp [cz0,eulerIndep]
section CounterOps
variable {G : SimpleGraph V}
def Counter.eval (g : Counter G) (X Y : Finset V) : ℤ := g.sign * cz0 G X Y
def Counter.val (g : Counter G) (X : Finset V) : ℤ := g.eval X ∅
lemma Counter.eval_neg (g : Counter G) (X Y : Finset V) : g.neg.eval X Y = -g.eval X Y := by simp [Counter.eval,Counter.neg]
lemma Counter.val_neg (g : Counter G) (X : Finset V) : g.neg.val X = -g.val X := g.eval_neg X ∅
lemma Counter.abs_eval_eq (g : Counter G) (X Y : Finset V) : |g.eval X Y| = |cz0 G X Y| := by rw [Counter.eval,abs_mul,g.abs_sign,one_mul]
def Counter.IsGood (g : Counter G) : Prop :=
  (∀ X Y : Finset V,Disjoint X Y -> (X ∪ Y).Nonempty -> |g.eval X Y| <= 1) ∧
  (∀ X Y : Finset V,Disjoint X Y -> (X ∪ Y).Nonempty →
    ∀ u v : V,u ∉ X ∪ Y -> v ∉ X ∪ Y -> |g.eval (insert u X) Y - g.eval (insert v X) Y| <= 1)
lemma Counter.IsGood.neg {g : Counter G} (hg : g.IsGood) : g.neg.IsGood :=
  ⟨λ X Y hd hne => by rw [Counter.eval_neg,abs_neg];exact hg.1 X Y hd hne,
   λ X Y hd hne u v hu hv => by
     rw [Counter.eval_neg,Counter.eval_neg,show -g.eval (insert u X) Y - -g.eval (insert v X) Y =
       -(g.eval (insert u X) Y - g.eval (insert v X) Y) by ring,abs_neg];exact hg.2 X Y hd hne u v hu hv⟩
lemma Counter.IsGood.abs_val_le_one {g : Counter G} (hg : g.IsGood) {X : Finset V} (hX : X.Nonempty) :
    |g.val X| <= 1 := hg.1 X ∅ (disjoint_empty_right X) (by simpa using hX)
lemma cz2 {X Y : Finset V} (hX : ¬ czd G X) : cz0 G X Y = 0 := by classical exact sum_eq_zero λ A _ => if_neg λ ⟨hA,hXA,_⟩ => hX (hA.mono (by exact_mod_cast hXA))
lemma Counter.eval_eq_zero_of_not_indep (g : Counter G) {X Y : Finset V} (hX : ¬ czd G X) : g.eval X Y = 0 := by rw [Counter.eval,cz2 hX,mul_zero]
lemma Counter.eval_eq_zero_of_adj (g : Counter G) {X Y : Finset V} {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) : g.eval X Y = 0 :=
  g.eval_eq_zero_of_not_indep λ hI => hI hu hv hadj.ne hadj
lemma Counter.val_eq_zero_of_adj (g : Counter G) {X : Finset V} {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) : g.val X = 0 := g.eval_eq_zero_of_adj hu hv hadj
lemma czr (G : SimpleGraph V) : cz0 G ∅ univ = 1 := by
  classical
  unfold cz0;rw [sum_eq_single ∅]
  . simp [czd,SimpleGraph.IsIndepSet]
  . intro A _ hA;rw [if_neg];rintro ⟨_,_,hd⟩;exact hA (by ext x;grind [= disjoint_left,= mem_compl])
  . intro h;exact absurd (mem_univ ∅) h
lemma Counter.eval_empty_univ_ne_zero (g : Counter G) : g.eval ∅ univ ≠ 0 := by rw [Counter.eval,czr,mul_one];exact g.sign_ne_zero
lemma Counter.eval_incexc (g : Counter G) {X Y Y' : Finset V} (_hXY : Disjoint X Y) (hY' : Y' ⊆ Y) :
    g.eval X Y = ∑ Z ∈ (Y \ Y').powerset,(-1 : ℤ) ^ #Z * g.eval (X ∪ Z) Y' := by
  classical
  simp only [Counter.eval]
  rw [show (∑ Z ∈ (Y \ Y').powerset,(-1 : ℤ) ^ #Z * (g.sign * cz0 G (X ∪ Z) Y')) =
      g.sign * ∑ Z ∈ (Y \ Y').powerset,(-1 : ℤ) ^ #Z * cz0 G (X ∪ Z) Y' by
        rw [mul_sum];exact sum_congr rfl λ _ _ => by ring]
  congr 1;unfold cz0;simp_rw [mul_sum];rw [sum_comm]
  refine sum_congr rfl λ A _ => ?_
  by_cases hA : czd G A /\ X ⊆ A /\ Disjoint A Y'
  . rcases hA with ⟨hI,hXA,hAY'⟩
    have hfilt : (Y \ Y').powerset.filter (λ Z => czd G A /\ X ∪ Z ⊆ A /\ Disjoint A Y') = (A ∩ (Y \ Y')).powerset := by ext Z;simp only [mem_filter,mem_powerset,union_subset_iff,subset_inter_iff,hI,hXA,hAY',true_and,and_true];tauto
    have hterm : ∑ Z ∈ (Y \ Y').powerset,(-1 : ℤ) ^ #Z *
        (if czd G A /\ X ∪ Z ⊆ A /\ Disjoint A Y' then (-1 : ℤ) ^ #A else 0) =
        (-1 : ℤ) ^ #A * ∑ Z ∈ (A ∩ (Y \ Y')).powerset,(-1 : ℤ) ^ #Z := by
      calc _ = ∑ Z ∈ (Y \ Y').powerset,if czd G A /\ X ∪ Z ⊆ A /\ Disjoint A Y' then (-1 : ℤ) ^ #A * (-1 : ℤ) ^ #Z else 0 :=
            sum_congr rfl λ _ _ => by split_ifs <;> ring
        _ = _ := by rw [← sum_filter,hfilt,← mul_sum]
    rw [hterm,cz4]
    have hiff : A ∩ (Y \ Y') = ∅ ↔ Disjoint A Y := by rw [disjoint_iff_inter_eq_empty,Finset.ext_iff,Finset.ext_iff];grind [= disjoint_left,= mem_compl]
    by_cases hAY : Disjoint A Y
    . rw [if_pos ⟨hI,hXA,hAY⟩,if_pos (hiff.mpr hAY),mul_one]
    . rw [if_neg (by tauto),if_neg (by rwa [hiff]),mul_zero]
  . rw [if_neg λ ⟨hI,hXA,hAY⟩ => hA ⟨hI,hXA,by grind⟩]
    symm;exact sum_eq_zero λ Z _ => by rw [if_neg λ ⟨hI,hXZ,hAY'⟩ => hA ⟨hI,by grind,hAY'⟩,mul_zero]
lemma Counter.eval_incexc_empty (g : Counter G) {X Y : Finset V} (hXY : Disjoint X Y) :
    g.eval X Y = ∑ Z ∈ Y.powerset,(-1 : ℤ) ^ #Z * g.val (X ∪ Z) := by
  simpa [Counter.val] using g.eval_incexc hXY (empty_subset Y)
lemma Counter.eval_zerosum (g : Counter G) {X Y : Finset V} (hXY : Disjoint X Y) (hY : Y.Nonempty) (ℓ : ℤ) :
    g.eval X Y = ∑ Z ∈ Y.powerset,(-1 : ℤ) ^ #Z * (g.val (X ∪ Z) - ℓ) := by
  rw [g.eval_incexc_empty hXY]
  have h0 : ∑ Z ∈ Y.powerset,(-1 : ℤ) ^ #Z * ℓ = 0 := by rw [← sum_mul,cz4,if_neg hY.ne_empty,zero_mul]
  rw [← sub_zero (∑ Z ∈ Y.powerset,_),← h0,← sum_sub_distrib];exact sum_congr rfl λ _ _ => by ring
lemma Counter.eval_eq_single_term (g : Counter G) {X Y Z0 : Finset V}
    (hXY : Disjoint X Y) (hZ0 : Z0 ⊆ Y) (hother : ∀ Z ⊆ Y,Z ≠ Z0 -> g.val (X ∪ Z) = 0) :
    g.eval X Y = (-1 : ℤ) ^ #Z0 * g.val (X ∪ Z0) := by
  rw [g.eval_incexc_empty hXY,sum_eq_single Z0]
  . intro Z hZ hne;rw [hother Z (mem_powerset.mp hZ) hne,mul_zero]
  . intro h;exact absurd (mem_powerset.mpr hZ0) h
lemma Counter.eval_eq_two_terms (g : Counter G) {X Y Z1 Z2 : Finset V}
    (hXY : Disjoint X Y) (hZ1 : Z1 ⊆ Y) (hZ2 : Z2 ⊆ Y) (hne : Z1 ≠ Z2)
    (hother : ∀ Z ⊆ Y,Z ≠ Z1 -> Z ≠ Z2 -> g.val (X ∪ Z) = 0) :
    g.eval X Y = (-1 : ℤ) ^ #Z1 * g.val (X ∪ Z1) + (-1 : ℤ) ^ #Z2 * g.val (X ∪ Z2) := by
  rw [g.eval_incexc_empty hXY,← sum_subset (insert_subset (mem_powerset.mpr hZ1)
    (singleton_subset_iff.mpr (mem_powerset.mpr hZ2))) (λ Z hZ hZn => by
      rw [hother Z (mem_powerset.mp hZ) (by grind) (by grind),mul_zero]),sum_pair hne]
lemma Counter.eval_zerosum_single (g : Counter G) {X Y Z0 : Finset V}
    (hXY : Disjoint X Y) (hY : Y.Nonempty) (hZ0 : Z0 ⊆ Y) (ℓ : ℤ)
    (hother : ∀ Z ⊆ Y,Z ≠ Z0 -> g.val (X ∪ Z) = ℓ) :
    g.eval X Y = (-1 : ℤ) ^ #Z0 * (g.val (X ∪ Z0) - ℓ) := by
  rw [g.eval_zerosum hXY hY ℓ,sum_eq_single Z0]
  . intro Z hZ hne;rw [hother Z (mem_powerset.mp hZ) hne,sub_self,mul_zero]
  . intro h;exact absurd (mem_powerset.mpr hZ0) h
lemma Counter.eval_zerosum_two (g : Counter G) {X Y Z1 Z2 : Finset V}
    (hXY : Disjoint X Y) (hY : Y.Nonempty) (hZ1 : Z1 ⊆ Y) (hZ2 : Z2 ⊆ Y)
    (hne : Z1 ≠ Z2) (ℓ : ℤ) (hother : ∀ Z ⊆ Y,Z ≠ Z1 -> Z ≠ Z2 -> g.val (X ∪ Z) = ℓ) :
    g.eval X Y = (-1 : ℤ) ^ #Z1 * (g.val (X ∪ Z1) - ℓ) + (-1 : ℤ) ^ #Z2 * (g.val (X ∪ Z2) - ℓ) := by
  rw [g.eval_zerosum hXY hY ℓ,← sum_subset (insert_subset (mem_powerset.mpr hZ1)
    (singleton_subset_iff.mpr (mem_powerset.mpr hZ2))) (λ Z hZ hZn => by
      rw [hother Z (mem_powerset.mp hZ) (by grind) (by grind),sub_self,mul_zero]),sum_pair hne]
lemma Counter.eval_insert_right (g : Counter G) {X Y : Finset V} {v : V}
    (hXY : Disjoint X Y) (hvX : v ∉ X) (hvY : v ∉ Y) :
    g.eval X (insert v Y) = g.eval X Y - g.eval (insert v X) Y := by
  rw [g.eval_incexc (by grind) (subset_insert v Y),show insert v Y \ Y = {v} by ext x;grind,
    show ({v} : Finset V).powerset = {∅,{v}} by ext S;simp [subset_singleton_iff],sum_pair (empty_ne_singleton v)]
  simp [union_singleton];ring
lemma Counter.eval_singleton_right (g : Counter G) {X : Finset V} {v : V} (hvX : v ∉ X) :
    g.eval X {v} = g.val X - g.val (insert v X) := by
  simpa [Counter.val] using g.eval_insert_right (disjoint_empty_right X) hvX (notMem_empty v)
lemma Counter.eval_pair_right (g : Counter G) {X : Finset V} {u v : V}
    (huv : u ≠ v) (hu : u ∉ X) (hv : v ∉ X) :
    g.eval X {u,v} = g.val X - g.val (insert u X) - g.val (insert v X) + g.val (insert u (insert v X)) := by
  have h1 := g.eval_insert_right (disjoint_singleton_right.mpr hv) hu (by grind);have h2 := g.eval_singleton_right hv;have h3 := g.eval_singleton_right (X := insert u X) (v := v) (by grind);rw [insert_comm v u X] at h3;linarith
lemma Counter.eval_triple_right (g : Counter G) {X : Finset V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ X) (hb : b ∉ X) (hc : c ∉ X) :
    g.eval X {a,b,c} = g.val X - g.val (insert a X) - g.val (insert b X) - g.val (insert c X)
      + g.val (insert a (insert b X)) + g.val (insert a (insert c X)) + g.val (insert b (insert c X))
      - g.val (insert a (insert b (insert c X))) := by
  have h1 := g.eval_insert_right (Y := {b,c}) (v := a) (by grind [= disjoint_left,= mem_compl]) ha (by grind [= disjoint_left,= mem_compl]);have h2 := g.eval_pair_right hbc hb hc;have h3 := g.eval_pair_right (X := insert a X) hbc (by grind) (by grind);rw [insert_comm b a X,insert_comm c a X,insert_comm b a (insert c X)] at h3;linarith
lemma Counter.eval_quad_right (g : Counter G) {X : Finset V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∉ X) (hb : b ∉ X) (hc : c ∉ X) (hd : d ∉ X) :
    g.eval X {a,b,c,d} = g.val X - g.val (insert a X) - g.val (insert b X) - g.val (insert c X) - g.val (insert d X)
      + g.val (insert a (insert b X)) + g.val (insert a (insert c X)) + g.val (insert a (insert d X))
      + g.val (insert b (insert c X)) + g.val (insert b (insert d X)) + g.val (insert c (insert d X))
      - g.val (insert a (insert b (insert c X))) - g.val (insert a (insert b (insert d X)))
      - g.val (insert a (insert c (insert d X))) - g.val (insert b (insert c (insert d X)))
      + g.val (insert a (insert b (insert c (insert d X)))) := by
  have h1 := g.eval_insert_right (Y := {b,c,d}) (v := a) (by grind [= disjoint_left,= mem_compl]) ha (by grind [= disjoint_left,= mem_compl]);have h2 := g.eval_triple_right hbc hbd hcd hb hc hd;have h3 := g.eval_triple_right (X := insert a X) hbc hbd hcd (by grind) (by grind) (by grind)
  rw [insert_comm b a X,insert_comm c a X,insert_comm d a X,insert_comm b a (insert c X),
    insert_comm b a (insert d X),insert_comm c a (insert d X),insert_comm b a (insert c (insert d X))] at h3;linarith
lemma Counter.IsGood.abs_sub_insert_left {g : Counter G} (hg : g.IsGood)
    {X Y : Finset V} {v : V} (hXY : Disjoint X Y) (hv : v ∉ X ∪ Y) :
    |g.eval X Y - g.eval (insert v X) Y| <= 1 := by
  rw [← g.eval_insert_right hXY (by grind) (by grind)];exact hg.1 X (insert v Y) (by grind) ⟨v,by simp⟩
lemma Counter.IsGood.abs_sub_insert_right {g : Counter G} (hg : g.IsGood)
    {X Y : Finset V} {v : V} (hXY : Disjoint X Y) (hv : v ∉ X ∪ Y) :
    |g.eval X Y - g.eval X (insert v Y)| <= 1 := by
  have h := g.eval_insert_right (v := v) hXY (by grind) (by grind);rw [show g.eval X Y - g.eval X (insert v Y) = g.eval (insert v X) Y by linarith]
  exact hg.1 (insert v X) Y (by grind) ⟨v,by simp⟩
lemma Counter.IsGood.val_insert_of_one {g : Counter G} (hg : g.IsGood)
    {X : Finset V} {v : V} (hv : v ∉ X) (hX : g.val X = 1) :
    g.val (insert v X) = 0 \/ g.val (insert v X) = 1 := by
  have h1 := hg.abs_sub_insert_left (X := X) (Y := ∅) (v := v) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl]);have h2 := hg.abs_val_le_one (X := insert v X) ⟨v,by simp⟩
  change |g.val X - g.val (insert v X)| <= 1 at h1;grind
lemma Counter.IsGood.val_of_erase_one {g : Counter G} (hg : g.IsGood)
    {B : Finset V} {v : V} (hv : v ∈ B) (h : g.val (B.erase v) = 1) : g.val B = 0 \/ g.val B = 1 := by
  simpa [insert_erase hv] using hg.val_insert_of_one (notMem_erase v B) h
lemma Counter.exists_adj_of_eval_ne_zero (g : Counter G)
    {X Y : Finset V} {v : V} (hXY : Disjoint X Y) (hval : g.eval X Y ≠ 0)
    (hvX : v ∉ X) (hvY : v ∉ Y) (hvNX : ∀ x ∈ X,¬ G.Adj x v) :
    ∃ w : V,w ∉ X /\ w ∉ Y /\ (∀ x ∈ X,¬ G.Adj x w) /\ G.Adj v w := by
  by_contra hno;push Not at hno
  have hsum : cz0 G (insert v X) Y = -cz0 G X (insert v Y) := by
    classical
    unfold cz0;rw [← sum_neg_distrib];let f : Finset V -> Finset V := λ A => if v ∈ A then A.erase v else insert v A;have hinv : ∀ A,f (f A) = A := λ A => by dsimp only [f];by_cases h : v ∈ A <;> simp [h,insert_erase]
    refine sum_nbij' f f (λ _ _ => mem_univ _) (λ _ _ => mem_univ _) (λ A _ => hinv A) (λ A _ => hinv A) λ A _ => ?_;dsimp only [f];by_cases hA : v ∈ A
    . rw [if_pos hA]
      have hiff : (czd G A /\ insert v X ⊆ A /\ Disjoint A Y) ↔
          (czd G (A.erase v) /\ X ⊆ A.erase v /\ Disjoint (A.erase v) (insert v Y)) := by
        constructor
        . rintro ⟨hI,hXA,hAY⟩;exact ⟨hI.mono (by exact_mod_cast erase_subset v A),by grind,by grind⟩
        . rintro ⟨hI',hXA',hAY'⟩
          refine ⟨λ a ha b hb hab hadj => ?_,by grind,by grind⟩
          have hs : ∀ c,c ∈ A -> c ≠ v -> G.Adj v c -> False := λ c hc hcv hvc =>
            hno c (λ h => hvNX c h hvc.symm) (by grind [= disjoint_left,= mem_compl]) (λ x hx hxc => hI' (hXA' hx) (by grind [= disjoint_left,= mem_compl]) hxc.ne hxc) hvc
          by_cases hav : a = v;· exact hs b hb (hav ▸ hab.symm) (hav ▸ hadj)
          by_cases hbv : b = v;· exact hs a ha (hbv ▸ hab) (hbv ▸ hadj.symm)
          exact hI' (by grind) (by grind) hab hadj
      by_cases hc : czd G A /\ insert v X ⊆ A /\ Disjoint A Y
      . rw [if_pos hc,if_pos (hiff.mp hc),(card_erase_add_one hA).symm,pow_succ];ring
      . rw [if_neg hc,if_neg (mt hiff.mpr hc),neg_zero]
    . rw [if_neg hA,if_neg (by grind),if_neg (by grind),neg_zero]
  have hbr := g.eval_insert_right hXY hvX hvY;have h1 : g.eval (insert v X) Y = -g.eval X (insert v Y) := by simp [Counter.eval,hsum]
  exact hval (by linarith)
lemma Counter.IsGood.sophie_conf {g : Counter G} (hg : g.IsGood) :
    ∀ {X Y : Finset V} {u v : V},Disjoint X Y -> u ∉ X ∪ Y -> v ∉ X ∪ Y →
      g.eval X Y = g.eval (insert u (insert v X)) Y -> g.eval X Y ≠ 0 →
      g.eval X Y = g.eval (insert v X) Y := by
  suffices hmain : ∀ n : ℕ,∀ {g : Counter G},g.IsGood →
      ∀ {X Y : Finset V} {u v : V},#(univ \ (X ∪ Y)) = n -> Disjoint X Y -> u ∉ X ∪ Y -> v ∉ X ∪ Y →
        g.eval X Y = g.eval (insert u (insert v X)) Y -> g.eval X Y ≠ 0 -> g.eval X Y = g.eval (insert v X) Y from
    λ {X Y u v} h1 h2 h3 h4 h5 => hmain _ hg rfl h1 h2 h3 h4 h5
  intro n;induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : ∀ {g : Counter G},g.IsGood -> ∀ {X Y : Finset V} {u v : V},#(univ \ (X ∪ Y)) = n →
        Disjoint X Y -> u ∉ X ∪ Y -> v ∉ X ∪ Y →
        g.eval X Y = g.eval (insert u (insert v X)) Y -> 0 < g.eval X Y -> g.eval X Y = g.eval (insert v X) Y := by
      intro g hg X Y u v hn hXY hu hv heq hgt;have h0 : g.eval X Y = 1 := by have := hg.1 (insert u (insert v X)) Y (by grind) ⟨u,by simp⟩;grind
      have huv_eq : g.eval (insert u (insert v X)) Y = 1 := by linarith
      by_contra hne_v;have huv_ne : u ≠ v := by rintro rfl;rw [insert_idem] at huv_eq;omega
      have hindep : czd G (insert u (insert v X)) := by by_contra hni;have := g.eval_eq_zero_of_not_indep (Y := Y) hni;omega
      have hv_val : g.eval (insert v X) Y = 0 := by have := hg.abs_sub_insert_left hXY hv;have := hg.1 (insert v X) Y (by grind) ⟨v,by simp⟩;grind
      have hu_val : g.eval (insert u X) Y = 1 := by
        have ha := g.eval_insert_right (X := X) (Y := insert v Y) (v := u) (by grind) (by grind) (by grind);have hb := g.eval_insert_right (v := v) hXY (by grind) (by grind);have hc := g.eval_insert_right (X := insert u X) (Y := Y) (v := v) (by grind) (by grind) (by grind);rw [insert_comm v u X] at hc;have h1 := hg.1 X (insert u (insert v Y)) (by grind) ⟨u,by simp⟩
        have h2 := hg.1 (insert u X) Y (by grind) ⟨u,by simp⟩;rw [abs_le] at h1 h2;omega
      rcases g.exists_adj_of_eval_ne_zero (v := v) hXY (by omega) (by grind) (by grind) (λ x hx hadj =>
        hindep (by grind) (by grind) hadj.ne hadj) with ⟨w,hwX,hwY,_,hvw⟩
      have hwv : w ≠ v := hvw.ne.symm;have hwu : w ≠ u := by rintro rfl;exact hindep (by grind) (by grind) huv_ne hvw.symm
      have hlt : ∀ z,z ∉ X ∪ Y -> #(univ \ (X ∪ insert z Y)) < n := λ z hz => by
        rw [← hn];refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨by grind,λ e => ?_⟩);have := Finset.ext_iff.mp e z;grind
      have h0_v : g.eval X (insert v Y) = 1 := by rw [g.eval_insert_right hXY (by grind) (by grind)];linarith
      have hu_v : g.eval (insert u X) (insert v Y) = 0 := by rw [g.eval_insert_right (by grind) (by grind) (by grind),insert_comm v u X];linarith
      have huw_v_ne : g.eval (insert w (insert u X)) (insert v Y) ≠ 1 := λ h1 => by
        have := ih _ (hlt v hv) hg (X := X) (Y := insert v Y) (u := w) (v := u) rfl
          (by grind) (by grind) (by grind) (by linarith) (by omega);linarith
      have huw_val : g.eval (insert w (insert u X)) Y = 0 := by
        have hbr := g.eval_insert_right (X := insert w (insert u X)) (Y := Y) (v := v)
          (disjoint_insert_left.mpr ⟨hwY,disjoint_insert_left.mpr ⟨by grind,hXY⟩⟩) (by simp [show v ∉ X by grind,hwv.symm,huv_ne.symm]) (by grind)
        rw [g.eval_eq_zero_of_adj (X := insert v (insert w (insert u X))) (by simp) (by simp) hvw,sub_zero] at hbr
        have h1 := hg.abs_sub_insert_left (X := insert u X) (Y := Y) (v := w) (disjoint_insert_left.mpr ⟨by grind,hXY⟩) (by simp [hwX,hwY,hwu]);have h2 := hg.1 (insert w (insert u X)) Y (disjoint_insert_left.mpr ⟨hwY,disjoint_insert_left.mpr ⟨by grind,hXY⟩⟩) ⟨w,by simp⟩
        rw [hu_val,abs_le] at h1;rw [abs_le] at h2;omega
      have hv_w : g.eval (insert v X) (insert w Y) = 0 := by
        rw [g.eval_insert_right (disjoint_insert_left.mpr ⟨by grind,hXY⟩) (by simp [hwX,hwv]) hwY,
          g.eval_eq_zero_of_adj (X := insert w (insert v X)) (by simp) (by simp) hvw.symm];linarith
      have huv_w : g.eval (insert u (insert v X)) (insert w Y) = 1 := by
        rw [g.eval_insert_right (disjoint_insert_left.mpr ⟨by grind,disjoint_insert_left.mpr ⟨by grind,hXY⟩⟩) (by simp [hwX,hwu,hwv]) hwY,
          g.eval_eq_zero_of_adj (X := insert w (insert u (insert v X))) (by simp) (by simp) hvw.symm];linarith
      have h0_w : g.eval X (insert w Y) = 0 := by
        have hne1 : g.eval X (insert w Y) ≠ 1 := λ h1 => by
          have := ih _ (hlt w (by simp [hwX,hwY])) hg (X := X) (Y := insert w Y) (u := u) (v := v) rfl
            (disjoint_insert_right.mpr ⟨hwX,hXY⟩) (by simp [show u ∉ X by grind,show u ∉ Y by grind,hwu.symm])
            (by simp [show v ∉ X by grind,show v ∉ Y by grind,hwv.symm]) (by linarith) (by omega);linarith
        have h1 := hg.abs_sub_insert_right hXY (v := w) (by simp [hwX,hwY]);have h2 := hg.1 X (insert w Y) (disjoint_insert_right.mpr ⟨hwX,hXY⟩) ⟨w,by simp⟩
        rw [h0,abs_le] at h1;rw [abs_le] at h2;omega
      have hw_val : g.eval (insert w X) Y = 1 := by have := g.eval_insert_right hXY hwX hwY;linarith
      have hw_u : g.eval (insert w X) (insert u Y) = 1 := by rw [g.eval_insert_right (disjoint_insert_left.mpr ⟨hwY,hXY⟩) (by simp [show u ∉ X by grind,hwu.symm]) (by grind),insert_comm u w X];linarith
      have hv_u : g.eval (insert v X) (insert u Y) = -1 := by rw [g.eval_insert_right (disjoint_insert_left.mpr ⟨by grind,hXY⟩) (by simp [show u ∉ X by grind,huv_ne]) (by grind)];linarith
      have hgood := hg.2 X (insert u Y) (disjoint_insert_right.mpr ⟨by grind,hXY⟩) ⟨u,by simp⟩ w v
        (by simp [hwX,hwY,hwu]) (by simp [show v ∉ X by grind,show v ∉ Y by grind,huv_ne.symm])
      rw [hw_u,hv_u] at hgood;norm_num at hgood
    intro g hg X Y u v hn hXY hu hv heq hne;rcases lt_or_gt_of_ne hne with hlt | hgt
    . simpa [Counter.eval_neg] using hpos hg.neg hn hXY hu hv (by simp [Counter.eval_neg,heq]) (by simp [Counter.eval_neg];omega)
    . exact hpos hg hn hXY hu hv heq hgt
lemma czy {g : Counter G} (hg : g.IsGood) {D X B : Finset V} {k : ℕ}
    (hk : 2 <= k) (h0ne1 : g.val ∅ ≠ 1) (hpar : (-1 : ℤ) ^ (k - 1) * (-1) = g.val ∅ - 1)
    (hmin : ∀ Z ⊆ D,Z.Nonempty -> #Z < k -> g.val Z = 1)
    (hXD : X ⊆ D) (hXc : #X = k + 1) (hBX : B ⊆ X) (hBc : #B = k) (hB0 : g.val B = 0) :
    ∃ B' ⊆ X,B' ≠ B /\ #B' = k /\ g.val B' = 0 := by
  by_contra hno
  have hother : ∀ B' ⊆ X,#B' = k -> B' ≠ B -> g.val B' = 1 := λ B' hB'X hB'c hB'ne => by
    rcases card_pos.mp (by omega : 0 < #B') with ⟨z,hz⟩
    exact (hg.val_of_erase_one hz (hmin _ (by grind) (card_pos.mp (by rw [card_erase_of_mem hz];omega))
      (by rw [card_erase_of_mem hz];omega))).resolve_left λ h0 => hno ⟨B',hB'X,hB'ne,hB'c,h0⟩
  rcases card_pos.mp (by rw [card_sdiff_of_subset hBX];omega : 0 < #(X \ B)) with ⟨v,hvs⟩;have hvX : v ∈ X := by grind
  have hvB : v ∉ B := by grind
  have hX_eq : X = insert v B := (eq_of_subset_of_card_le (by grind) (by rw [card_insert_of_notMem hvB,hBc,hXc])).symm;rcases card_pos.mp (by omega : 0 < #B) with ⟨u,huB⟩;let W := B.erase u;have hWc : #W = k - 1 := by rw [card_erase_of_mem huB,hBc]
  have hWne : W.Nonempty := card_pos.mp (by omega);have hW1 : g.val W = 1 := hmin W (by grind) hWne (by omega);have hX_eq2 : insert v (insert u W) = X := by rw [insert_erase huB,← hX_eq]
  have hX0 : g.val X = 0 := by
    have hne1 : g.val X ≠ 1 := λ hX1 => by
      have hs := hg.sophie_conf (X := W) (Y := ∅) (u := v) (v := u) (by grind) (by grind) (by grind)
        (by change g.val W = g.val (insert v (insert u W));rw [hX_eq2,hW1,hX1]) (by change g.val W ≠ 0;omega)
      change g.val W = g.val (insert u W) at hs;rw [insert_erase huB,hW1,hB0] at hs;omega
    exact (hg.val_of_erase_one (hBX huB) (hother _ (erase_subset u X)
      (by rw [card_erase_of_mem (hBX huB),hXc];omega) (λ e => by have := Finset.ext_iff.mp e v;grind))).resolve_right hne1
  have he0 : g.eval ∅ W = g.val ∅ - 1 := by
    simpa using g.eval_zerosum_single (X := ∅) (Y := W) (Z0 := ∅) (by grind) hWne (empty_subset W) 1
      λ Z hZW hne => by rw [empty_union];exact hmin Z (by grind) (nonempty_iff_ne_empty.mpr hne) (lt_of_le_of_lt (card_le_card hZW) (by omega))
  have hsub1 : ∀ A ⊆ X,v ∈ A -> #A <= k -> g.val A = 1 := λ A hAX hvA hAc =>
    (lt_or_eq_of_le hAc).elim (λ hlt => hmin A (by grind) ⟨v,hvA⟩ hlt) (λ heq => hother A hAX heq (by grind))
  have he_v : g.eval {v} W = 0 := by
    rw [g.eval_zerosum (by grind [= disjoint_left,= mem_compl]) hWne 1];refine sum_eq_zero λ Z hZ => ?_;have hZW := mem_powerset.mp hZ
    rw [hsub1 ({v} ∪ Z) (by grind) (by simp) (by rw [singleton_union,card_insert_of_notMem (by grind)];have := card_le_card hZW;omega),
      sub_self,mul_zero]
  have he_uv : g.eval {u,v} W = g.val ∅ - 1 := by
    rw [g.eval_zerosum_single (X := {u,v}) (Y := W) (Z0 := W) (by grind [= disjoint_left,= mem_compl]) hWne Subset.rfl 1 λ Z hZW hZne => ?_]
    . rw [show ({u,v} : Finset V) ∪ W = X by rw [← hX_eq2];ext x;grind,hX0,hWc,zero_sub,hpar]
    . have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZW,hZne⟩)
      exact hsub1 ({u,v} ∪ Z) (by grind) (by simp)
        (by rw [card_union_of_disjoint (by grind [= disjoint_left,= mem_compl]),card_pair (by grind [= disjoint_left,= mem_compl])];omega)
  have hs := hg.sophie_conf (X := ∅) (Y := W) (u := u) (v := v) (by grind) (by grind) (by grind)
    (by change g.eval ∅ W = g.eval {u,v} W;linarith) (by omega)
  change g.eval ∅ W = g.eval {v} W at hs;omega
lemma czv {S X Y : Finset V} (hsep : ∀ x ∈ S,∀ y ∉ S,¬ G.Adj x y) :
    cz0 G X Y = cz0 G (X ∩ S) ((Y ∩ S) ∪ Sᶜ) * cz0 G (X ∩ Sᶜ) ((Y ∩ Sᶜ) ∪ S) := by
  classical
  have h1 : cz0 G (X ∩ S) ((Y ∩ S) ∪ Sᶜ) = ∑ A ∈ S.powerset,
      if czd G A /\ X ∩ S ⊆ A /\ Disjoint A ((Y ∩ S) ∪ Sᶜ) then (-1 : ℤ) ^ #A else 0 := by
    unfold cz0;symm;exact sum_subset (subset_univ _) λ A _ hA => if_neg (by grind [= disjoint_left,= mem_compl])
  have h2 : cz0 G (X ∩ Sᶜ) ((Y ∩ Sᶜ) ∪ S) = ∑ A ∈ Sᶜ.powerset,
      if czd G A /\ X ∩ Sᶜ ⊆ A /\ Disjoint A ((Y ∩ Sᶜ) ∪ S) then (-1 : ℤ) ^ #A else 0 := by
    unfold cz0;symm;exact sum_subset (subset_univ _) λ A _ hA => if_neg (by grind [= disjoint_left,= mem_compl])
  rw [h1,h2,sum_mul_sum,← sum_product'];unfold cz0;symm
  refine sum_nbij' (λ p => p.1 ∪ p.2) (λ A => (A ∩ S,A ∩ Sᶜ))
    (λ _ _ => mem_univ _) (λ _ _ => mem_product.mpr ⟨by grind,by grind⟩)
    (λ p hp => by rcases mem_product.mp hp with ⟨h1,h2⟩;ext x <;> grind [= disjoint_left,= mem_compl])
    (λ A _ => ext λ x => by grind [= disjoint_left,= mem_compl]) λ p hp => ?_
  rcases mem_product.mp hp with ⟨hp1,hp2⟩
  have hcond : ((czd G p.1 /\ X ∩ S ⊆ p.1 /\ Disjoint p.1 ((Y ∩ S) ∪ Sᶜ)) ∧
      (czd G p.2 /\ X ∩ Sᶜ ⊆ p.2 /\ Disjoint p.2 ((Y ∩ Sᶜ) ∪ S))) ↔
      (czd G (p.1 ∪ p.2) /\ X ⊆ p.1 ∪ p.2 /\ Disjoint (p.1 ∪ p.2) Y) := by
    refine ⟨λ ⟨⟨hI1,hX1,hY1⟩,⟨hI2,hX2,hY2⟩⟩ => ⟨λ a ha b hb hab hadj => ?_,by grind [= disjoint_left,= mem_compl],by grind [= disjoint_left,= mem_compl]⟩,
      λ ⟨hI,hX,hY⟩ => ⟨⟨hI.mono (by exact_mod_cast subset_union_left),by grind [= disjoint_left,= mem_compl],by grind [= disjoint_left,= mem_compl]⟩,
        ⟨hI.mono (by exact_mod_cast subset_union_right),by grind [= disjoint_left,= mem_compl],by grind [= disjoint_left,= mem_compl]⟩⟩⟩
    rcases mem_union.mp ha with ha1 | ha2 <;> rcases mem_union.mp hb with hb1 | hb2
    . exact hI1 ha1 hb1 hab hadj
    . exact hsep a (by grind [= disjoint_left,= mem_compl]) b (by grind [= disjoint_left,= mem_compl]) hadj
    . exact hsep b (by grind [= disjoint_left,= mem_compl]) a (by grind [= disjoint_left,= mem_compl]) hadj.symm
    . exact hI2 ha2 hb2 hab hadj
  by_cases hA : czd G (p.1 ∪ p.2) /\ X ⊆ p.1 ∪ p.2 /\ Disjoint (p.1 ∪ p.2) Y
  . have h' := hcond.mpr hA;rw [if_pos h'.1,if_pos h'.2,if_pos hA,card_union_of_disjoint (by grind [= disjoint_left,= mem_compl]),pow_add]
  . rw [if_neg hA];by_cases h1c : czd G p.1 /\ X ∩ S ⊆ p.1 /\ Disjoint p.1 ((Y ∩ S) ∪ Sᶜ)
    . rw [if_neg λ h2c => hA (hcond.mp ⟨h1c,h2c⟩),mul_zero]
    . rw [if_neg h1c,zero_mul]
end CounterOps
lemma czb {W : Type} [Fintype W] [Nonempty W]
    (D : W -> W -> Prop) (hirr : ∀ u,¬ D u u) (hout : ∀ u,∃ v,D u v) :
    ∃ m : ℕ,2 <= m /\ ∃ w : Fin m ↪ W,∀ i j : Fin m,D (w i) (w j) ↔ (i.val + 1) % m = j.val := by
  classical
  have hex : ∃ m : ℕ,2 <= m /\ ∃ w : Fin m ↪ W,∀ i j : Fin m,(i.val + 1) % m = j.val -> D (w i) (w j) := by
    choose next hnext using hout
    let f : ℕ -> W := λ k => next^[k] (Classical.arbitrary W);have hf : ∀ k,D (f k) (f (k + 1)) := λ k => by simp only [f,Function.iterate_succ_apply'];exact hnext _
    have hnotinj : ¬ Function.Injective f := λ hinj => @not_finite ℕ _ (Finite.of_injective f hinj);rw [Function.Injective] at hnotinj;push Not at hnotinj
    have hpair : ∃ d,0 < d /\ ∃ a,f a = f (a + d) := by
      rcases hnotinj with ⟨a,b,hab,hne⟩;rcases lt_or_gt_of_ne hne with h | h
      . exact ⟨b - a,by omega,a,by rwa [Nat.add_sub_cancel' h.le]⟩
      . exact ⟨a - b,by omega,b,by rw [Nat.add_sub_cancel' h.le];exact hab.symm⟩
    let m := Nat.find hpair;rcases Nat.find_spec hpair with ⟨hm_pos,a,ha⟩
    have hm2 : 2 <= m := by
      by_contra hlt;have hm1 : m = 1 := by omega
      change f a = f (a + m) at ha;rw [hm1] at ha;exact hirr (f a) (ha ▸ hf a)
    have hinj : Function.Injective (λ i : Fin m => f (a + i.val)) := λ i j hij => by
      by_contra hne;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      . exact Nat.find_min hpair (by omega : j.val - i.val < m) ⟨by omega,a + i.val,by rwa [show a + i.val + (j.val - i.val) = a + j.val by omega]⟩
      . exact Nat.find_min hpair (by omega : i.val - j.val < m) ⟨by omega,a + j.val,by rw [show a + j.val + (i.val - j.val) = a + i.val by omega];exact hij.symm⟩
    refine ⟨m,hm2,⟨λ i => f (a + i.val),hinj⟩,λ i j hij => ?_⟩
    show D (f (a + i.val)) (f (a + j.val))
    by_cases hlast : i.val + 1 < m
    . rw [show j.val = i.val + 1 by rw [← hij,Nat.mod_eq_of_lt hlast],← Nat.add_assoc];exact hf _
    . rw [show j.val = 0 by rw [← hij,show i.val + 1 = m by omega,Nat.mod_self],add_zero,ha,show a + m = a + i.val + 1 by omega];exact hf _
  let m := Nat.find hex;rcases Nat.find_spec hex with ⟨hm2,w,hw⟩;refine ⟨m,hm2,w,λ i j => ⟨λ hij => ?_,hw i j⟩⟩;by_contra hne;have hij_ne : i.val ≠ j.val := λ h => hirr (w i) (Fin.ext h ▸ hij);let d : ℕ := if i.val < j.val then j.val - i.val else m + j.val - i.val;have hi := i.isLt;have hj := j.isLt
  have hd_spec : (i.val + d) % m = j.val := by
    dsimp only [d];split_ifs with h
    . rw [Nat.add_sub_cancel' h.le,Nat.mod_eq_of_lt hj]
    . rw [show i.val + (m + j.val - i.val) = j.val + m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  have hd2 : 2 <= d := by have : d ≠ 1 := λ h1 => hne (h1 ▸ hd_spec);dsimp only [d] at *;split_ifs at * <;> omega
  have hdlt : d < m := by dsimp only [d];split_ifs <;> omega
  let m' : ℕ := m - d + 1
  have hmi : ∀ a b,a < m -> b < m -> (i.val + a) % m = (i.val + b) % m -> a = b := λ a b ha hb hab => by
    have hm_eq : ∀ x,x < m -> (i.val + x) % m = if i.val + x < m then i.val + x else i.val + x - m := λ x hx => by
      split_ifs with h;exact Nat.mod_eq_of_lt h;rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hm_eq a ha,hm_eq b hb] at hab;split_ifs at hab <;> omega
  let idx : Fin m' -> Fin m := λ t => if t.val = 0 then i else ⟨(i.val + (d + (t.val - 1))) % m,Nat.mod_lt _ (by omega)⟩
  have hidx_inj : Function.Injective idx := λ s t hst => by
    have hval := congrArg Fin.val hst;have hs := s.isLt;have ht := t.isLt
    by_cases hs0 : s.val = 0 <;> by_cases ht0 : t.val = 0
    . exact Fin.ext (by omega)
    . simp only [idx,if_pos hs0,if_neg ht0] at hval;have := hmi 0 (d + (t.val - 1)) (by omega) (by omega) (by rw [add_zero,Nat.mod_eq_of_lt hi];exact hval);omega
    . simp only [idx,if_neg hs0,if_pos ht0] at hval;have := hmi (d + (s.val - 1)) 0 (by omega) (by omega) (by rw [add_zero,Nat.mod_eq_of_lt hi];exact hval);omega
    . simp only [idx,if_neg hs0,if_neg ht0] at hval;have := hmi (d + (s.val - 1)) (d + (t.val - 1)) (by omega) (by omega) hval;exact Fin.ext (by omega)
  refine Nat.find_min hex (by omega : m' < m) ⟨by omega,⟨λ t => w (idx t),w.injective.comp hidx_inj⟩,λ s t hst => ?_⟩
  show D (w (idx s)) (w (idx t));have hs := s.isLt;have ht := t.isLt
  by_cases hs0 : s.val = 0
  . have ht1 : t.val = 1 := by rw [hs0,zero_add,Nat.mod_eq_of_lt (by omega)] at hst;exact hst.symm
    rw [show idx s = i by simp only [idx,if_pos hs0],
      show idx t = j from Fin.ext (by simp only [idx,ht1,Nat.one_ne_zero,↓reduceIte,Nat.sub_self,add_zero];exact hd_spec)];exact hij
  . apply hw;by_cases hlast : s.val + 1 < m'
    . have htv : t.val = s.val + 1 := by rw [← hst,Nat.mod_eq_of_lt hlast]
      simp only [idx,if_neg hs0,if_neg (by omega : t.val ≠ 0),htv];rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod];congr 1;omega
    . have ht0 : t.val = 0 := by rw [show s.val + 1 = m' by omega,Nat.mod_self] at hst;exact hst.symm
      simp only [idx,if_neg hs0,if_pos ht0];rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod,show i.val + (d + (s.val - 1)) + 1 = i.val + m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
lemma czl {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) (col : W -> Fin 3) (hcol : ∀ u v,G.Adj u v -> col u ≠ col v)
    (hout : ∀ u,∃ v,G.Adj u v /\ col v = col u + 1) : HasForbiddenCycle' G := by
  rcases czb (λ u v => G.Adj u v /\ col v = col u + 1)
    (λ u h => G.loopless.irrefl u h.1) hout with ⟨m,hm2,w,hw⟩
  rcases czw (by omega) (λ i => col (w i)) (λ i j h => ((hw i j).mpr h).2) with ⟨k,rfl⟩;refine ⟨k,by omega,w,λ i j => ⟨λ hadj => ?_,λ h => h.elim (λ h1 => ((hw i j).mpr h1).1) (λ h2 => ((hw j i).mpr h2).1.symm)⟩⟩
  have hne := hcol _ _ hadj
  have hc : col (w j) = col (w i) + 1 \/ col (w i) = col (w j) + 1 := by generalize col (w i) = a at hne ⊢;generalize col (w j) = b at hne ⊢;fin_cases a <;> fin_cases b <;> simp_all
  exact hc.elim (λ h1 => Or.inl ((hw i j).mp ⟨hadj,h1⟩)) (λ h2 => Or.inr ((hw j i).mp ⟨hadj.symm,h2⟩))
omit [Fintype V] in
lemma czo {D : Finset V} {ℋ : Finset (Finset V)} {k : ℕ}
    (hunif : ∀ B ∈ ℋ,B ⊆ D /\ #B = k)
    (htwo : ∀ X ⊆ D,#X = k + 1 -> (∃ B ∈ ℋ,B ⊆ X) -> ∃ B₁ ∈ ℋ,∃ B₂ ∈ ℋ,B₁ ≠ B₂ /\ B₁ ⊆ X /\ B₂ ⊆ X) :
    ∃ P : Finset (Finset V),IsPart D P ℋ := by
  classical
  let R : V -> V -> Prop := λ u v => u = v ∨
    ((¬ ∃ B ∈ ℋ,u ∈ B /\ v ∈ B) /\ ∀ C ⊆ D,u ∉ C -> v ∉ C -> (insert u C ∈ ℋ ↔ insert v C ∈ ℋ))
  have hsym : ∀ {u v},R u v -> R v u := λ h => h.elim (λ e => Or.inl e.symm)
    λ ⟨hno,hiff⟩ => Or.inr ⟨λ ⟨B,hB,hv,hu⟩ => hno ⟨B,hB,hu,hv⟩,λ C hCD hv hu => (hiff C hCD hu hv).symm⟩
  have htr : ∀ {u v w},R u v -> R v w -> R u w := λ {u v w} huv hvw => by
    by_cases huw : u = w;· exact Or.inl huw
    by_cases h1 : u = v;· exact h1 ▸ hvw
    by_cases h2 : v = w;· exact h2 ▸ huv
    rcases huv with rfl | ⟨hno1,hiff1⟩;· exact absurd rfl h1
    rcases hvw with rfl | ⟨hno2,hiff2⟩;· exact absurd rfl h2
    refine Or.inr ⟨λ ⟨B,hB,huB,hwB⟩ => ?_,λ C hCD huC hwC => ⟨λ huB => ?_,λ hwB => ?_⟩⟩
    . have hvC : v ∉ B.erase u := λ h => hno1 ⟨B,hB,huB,mem_of_mem_erase h⟩
      exact hno2 ⟨insert v (B.erase u),(hiff1 (B.erase u) (by have := (hunif B hB).1;grind) (by grind) hvC).mp (by rwa [insert_erase huB]),by simp,by grind⟩
    . have hvC : v ∉ C := λ h => hno1 ⟨insert u C,huB,by simp,by grind⟩
      exact (hiff2 C hCD hvC hwC).mp ((hiff1 C hCD huC hvC).mp huB)
    . have hvC : v ∉ C := λ h => hno2 ⟨insert w C,hwB,by grind,by simp⟩
      exact (hiff1 C hCD huC hvC).mpr ((hiff2 C hCD hvC hwC).mpr hwB)
  have hRiff : ∀ u ∈ D,∀ v ∈ D,u ≠ v -> (R u v ↔ ¬ ∃ B ∈ ℋ,u ∈ B /\ v ∈ B) := λ u huD v hvD huv => by
    refine ⟨λ h => h.elim (λ e => absurd e huv) And.left,λ hno => ?_⟩;by_contra hnotR;have hni : ¬ ∀ C ⊆ D,u ∉ C -> v ∉ C -> (insert u C ∈ ℋ ↔ insert v C ∈ ℋ) := λ h => hnotR (Or.inr ⟨hno,h⟩)
    push Not at hni;rcases hni with ⟨C,hCD,huC,hvC,hneq⟩
    have hstep : ∀ a b,a ∈ D -> b ∈ D -> a ≠ b -> (¬ ∃ B ∈ ℋ,a ∈ B /\ b ∈ B) →
        a ∉ C -> b ∉ C -> insert a C ∈ ℋ -> insert b C ∉ ℋ -> False := λ a b haD hbD hab hno_ab haC hbC haH hbH => by
      have hac := (hunif _ haH).2
      rcases htwo (insert b (insert a C)) (by grind) (by rw [card_insert_of_notMem (by grind),hac])
        ⟨insert a C,haH,subset_insert b _⟩ with ⟨B1,hB1,B2,hB2,hne12,hB1X,hB2X⟩
      rcases (if h : B1 = insert a C then ⟨B2,hB2,h ▸ hne12.symm,hB2X⟩ else ⟨B1,hB1,h,hB1X⟩ :
        ∃ B ∈ ℋ,B ≠ insert a C /\ B ⊆ insert b (insert a C)) with ⟨B,hBH,hBne,hBX⟩
      have haB : a ∈ B := by by_contra hna;have hEq : B = insert b C := eq_of_subset_of_card_le (by grind) (by rw [card_insert_of_notMem hbC,← card_insert_of_notMem haC,hac,(hunif B hBH).2]);exact hbH (hEq ▸ hBH)
      have hbB : b ∈ B := by by_contra hnb;have hEq : B = insert a C := eq_of_subset_of_card_le (by grind) (by rw [hac,(hunif B hBH).2]);exact hBne hEq
      exact hno_ab ⟨B,hBH,haB,hbB⟩
    exact hneq.elim (λ ⟨h1,h2⟩ => hstep u v huD hvD huv hno huC hvC h1 h2)
      (λ ⟨h1,h2⟩ => hstep v u hvD huD huv.symm (λ ⟨B,hB,hv,hu⟩ => hno ⟨B,hB,hu,hv⟩) hvC huC h2 h1)
  let cls : V -> Finset V := λ u => D.filter (R u)
  refine ⟨D.image cls,λ p hp => ?_,λ u huD => ⟨cls u,mem_image_of_mem cls huD,mem_filter.mpr ⟨huD,Or.inl rfl⟩⟩,
    λ p hp q hq hpq => ?_,λ u huD v hvD huv => ?_⟩
  . rcases mem_image.mp hp with ⟨u,huD,rfl⟩;exact ⟨⟨u,mem_filter.mpr ⟨huD,Or.inl rfl⟩⟩,filter_subset _ D⟩
  . rcases mem_image.mp hp with ⟨u,_,rfl⟩;rcases mem_image.mp hq with ⟨v,_,rfl⟩;rw [disjoint_left];intro x hxp hxq;apply hpq;have huv := htr (mem_filter.mp hxp).2 (hsym (mem_filter.mp hxq).2);ext y;simp only [cls,mem_filter];exact ⟨λ ⟨hy,h⟩ => ⟨hy,htr (hsym huv) h⟩,λ ⟨hy,h⟩ => ⟨hy,htr huv h⟩⟩
  . rw [← hRiff u huD v hvD huv]
    exact ⟨λ ⟨p,hp,hup,hvp⟩ => by rcases mem_image.mp hp with ⟨w,_,rfl⟩;exact htr (hsym (mem_filter.mp hup).2) (mem_filter.mp hvp).2,
      λ h => ⟨cls u,mem_image_of_mem cls huD,mem_filter.mpr ⟨huD,Or.inl rfl⟩,mem_filter.mpr ⟨hvD,h⟩⟩⟩
end Core
section Sec3
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma czA {g : Counter G} (hg : g.IsGood) {X1 X2 : Finset V}
    (hd : Disjoint X1 X2) (h1 : 1 < #X1) (h2 : X2.Nonempty)
    (hX1 : ∀ Z ⊆ X1,Z.Nonempty -> g.val Z = 1)
    (hzero : ∀ A ⊆ X1,A.Nonempty -> ∀ B ⊆ X2,B.Nonempty -> (A ≠ X1 \/ B ≠ X2) -> g.val (A ∪ B) = 0)
    (hnz : g.val (X1 ∪ X2) ≠ 0) : False := by
  have h1ne : X1.Nonempty := card_pos.mp (by omega)
  have hsign : (-1 : ℤ) ^ #X2 * g.val (X1 ∪ X2) = -1 := by
    have hev := g.eval_eq_two_terms hd (empty_subset _) Subset.rfl h2.ne_empty.symm
      λ Z hZ h0 hne => hzero X1 Subset.rfl h1ne Z hZ (nonempty_iff_ne_empty.mpr h0) (Or.inr hne)
    have hle := hg.1 X1 X2 hd (h1ne.mono subset_union_left);have hle2 := hg.abs_val_le_one (X := X1 ∪ X2) (h1ne.mono subset_union_left);rw [hev,card_empty,pow_zero,union_empty,one_mul,hX1 X1 Subset.rfl h1ne] at hle;rcases Nat.even_or_odd #X2 with h | h <;> [rw [Even.neg_one_pow h] at hle ⊢;rw [Odd.neg_one_pow h] at hle ⊢] <;> grind
  rcases h1ne with ⟨u,hu⟩;rcases h2 with ⟨v,hv⟩;let X1' := X1.erase u;let X2' := X2.erase v;have h1'ne : X1'.Nonempty := card_pos.mp (by rw [card_erase_of_mem hu];omega);have hX1'ne : X1' ≠ X1 := λ e => by have := Finset.ext_iff.mp e u;grind
  have he1 : g.eval X1' X2' = 1 := by
    rw [g.eval_eq_single_term (by grind [= disjoint_left,= mem_compl]) (empty_subset _) λ Z hZ hne =>
      hzero X1' (erase_subset u X1) h1'ne Z (by grind) (nonempty_iff_ne_empty.mpr hne) (Or.inl hX1'ne)]
    simp [hX1 X1' (erase_subset u X1) h1'ne]
  have he2 : g.eval (insert v X1') X2' = 0 := by rw [g.eval_incexc_empty (by grind [= disjoint_left,= mem_compl])];refine sum_eq_zero λ Z hZ => ?_;rw [insert_union,← union_insert,hzero X1' (erase_subset u X1) h1'ne (insert v Z) (by grind) ⟨v,by simp⟩ (Or.inl hX1'ne),mul_zero]
  have he3 : g.eval (insert u (insert v X1')) X2' = 1 := by
    rw [g.eval_eq_single_term (by grind [= disjoint_left,= mem_compl]) Subset.rfl λ Z hZ hZne => ?_]
    . rw [show insert u (insert v X1') ∪ X2' = X1 ∪ X2 by ext x;grind]
      have hc : #X2 = #X2' + 1 := (card_erase_add_one hv).symm;rw [hc,pow_succ] at hsign;linarith
    . rw [show insert u (insert v X1') ∪ Z = X1 ∪ insert v Z by ext x;grind]
      exact hzero X1 Subset.rfl ⟨u,hu⟩ (insert v Z) (by grind) ⟨v,by simp⟩
        (Or.inr λ e => hZne (by ext x;have := Finset.ext_iff.mp e x;grind))
  have hs := hg.sophie_conf (X := X1') (Y := X2') (u := u) (v := v) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl]) (by linarith) (by omega);omega
lemma czq {g : Counter G} (hg : g.IsGood) {u1 um1 : V}
    (hu1 : g.val {u1} = 1) (hum1 : g.val {um1} = -1) :
    g.val ∅ = 0 ∧
    (∀ S : Finset V,S.Nonempty -> Sᶜ.Nonempty -> ∃ x ∈ S,∃ y ∉ S,G.Adj x y) ∧
    (∀ u v : V,g.val {u} = 1 -> g.val {v} = 1 -> ¬ G.Adj u v) ∧
    (∀ u v : V,g.val {u} = -1 -> g.val {v} = -1 -> ¬ G.Adj u v) ∧
    ¬ ((∃ u v : V,g.val {u} = 1 /\ g.val {v} = 0 /\ G.Adj u v) ∧
       (∃ u v : V,g.val {u} = -1 /\ g.val {v} = 0 /\ G.Adj u v)) := by
  have h0 : g.val ∅ = 0 := by have h1 := hg.abs_sub_insert_left (X := ∅) (Y := ∅) (v := u1) (by grind) (by simp);have h2 := hg.abs_sub_insert_left (X := ∅) (Y := ∅) (v := um1) (by grind) (by simp);change |g.val ∅ - g.val {u1}| <= 1 at h1;change |g.val ∅ - g.val {um1}| <= 1 at h2;grind
  have hconn : ∀ S : Finset V,S.Nonempty -> Sᶜ.Nonempty -> ∃ x ∈ S,∃ y ∉ S,G.Adj x y := λ S hS hSc => by
    by_contra hno;push Not at hno
    have hstep : ∀ T : Finset V,T.Nonempty -> Tᶜ.Nonempty -> (∀ x ∈ T,∀ y ∉ T,¬ G.Adj x y) -> u1 ∈ T -> False := by
      intro T hT hTc hsep hu1T;have hf0 : cz0 G ∅ ∅ = 0 := (mul_eq_zero.mp h0).resolve_left g.sign_ne_zero;have hsep0 := czv (G := G) (S := T) (X := ∅) (Y := ∅) hsep;simp only [empty_inter,empty_union] at hsep0
      have hsing : ∀ x ∈ T,cz0 G {x} ∅ = cz0 G {x} Tᶜ * cz0 G ∅ T := λ x hxT => by
        simpa [show ({x} : Finset V) ∩ T = {x} by ext z;grind [= disjoint_left,= mem_compl],show ({x} : Finset V) ∩ Tᶜ = ∅ by ext z;grind [= disjoint_left,= mem_compl]] using
          czv (G := G) (S := T) (X := {x}) (Y := ∅) hsep
      have hfu1 : cz0 G {u1} ∅ = g.sign := by have : g.sign * cz0 G {u1} ∅ = 1 := hu1;rcases g.sign_eq with hs | hs <;> rw [hs] at this ⊢ <;> omega
      have hfum1 : cz0 G {um1} ∅ = -g.sign := by have : g.sign * cz0 G {um1} ∅ = -1 := hum1;rcases g.sign_eq with hs | hs <;> rw [hs] at this ⊢ <;> omega
      have hT_ne0 : cz0 G ∅ T ≠ 0 := λ h => by have := hsing u1 hu1T;rw [h,mul_zero] at this;exact g.sign_ne_zero (hfu1.symm.trans this)
      have hTc0 : cz0 G ∅ Tᶜ = 0 := (mul_eq_zero.mp (hsep0.symm.trans hf0)).resolve_right hT_ne0
      have hum1T : um1 ∈ T := by
        by_contra hnot;have hs := czv (G := G) (S := T) (X := {um1}) (Y := ∅) hsep
        have hm1 : ({um1} : Finset V) ∩ T = ∅ := by ext z;grind
        simp only [hm1,empty_inter,empty_union,hTc0,zero_mul] at hs;exact g.sign_ne_zero (by linarith)
      have hdiff : (cz0 G {u1} Tᶜ - cz0 G {um1} Tᶜ) * cz0 G ∅ T = 2 * g.sign := by have := hsing u1 hu1T;have := hsing um1 hum1T;linarith
      have hT_le : |cz0 G ∅ T| <= 1 := by rw [← g.abs_eval_eq];exact hg.1 ∅ T (by grind [= disjoint_left,= mem_compl]) (by simpa using hT)
      have hgood := hg.2 ∅ Tᶜ (by grind [= disjoint_left,= mem_compl]) (by simpa using hTc) u1 um1 (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl]);change |g.eval {u1} Tᶜ - g.eval {um1} Tᶜ| <= 1 at hgood
      rw [show |g.eval {u1} Tᶜ - g.eval {um1} Tᶜ| = |cz0 G {u1} Tᶜ - cz0 G {um1} Tᶜ| by
        simp only [Counter.eval];rw [← mul_sub,abs_mul,g.abs_sign,one_mul]] at hgood
      have hT_pm : cz0 G ∅ T = 1 \/ cz0 G ∅ T = -1 := by grind
      rcases g.sign_eq with hs | hs <;> rcases hT_pm with ht | ht <;> rw [hs,ht] at hdiff <;> grind
    by_cases hu1S : u1 ∈ S
    . exact hstep S hS hSc hno hu1S
    . exact hstep Sᶜ hSc (by simpa using hS) (λ x hx y hy hadj => hno y (by grind [= disjoint_left,= mem_compl]) x (by grind [= disjoint_left,= mem_compl]) hadj.symm) (by grind [= disjoint_left,= mem_compl])
  have hind : ∀ {h : Counter G},h.IsGood -> h.val ∅ = 0 -> ∀ u v,h.val {u} = 1 -> h.val {v} = 1 -> ¬ G.Adj u v :=
    λ {h} hh h0' u v hu hv hadj => by
      have hp := h.eval_pair_right (X := ∅) hadj.ne (notMem_empty u) (notMem_empty v);change h.eval ∅ {u,v} = h.val ∅ - h.val {u} - h.val {v} + h.val {u,v} at hp;have := h.val_eq_zero_of_adj (X := {u,v}) (by simp) (by simp) hadj;have := hh.1 ∅ {u,v} (by grind [= disjoint_left,= mem_compl]) ⟨u,by simp⟩;grind [= disjoint_left,= mem_compl]
  have hno_both : ¬ ((∃ u v,g.val {u} = 1 /\ g.val {v} = 0 /\ G.Adj u v) ∧
      (∃ u v,g.val {u} = -1 /\ g.val {v} = 0 /\ G.Adj u v)) := by
    rintro ⟨⟨a1,v1,ha1,hv1,hadj1⟩,⟨am1,vm1,ham1,hvm1,hadjm1⟩⟩
    have hpair : ∀ {h : Counter G},h.IsGood -> ∀ a b c,h.val {a} = 1 -> h.val {b} = 0 -> h.val {c} = -1 →
        G.Adj a b -> h.val {b,c} = -1 := λ {h} hh a b c ha hb hc hab => by
      have hbc : b ≠ c := by rintro rfl;omega
      have hne0 : h.val {b,c} ≠ 0 := λ hbc0 => by
        have hc_b : h.eval {c} {b} = -1 := by rw [h.eval_singleton_right (by grind),hc,hbc0];ring
        have ha_b : h.eval {a} {b} = 1 := by rw [h.eval_singleton_right (by grind),ha,h.val_eq_zero_of_adj (by simp) (by simp) hab.symm];ring
        have hg2 := hh.2 ∅ {b} (by grind [= disjoint_left,= mem_compl]) ⟨b,by simp⟩ a c (by simp [hab.ne]) (by simp [hbc.symm])
        change |h.eval {a} {b} - h.eval {c} {b}| <= 1 at hg2;grind
      have h1 := hh.neg.val_insert_of_one (X := {c}) (v := b) (by grind) (by simp [Counter.val_neg,hc]);simp only [Counter.val_neg] at h1;omega
    have hv1_am1 := hpair hg a1 v1 am1 ha1 hv1 ham1 hadj1
    have hvm1_a1 : g.val {vm1,a1} = 1 := by
      have := hpair hg.neg am1 vm1 a1 (by simp [Counter.val_neg,ham1]) (by simp [Counter.val_neg,hvm1])
        (by simp [Counter.val_neg,ha1]) hadjm1;simp only [Counter.val_neg] at this;omega
    have hne : a1 ≠ am1 /\ v1 ≠ am1 /\ vm1 ≠ a1 := ⟨by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega⟩
    have hv1_e : g.eval {v1} {a1,am1} = 1 := by
      rw [g.eval_pair_right hne.1 (by simp [hadj1.ne]) (by simp [hne.2.1.symm]),hv1,
        g.val_eq_zero_of_adj (by simp) (by simp) hadj1,pair_comm am1 v1,hv1_am1,
        g.val_eq_zero_of_adj (by simp) (by simp) hadj1];ring
    have hvm1_e : g.eval {vm1} {a1,am1} = -1 := by
      rw [g.eval_pair_right hne.1 (by simp [hne.2.2.symm]) (by simp [hadjm1.ne]),hvm1,
        pair_comm a1 vm1,hvm1_a1,g.val_eq_zero_of_adj (by simp) (by simp) hadjm1,
        g.val_eq_zero_of_adj (by simp) (by simp) hadjm1];ring
    have hg2 := hg.2 ∅ {a1,am1} (by grind [= disjoint_left,= mem_compl]) ⟨a1,by simp⟩ v1 vm1 (by simp [hadj1.ne.symm,hne.2.1]) (by simp [hne.2.2,hadjm1.ne.symm])
    change |g.eval {v1} {a1,am1} - g.eval {vm1} {a1,am1}| <= 1 at hg2;grind
  exact ⟨h0,hconn,hind hg h0,λ u v hu hv =>
    hind hg.neg (by simp [Counter.val_neg,h0]) u v (by simp [Counter.val_neg,hu]) (by simp [Counter.val_neg,hv]),hno_both⟩
lemma czJ {g : Counter G} (hg : g.IsGood) {u1 um1 : V}
    (hu1 : g.val {u1} = 1) (hum1 : g.val {um1} = -1)
    (hno_m1 : ∀ u v : V,g.val {u} = -1 -> g.val {v} = 0 -> ¬ G.Adj u v) : ∀ v : V,g.val {v} ≠ 0 := by
  classical
  rcases czq hg hu1 hum1 with ⟨h0,hconn,_,_,_⟩
  have hpart : ∀ v,g.val {v} = 0 →
      ((∀ u,g.val {u} = 1 -> g.val {v,u} = 1) /\ (∀ u,g.val {u} = -1 -> g.val {v,u} = 0)) ∨
      ((∀ u,g.val {u} = 1 -> g.val {v,u} = 0) /\ (∀ u,g.val {u} = -1 -> g.val {v,u} = -1)) := λ v hv => by
    have hpair : ∀ a b,g.val {a} = 1 -> g.val {b} = -1 →
        (g.val {v,a} = 1 /\ g.val {v,b} = 0) \/ (g.val {v,a} = 0 /\ g.val {v,b} = -1) := λ a b ha hb => by
      have hva : v ≠ a := by rintro rfl;omega
      have hvb : v ≠ b := by rintro rfl;omega
      have h1 := hg.val_insert_of_one (X := {a}) (v := v) (by grind) ha;have h2 := hg.neg.val_insert_of_one (X := {b}) (v := v) (by grind) (by simp [Counter.val_neg,hb]);simp only [Counter.val_neg] at h2
      have hnot1 : ¬ (g.val {v,a} = 1 /\ g.val {v,b} = -1) := λ ⟨hva1,hvb1⟩ => by
        have hg2 := hg.2 {v} ∅ (by grind [= disjoint_left,= mem_compl]) ⟨v,by simp⟩ a b (by simp [hva.symm]) (by simp [hvb.symm])
        change |g.val {a,v} - g.val {b,v}| <= 1 at hg2;rw [pair_comm a v,pair_comm b v] at hg2;grind
      have hnot0 : ¬ (g.val {v,a} = 0 /\ g.val {v,b} = 0) := λ ⟨hva0,hvb0⟩ => by
        have hg2 := hg.2 ∅ {v} (by grind [= disjoint_left,= mem_compl]) ⟨v,by simp⟩ a b (by simp [hva.symm]) (by simp [hvb.symm])
        change |g.eval {a} {v} - g.eval {b} {v}| <= 1 at hg2;rw [g.eval_singleton_right (by grind),g.eval_singleton_right (by grind)] at hg2;grind
      omega
    rcases hpair u1 um1 hu1 hum1 with ⟨_,_⟩ | ⟨_,_⟩
    . exact Or.inl ⟨λ a ha => by rcases hpair a um1 ha hum1 with ⟨_,_⟩ | ⟨_,_⟩ <;> omega,
        λ b hb => by rcases hpair u1 b hu1 hb with ⟨_,_⟩ | ⟨_,_⟩ <;> omega⟩
    . exact Or.inr ⟨λ a ha => by rcases hpair a um1 ha hum1 with ⟨_,_⟩ | ⟨_,_⟩ <;> omega,
        λ b hb => by rcases hpair u1 b hu1 hb with ⟨_,_⟩ | ⟨_,_⟩ <;> omega⟩
  let P1 : V -> Prop := λ v => g.val {v} = 0 /\ (∀ u,g.val {u} = 1 -> g.val {v,u} = 1) /\ (∀ u,g.val {u} = -1 -> g.val {v,u} = 0);let P2 : V -> Prop := λ v => g.val {v} = 0 /\ (∀ u,g.val {u} = 1 -> g.val {v,u} = 0) /\ (∀ u,g.val {u} = -1 -> g.val {v,u} = -1)
  have hnoP1 : ∀ v,¬ P1 v := λ v0 hv0 => by
    rcases hconn (univ.filter P1) ⟨v0,mem_filter.mpr ⟨mem_univ _,hv0⟩⟩
      ⟨u1,mem_compl.mpr λ h => by have := (mem_filter.mp h).2.1;omega⟩ with ⟨b1,hb1,b2,hb2n,hadj12⟩
    have hb1' := (mem_filter.mp hb1).2
    have hb2v : g.val {b2} = 0 := by
      have := hg.abs_val_le_one (X := {b2}) ⟨b2,by simp⟩
      by_cases h1 : g.val {b2} = 1
      . have := hb1'.2.1 b2 h1;have := g.val_eq_zero_of_adj (X := {b1,b2}) (by simp) (by simp) hadj12;omega
      . by_cases hm1 : g.val {b2} = -1;· exact absurd hadj12.symm (hno_m1 b2 b1 hm1 hb1'.1)
        . grind
    have hb2' : P2 b2 := (hpart b2 hb2v).elim (λ h => absurd (mem_filter.mpr ⟨mem_univ _,hb2v,h⟩) hb2n) (λ h => ⟨hb2v,h⟩)
    rcases hconn (univ.filter λ v => g.val {v} = -1) ⟨um1,mem_filter.mpr ⟨mem_univ _,hum1⟩⟩
      ⟨u1,mem_compl.mpr λ h => by have := (mem_filter.mp h).2;omega⟩ with ⟨am1,ham1,a1,ha1n,hadj_a⟩
    have ham1v := (mem_filter.mp ham1).2
    have ha1v : g.val {a1} = 1 := by
      have := hg.abs_val_le_one (X := {a1}) ⟨a1,by simp⟩
      have : g.val {a1} ≠ -1 := λ h => ha1n (mem_filter.mpr ⟨mem_univ _,h⟩);have : g.val {a1} ≠ 0 := λ h => hno_m1 am1 a1 ham1v h hadj_a
      grind
    have hne : b1 ≠ a1 /\ b1 ≠ am1 /\ b2 ≠ a1 /\ b2 ≠ am1 := ⟨by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega⟩
    have hb1e : g.eval {b1} {a1,am1} = -1 := by
      rw [g.eval_pair_right hadj_a.ne.symm (by simp [hne.1.symm]) (by simp [hne.2.1.symm]),hb1'.1,
        pair_comm a1 b1,hb1'.2.1 a1 ha1v,pair_comm am1 b1,hb1'.2.2 am1 ham1v,g.val_eq_zero_of_adj (by simp) (by simp) hadj_a.symm];ring
    have hb2e : g.eval {b2} {a1,am1} = 1 := by
      rw [g.eval_pair_right hadj_a.ne.symm (by simp [hne.2.2.1.symm]) (by simp [hne.2.2.2.symm]),hb2'.1,
        pair_comm a1 b2,hb2'.2.1 a1 ha1v,pair_comm am1 b2,hb2'.2.2 am1 ham1v,g.val_eq_zero_of_adj (by simp) (by simp) hadj_a.symm];ring
    have hg2 := hg.2 ∅ {a1,am1} (by grind [= disjoint_left,= mem_compl]) ⟨a1,by simp⟩ b1 b2 (by simp [hne.1,hne.2.1]) (by simp [hne.2.2.1,hne.2.2.2])
    change |g.eval {b1} {a1,am1} - g.eval {b2} {a1,am1}| <= 1 at hg2;grind
  have hnoP2 : ∀ v,¬ P2 v := λ v0 hv0 => by
    rcases hconn (univ.filter P2) ⟨v0,mem_filter.mpr ⟨mem_univ _,hv0⟩⟩
      ⟨u1,mem_compl.mpr λ h => by have := (mem_filter.mp h).2.1;omega⟩ with ⟨v,hv,a1,ha1n,hadj⟩
    have hv' := (mem_filter.mp hv).2
    have ha1v : g.val {a1} = 1 := by
      have := hg.abs_val_le_one (X := {a1}) ⟨a1,by simp⟩
      by_cases h0' : g.val {a1} = 0
      . exact (hpart a1 h0').elim (λ h => absurd ⟨h0',h⟩ (hnoP1 a1)) (λ h => absurd (mem_filter.mpr ⟨mem_univ _,h0',h⟩) ha1n)
      . by_cases hm1 : g.val {a1} = -1;· exact absurd hadj.symm (hno_m1 a1 v hm1 hv'.1)
        . grind
    have hum1_a1 : um1 ≠ a1 := by rintro rfl;omega
    have h0a : g.eval ∅ {a1} = -1 := by rw [g.eval_singleton_right (notMem_empty a1)];change g.val ∅ - g.val {a1} = -1;linarith
    have hva : g.eval {v} {a1} = 0 := by rw [g.eval_singleton_right (by simp [hadj.ne.symm]),hv'.1,g.val_eq_zero_of_adj (by simp) (by simp) hadj.symm];ring
    have hvua : g.eval {um1,v} {a1} = -1 := by
      rw [g.eval_singleton_right (by simp [hum1_a1.symm,hadj.ne.symm]),pair_comm um1 v,hv'.2.2 um1 hum1,
        g.val_eq_zero_of_adj (by simp) (by simp) hadj.symm];ring
    have hs := hg.sophie_conf (X := ∅) (Y := {a1}) (u := um1) (v := v) (by grind [= disjoint_left,= mem_compl]) (by simp [hum1_a1]) (by simp [hadj.ne])
      (by change g.eval ∅ {a1} = g.eval {um1,v} {a1};linarith) (by omega)
    change g.eval ∅ {a1} = g.eval {v} {a1} at hs;omega
  exact λ v hv0 => (hpart v hv0).elim (λ h => hnoP1 v ⟨hv0,h⟩) (λ h => hnoP2 v ⟨hv0,h⟩)
lemma czu {g : Counter G} (hg : g.IsGood) {u1 um1 : V}
    (hu1 : g.val {u1} = 1) (hum1 : g.val {um1} = -1) (hno0 : ∀ v : V,g.val {v} ≠ 0) :
    ∀ v : V,g.val {v} = 1 -> ∃ w1 w2 : V,w1 ≠ w2 /\ G.Adj v w1 /\ G.Adj v w2 := by
  rcases czq hg hu1 hum1 with ⟨h0,hconn,hind1,hindm1,_⟩
  have hdich : ∀ x,g.val {x} = 1 \/ g.val {x} = -1 := λ x => by
    have := hg.abs_val_le_one (X := {x}) ⟨x,by simp⟩;have := hno0 x;grind
  intro v hv;rcases hconn {v} ⟨v,by simp⟩ ⟨um1,by simp only [mem_compl,mem_singleton];rintro rfl;omega⟩ with ⟨v',hv',u,_,hadj⟩
  rw [mem_singleton] at hv';subst v';have huv : g.val {u} = -1 := (hdich u).resolve_left λ h1 => hind1 v u hv h1 hadj
  have hex : ({v,u} : Finset V)ᶜ.Nonempty := by
    by_contra he;rw [not_nonempty_iff_eq_empty] at he;have huniv : ({v,u} : Finset V) = univ := by ext x;have := Finset.ext_iff.mp he x;grind [= disjoint_left,= mem_compl]
    refine g.eval_empty_univ_ne_zero ?_;rw [← huniv,g.eval_pair_right hadj.ne (notMem_empty v) (notMem_empty u)];change g.val ∅ - g.val {v} - g.val {u} + g.val {v,u} = 0;rw [h0,hv,huv,g.val_eq_zero_of_adj (by simp) (by simp) hadj];ring
  by_cases h2 : ∃ w,w ≠ u /\ G.Adj v w
  . rcases h2 with ⟨w,hwu,hvw⟩;exact ⟨u,w,hwu.symm,hadj,hvw⟩
  . push Not at h2
    rcases hconn {v,u} ⟨v,by simp⟩ hex with ⟨a,ha,b,hbn,hab⟩
    have hau : a = u := (mem_insert.mp ha).elim (λ h => absurd (h ▸ hab) (h2 b (by grind))) mem_singleton.mp;subst a;have hbv : g.val {b} = 1 := (hdich b).resolve_right λ hm1 => hindm1 u b huv hm1 hab
    rcases g.exists_adj_of_eval_ne_zero (X := {b}) (Y := ∅) (v := v) (by grind [= disjoint_left,= mem_compl])
      (by change g.val {b} ≠ 0;omega) (by grind) (notMem_empty v)
      (λ x hx => by rw [mem_singleton.mp hx];exact hind1 b v hbv hv) with ⟨w,_,_,hwNb,hvw⟩
    exact ⟨u,w,λ h => hwNb b (mem_singleton_self b) (h ▸ hab.symm),hadj,hvw⟩
lemma czn {g : Counter G} (hg : g.IsGood) {u1 um1 : V}
    (hu1 : g.val {u1} = 1) (hum1 : g.val {um1} = -1) (hno0 : ∀ v : V,g.val {v} ≠ 0) :
    let A1 := univ.filter (λ v => g.val {v} = 1)
    ∃ k : ℕ,∃ P : Finset (Finset V),3 <= k /\ Odd k /\ 2 <= #P ∧
      (∀ B ⊆ A1,B.Nonempty -> #B < k -> g.val B = 1) ∧
      IsPart A1 P (A1.powerset.filter λ B => #B = k /\ g.val B = 0) := by
  classical
  rcases czq hg hu1 hum1 with ⟨h0,_,hind1,hindm1,_⟩;let A1 : Finset V := univ.filter (λ v => g.val {v} = 1)
  have hdich : ∀ v,g.val {v} = 1 \/ g.val {v} = -1 := λ v => by
    have := hg.abs_val_le_one (X := {v}) ⟨v,by simp⟩;have := hno0 v;grind
  have hdeg1 := czu hg hu1 hum1 hno0
  have hdegm1 : ∀ v,g.val {v} = -1 -> ∃ w1 w2,w1 ≠ w2 /\ G.Adj v w1 /\ G.Adj v w2 := λ v hv =>
    czu hg.neg (u1 := um1) (um1 := u1) (by simp [Counter.val_neg,hum1])
      (by simp [Counter.val_neg,hu1]) (λ x => by simp [Counter.val_neg];exact hno0 x) v (by simp [Counter.val_neg,hv])
  have hex_other : ∀ y,g.val {y} = -1 -> ∃ z ∈ A1.erase u1,G.Adj y z := λ y hy => by
    rcases hdegm1 y hy with ⟨a,b,hab,hya,hyb⟩
    by_cases ha : a = u1
    . exact ⟨b,mem_erase.mpr ⟨by grind,mem_filter.mpr ⟨mem_univ _,(hdich b).resolve_right λ h => hindm1 y b hy h hyb⟩⟩,hyb⟩
    . exact ⟨a,mem_erase.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,(hdich a).resolve_right λ h => hindm1 y a hy h hya⟩⟩,hya⟩
  have hex_zero : ∃ k,∃ B ⊆ A1,B.Nonempty /\ #B = k /\ g.val B ≠ 1 := by
    let X := A1.erase u1;rcases hdeg1 u1 hu1 with ⟨w,_,_,hu1w,_⟩;rcases hex_other w ((hdich w).resolve_left λ h => hind1 u1 w hu1 h hu1w) with ⟨z,hzX,_⟩
    have hX0 : g.val X = 0 := by
      by_contra hnz
      rcases g.exists_adj_of_eval_ne_zero (X := X) (Y := ∅) (v := u1) (by grind [= disjoint_left,= mem_compl]) hnz (by grind [= disjoint_left,= mem_compl]) (notMem_empty u1)
        (λ x hx => hind1 x u1 (mem_filter.mp (mem_of_mem_erase hx)).2 hu1) with ⟨y,_,_,hyNX,hu1y⟩
      rcases hex_other y ((hdich y).resolve_left λ h => hind1 u1 y hu1 h hu1y) with ⟨z',hz',hyz'⟩;exact hyNX z' hz' hyz'.symm
    exact ⟨#X,X,erase_subset u1 A1,⟨z,hzX⟩,rfl,by omega⟩
  let k := Nat.find hex_zero;rcases Nat.find_spec hex_zero with ⟨B0,hB0A,hB0ne,hB0c,hB0ne1⟩
  have hmin : ∀ B ⊆ A1,B.Nonempty -> #B < k -> g.val B = 1 := λ B hBA hne hlt => by
    by_contra h;exact Nat.find_min hex_zero hlt ⟨B,hBA,hne,rfl,h⟩
  have hk2 : 2 <= k := by
    by_contra hlt;have hk1 : #B0 = 1 := by have := card_pos.mpr hB0ne;omega
    rcases card_eq_one.mp hk1 with ⟨v,rfl⟩;exact hB0ne1 (mem_filter.mp (hB0A (mem_singleton_self v))).2
  have hB0_0 : g.val B0 = 0 := by
    rcases hB0ne with ⟨v,hv⟩
    exact (hg.val_of_erase_one hv (hmin _ (by grind) (card_pos.mp (by rw [card_erase_of_mem hv];omega))
      (by rw [card_erase_of_mem hv];omega))).resolve_right hB0ne1
  have hk_odd : Odd k := by
    have hz := g.eval_zerosum_two (X := ∅) (Y := B0) (Z1 := ∅) (Z2 := B0) (by grind) hB0ne
      (empty_subset _) Subset.rfl hB0ne.ne_empty.symm 1 λ Z hZ h0' hneB => by
        rw [empty_union];exact hmin Z (by grind) (nonempty_iff_ne_empty.mpr h0')
          (by have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZ,hneB⟩);omega)
    have hle := hg.1 ∅ B0 (by grind) (by simpa using hB0ne);rw [hz,card_empty,pow_zero,empty_union,empty_union,h0,hB0_0,hB0c] at hle
    rcases Nat.even_or_odd k with he | ho;· rw [Even.neg_one_pow he] at hle;norm_num at hle
    . exact ho
  have hk3 : 3 <= k := by rcases hk_odd with ⟨m,hm⟩;omega
  let ℋ := A1.powerset.filter λ B => #B = k /\ g.val B = 0
  rcases czo (D := A1) (ℋ := ℋ) (k := k)
    (λ B hB => ⟨mem_powerset.mp (mem_filter.mp hB).1,(mem_filter.mp hB).2.1⟩)
    (λ X hXA hXc ⟨B,hBH,hBX⟩ => by
      have hev : Even (k - 1) := by rcases hk_odd with ⟨m,hm⟩;exact ⟨m,by omega⟩
      rcases czy hg hk2 (by omega) (by rw [h0,Even.neg_one_pow hev];ring) hmin
        hXA hXc hBX (mem_filter.mp hBH).2.1 (mem_filter.mp hBH).2.2 with ⟨B',hB'X,hB'ne,hB'c,hB'0⟩
      exact ⟨B,hBH,B',mem_filter.mpr ⟨mem_powerset.mpr (by grind),hB'c,hB'0⟩,hB'ne.symm,hBX,hB'X⟩) with ⟨P,hP⟩
  have hP2 : 2 <= #P := by
    rcases one_lt_card.mp (by omega : 1 < #B0) with ⟨a,ha,b,hb,hab⟩;rcases hP.2.1 a (hB0A ha) with ⟨pa,hpa,hapa⟩;rcases hP.2.1 b (hB0A hb) with ⟨pb,hpb,hbpb⟩
    exact one_lt_card.mpr ⟨pa,hpa,pb,hpb,λ e => ((hP.2.2.2 a (hB0A ha) b (hB0A hb) hab).mp ⟨pa,hpa,hapa,e ▸ hbpb⟩)
      ⟨B0,mem_filter.mpr ⟨mem_powerset.mpr hB0A,hB0c,hB0_0⟩,ha,hb⟩⟩
  exact ⟨k,P,hk3,hk_odd,hP2,hmin,hP⟩
lemma czM {g : Counter G} (hg : g.IsGood) {B1 Bm1 : Finset V} (hd : Disjoint B1 Bm1)
    (hB1 : ∀ Z ⊆ B1,Z.Nonempty -> Z ≠ B1 -> g.val Z = 1)
    (hBm1 : ∀ Z ⊆ Bm1,Z.Nonempty -> Z ≠ Bm1 -> g.val Z = -1) :
    ∀ X1 ⊆ B1,X1.Nonempty -> X1 ≠ B1 -> ∀ X2 ⊆ Bm1,X2.Nonempty -> X2 ≠ Bm1 -> g.val (X1 ∪ X2) = 0 := by
  classical
  have hpos : ∀ {h : Counter G} {P1 P2 X1 X2 : Finset V},h.IsGood -> Disjoint P1 P2 →
      X1 ⊆ P1 -> X1.Nonempty -> X1 ≠ P1 -> X2 ⊆ P2 -> X2.Nonempty -> X2 ≠ P2 →
      (∀ Z ⊆ P1,Z.Nonempty -> Z ≠ P1 -> h.val Z = 1) -> (∀ Z ⊆ P2,Z.Nonempty -> Z ≠ P2 -> h.val Z = -1) →
      (∀ A ⊆ X1,A.Nonempty -> ∀ B ⊆ X2,B.Nonempty -> (A ≠ X1 \/ B ≠ X2) -> h.val (A ∪ B) = 0) →
      h.val (X1 ∪ X2) = 1 -> False := λ {h P1 P2 X1 X2} hh hPd h1P h1ne h1neP h2P h2ne h2neP hP1 hP2 hzero hval1 => by
    have hX1_ev : Even #X1 := by
      have hev := h.eval_eq_two_terms (X := X2) (Y := X1) (by grind) (empty_subset _) Subset.rfl h1ne.ne_empty.symm
        λ Z hZ h0 hne => by rw [union_comm];exact hzero Z hZ (nonempty_iff_ne_empty.mpr h0) X2 Subset.rfl h2ne (Or.inl hne)
      have hle := hh.1 X2 X1 (by grind) (h2ne.mono subset_union_left);rw [hev,card_empty,pow_zero,union_empty,one_mul,hP2 X2 h2P h2ne h2neP,union_comm X2 X1,hval1,mul_one] at hle;rcases Nat.even_or_odd #X1 with he | ho;exact he;rw [Odd.neg_one_pow ho] at hle;norm_num at hle
    exact czA hh (by grind) (by have := card_pos.mpr h1ne;rcases hX1_ev with ⟨m,hm⟩;omega) h2ne
      (λ Z hZ hne => hP1 Z (by grind) hne (by grind)) hzero (by omega)
  by_contra hbad;push Not at hbad
  have hex : ∃ s,∃ X1 ⊆ B1,X1.Nonempty /\ X1 ≠ B1 /\ ∃ X2 ⊆ Bm1,X2.Nonempty /\ X2 ≠ Bm1 ∧
      #X1 + #X2 = s /\ g.val (X1 ∪ X2) ≠ 0 := by
    rcases hbad with ⟨X1,h1,h2,h3,X2,h4,h5,h6,h7⟩;exact ⟨#X1 + #X2,X1,h1,h2,h3,X2,h4,h5,h6,rfl,h7⟩
  let s0 := Nat.find hex;rcases Nat.find_spec hex with ⟨X1,h1,h2,h3,X2,h4,h5,h6,hs0,hnz⟩
  have hzero : ∀ A ⊆ X1,A.Nonempty -> ∀ B ⊆ X2,B.Nonempty -> (A ≠ X1 \/ B ≠ X2) -> g.val (A ∪ B) = 0 :=
    λ A hAX hAne B hBX hBne hne => by
      by_contra h;have hlt : #A + #B < s0 := by
        have := card_le_card hAX;have := card_le_card hBX;rcases hne with e | e
        . have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAX,e⟩);omega
        . have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBX,e⟩);omega
      exact Nat.find_min hex hlt ⟨A,by grind,hAne,by grind,B,by grind,hBne,by grind,rfl,h⟩
  have hle := hg.abs_val_le_one (X := X1 ∪ X2) (h2.mono subset_union_left);rw [abs_le] at hle
  by_cases hv : g.val (X1 ∪ X2) = 1
  . exact hpos hg hd h1 h2 h3 h4 h5 h6 hB1 hBm1 hzero hv
  . exact hpos hg.neg hd.symm h4 h5 h6 h1 h2 h3
      (λ Z a b c => by simp [Counter.val_neg,hBm1 Z a b c]) (λ Z a b c => by simp [Counter.val_neg,hB1 Z a b c])
      (λ A hA hAne B hB hBne hne => by simp only [Counter.val_neg,neg_eq_zero,union_comm A B];exact hzero B hB hBne A hA hAne hne.symm)
      (by simp [Counter.val_neg,union_comm X2 X1];omega)
lemma czB {g : Counter G} (hg : g.IsGood) {B1 Bm1 C1 Cm1 : Finset V} {s1 s2 : ℤ}
    (hB_disj : Disjoint B1 Bm1) (hs1 : s1 = 1 \/ s1 = -1) (hs2 : s2 = 1 \/ s2 = -1)
    (hstep6 : ∀ X1 ⊆ B1,X1.Nonempty -> X1 ≠ B1 -> ∀ X2 ⊆ Bm1,X2.Nonempty -> X2 ≠ Bm1 -> g.val (X1 ∪ X2) = 0)
    (hC1_sub : C1 ⊆ B1) (hCm1_sub : Cm1 ⊆ Bm1) (hC1_ne : C1.Nonempty) (hCm1_ne : Cm1.Nonempty)
    (hC1_neB : C1 ≠ B1) (hCm1_neB : Cm1 ≠ Bm1)
    (hC1_val : g.val (C1 ∪ Bm1) = s1) (hCm1_val : g.val (Cm1 ∪ B1) = s2)
    (hC1_max : ∀ M ⊆ B1,C1 ⊂ M -> g.val (M ∪ Bm1) = 0)
    (hCm1_max : ∀ M ⊆ Bm1,Cm1 ⊂ M -> g.val (M ∪ B1) = 0) : False := by
  classical
  let D1 := B1 \ C1;let Dm1 := Bm1 \ Cm1;let C := C1 ∪ Cm1;let D := D1 ∪ Dm1;have hD1_ne : D1.Nonempty := sdiff_nonempty.mpr λ h => hC1_neB (Subset.antisymm hC1_sub h);have hDm1_ne : Dm1.Nonempty := sdiff_nonempty.mpr λ h => hCm1_neB (Subset.antisymm hCm1_sub h);have hD12 : Disjoint D1 Dm1 := by grind [= disjoint_left,= mem_compl]
  have hDne : D1 ≠ Dm1 := λ e => by rcases hD1_ne with ⟨x,hx⟩;grind
  have hCZ : ∀ Z ⊆ D,Z ≠ D1 -> Z ≠ Dm1 -> g.val (C ∪ Z) = 0 := λ Z hZD hne1 hne2 => by
    let Z1 := Z ∩ D1;let Z2 := Z ∩ Dm1;rw [show C ∪ Z = (C1 ∪ Z1) ∪ (Cm1 ∪ Z2) by ext x;grind]
    by_cases h1 : C1 ∪ Z1 = B1
    . have hZ1 : Z1 = D1 := by ext x;have := Finset.ext_iff.mp h1 x;grind
      rw [h1,union_comm];exact hCm1_max _ (by grind) (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,λ e => hne1 (by
        ext x;have := Finset.ext_iff.mp e x;have := Finset.ext_iff.mp hZ1 x;grind)⟩)
    . by_cases h2 : Cm1 ∪ Z2 = Bm1
      . have hZ2 : Z2 = Dm1 := by ext x;have := Finset.ext_iff.mp h2 x;grind
        rw [h2];exact hC1_max _ (by grind) (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,λ e => hne2 (by
          ext x;have := Finset.ext_iff.mp e x;have := Finset.ext_iff.mp hZ2 x;grind)⟩)
      . exact hstep6 _ (by grind) (hC1_ne.mono subset_union_left) h1 _ (by grind) (hCm1_ne.mono subset_union_left) h2
  have hCD_eval : g.eval C D = (-1 : ℤ) ^ #D1 * s2 + (-1 : ℤ) ^ #Dm1 * s1 := by
    rw [g.eval_eq_two_terms (by grind [= disjoint_left,= mem_compl]) subset_union_left subset_union_right hDne hCZ,
      show C ∪ D1 = Cm1 ∪ B1 by ext x;grind,show C ∪ Dm1 = C1 ∪ Bm1 by ext x;grind,hCm1_val,hC1_val]
  have hopp : (-1 : ℤ) ^ #D1 * s2 = -((-1 : ℤ) ^ #Dm1 * s1) := by
    have hle := hg.1 C D (by grind [= disjoint_left,= mem_compl]) (hC1_ne.mono (by grind [= disjoint_left,= mem_compl]));have h1 : |(-1 : ℤ) ^ #D1 * s2| = 1 := by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];rcases hs2 with rfl | rfl <;> simp
    have h2 : |(-1 : ℤ) ^ #Dm1 * s1| = 1 := by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];rcases hs1 with rfl | rfl <;> simp
    rw [hCD_eval,abs_le] at hle;rw [abs_eq (by norm_num : (0 : ℤ) <= 1)] at h1 h2;omega
  rcases hD1_ne with ⟨u0,hu0⟩;rcases hDm1_ne with ⟨v0,hv0⟩;let W := D1.erase u0 ∪ Dm1.erase v0;have hWD : W ⊆ D := union_subset_union (erase_subset u0 D1) (erase_subset v0 Dm1);have hCD : Disjoint C D := by grind [= disjoint_left,= mem_compl]
  have hCW : Disjoint C W := disjoint_of_subset_right hWD hCD;have hu0W : u0 ∉ W := by simp only [W,mem_union,mem_erase,not_or,not_and];exact ⟨λ h _ => h rfl,λ _ h => disjoint_left.mp hD12 hu0 h⟩
  have hv0W : v0 ∉ W := by simp only [W,mem_union,mem_erase,not_or,not_and];exact ⟨λ _ h => disjoint_right.mp hD12 hv0 h,λ h _ => h rfl⟩
  have hu0e : g.eval (insert u0 C) W = -((-1 : ℤ) ^ #D1 * s2) := by
    rw [g.eval_eq_single_term (disjoint_insert_left.mpr ⟨hu0W,hCW⟩) subset_union_left λ Z hZW hZne => by
      rw [insert_union,← union_insert]
      exact hCZ _ (insert_subset (mem_union_left Dm1 hu0) (Subset.trans hZW hWD))
        (λ e => hZne (by rw [← e,erase_insert (λ h => hu0W (hZW h))]))
        (λ e => disjoint_left.mp hD12 hu0 (e ▸ mem_insert_self u0 Z))]
    rw [show insert u0 C ∪ D1.erase u0 = Cm1 ∪ B1 by rw [insert_union,← union_insert,insert_erase hu0];dsimp only [C];rw [union_comm C1 Cm1,union_assoc,union_sdiff_of_subset hC1_sub],
      hCm1_val,(card_erase_add_one hu0).symm,pow_succ];ring
  have hv0e : g.eval (insert v0 C) W = -((-1 : ℤ) ^ #Dm1 * s1) := by
    rw [g.eval_eq_single_term (disjoint_insert_left.mpr ⟨hv0W,hCW⟩) subset_union_right λ Z hZW hZne => by
      rw [insert_union,← union_insert]
      exact hCZ _ (insert_subset (mem_union_right D1 hv0) (Subset.trans hZW hWD))
        (λ e => disjoint_right.mp hD12 hv0 (e ▸ mem_insert_self v0 Z))
        (λ e => hZne (by rw [← e,erase_insert (λ h => hv0W (hZW h))]))]
    rw [show insert v0 C ∪ Dm1.erase v0 = C1 ∪ Bm1 by rw [insert_union,← union_insert,insert_erase hv0];dsimp only [C];rw [union_assoc,union_sdiff_of_subset hCm1_sub],
      hC1_val,(card_erase_add_one hv0).symm,pow_succ];ring
  have hg2 := hg.2 C W hCW (hC1_ne.mono (Subset.trans subset_union_left subset_union_left)) u0 v0
    (by simp [disjoint_right.mp hCD (mem_union_left Dm1 hu0),hu0W])
    (by simp [disjoint_right.mp hCD (mem_union_right D1 hv0),hv0W])
  have hp : |(-1 : ℤ) ^ #Dm1 * s1| = 1 := by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];rcases hs1 with rfl | rfl <;> simp
  rw [hu0e,hv0e,hopp,abs_le] at hg2;rw [abs_eq (by norm_num : (0 : ℤ) <= 1)] at hp;omega
lemma cz6 {g : Counter G} (hg : g.IsGood) {B1 B2 C1 : Finset V}
    (hdisjB : Disjoint B1 B2) (hB2_ne : B2.Nonempty) (hB1_zero : g.val B1 = 0)
    (hB1_sub : ∀ Z ⊆ B1,Z.Nonempty -> Z ≠ B1 -> g.val Z = 1)
    (hstep6 : ∀ X1 ⊆ B1,X1.Nonempty -> X1 ≠ B1 -> ∀ X2 ⊆ B2,X2.Nonempty -> X2 ≠ B2 -> g.val (X1 ∪ X2) = 0)
    (hC1_sub : C1 ⊆ B1) (hC1_ne : C1.Nonempty) (hC1_card : #C1 + 2 <= #B1)
    (hC1_sign : (-1 : ℤ) ^ #B2 * g.val (C1 ∪ B2) = -1)
    (hC1_max : ∀ M ⊆ B1,C1 ⊂ M -> g.val (M ∪ B2) = 0)
    (hB2_empty : ∀ M ⊆ B2,M.Nonempty -> g.val (M ∪ B1) = 0) : False := by
  classical
  let D1 := B1 \ C1;have hD1c : 2 <= #D1 := by rw [card_sdiff_of_subset hC1_sub];omega
  have hD1ne : D1.Nonempty := card_pos.mp (by omega)
  have hD1_odd : Odd #D1 := by
    have hev := g.eval_incexc_empty (X := C1) (Y := B2 ∪ D1) (by grind [= disjoint_left,= mem_compl]);have hB2n : B2 ∉ D1.powerset := λ h => by rcases hB2_ne with ⟨x,hx⟩;grind [= disjoint_left,= mem_compl]
    rw [← sum_subset (insert_subset (mem_powerset.mpr subset_union_left) (powerset_mono.mpr subset_union_right)) λ Z hZ hZn => ?_,sum_insert hB2n] at hev
    . have hsum := cz9 hD1ne (λ Z => g.val (C1 ∪ Z)) 1 (by rw [show C1 ∪ D1 = B1 by ext x;grind];exact hB1_zero)
        λ Z hZ hne => hB1_sub _ (by grind) (hC1_ne.mono subset_union_left) λ e => hne (by ext x;have := Finset.ext_iff.mp e x;grind)
      have hle := hg.1 C1 (B2 ∪ D1) (by grind [= disjoint_left,= mem_compl]) (hC1_ne.mono subset_union_left);rw [hev,hsum,mul_one,hC1_sign] at hle
      rcases Nat.even_or_odd #D1 with he | ho;· rw [Even.neg_one_pow he] at hle;norm_num at hle
      . exact ho
    . let Z1 := Z ∩ D1;let Z2 := Z ∩ B2;have hZeq : Z = Z1 ∪ Z2 := cz3 (by rw [union_comm];exact mem_powerset.mp hZ)
      have hZ2ne : Z2.Nonempty := nonempty_iff_ne_empty.mpr λ he =>
        hZn (mem_insert_of_mem (mem_powerset.mpr (by rw [hZeq,he,union_empty];exact inter_subset_right)))
      rw [show C1 ∪ Z = (C1 ∪ Z1) ∪ Z2 by rw [hZeq,union_assoc]]
      have h1s : C1 ∪ Z1 ⊆ B1 := union_subset hC1_sub (Subset.trans inter_subset_right sdiff_subset)
      by_cases e2 : Z2 = B2
      . have hZ1ne : Z1.Nonempty := nonempty_iff_ne_empty.mpr λ he => hZn (by simp [hZeq,he,e2])
        rw [e2,hC1_max _ h1s (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,λ e => by
          rcases hZ1ne with ⟨x,hx⟩;exact disjoint_left.mp disjoint_sdiff (e.symm ▸ mem_union_right C1 hx) (mem_inter.mp hx).2⟩),mul_zero]
      . by_cases e1 : C1 ∪ Z1 = B1
        . rw [e1,union_comm,hB2_empty Z2 inter_subset_right hZ2ne,mul_zero]
        . rw [hstep6 _ h1s (hC1_ne.mono subset_union_left) e1 Z2 inter_subset_right hZ2ne e2,mul_zero]
  rcases hD1ne with ⟨u,hu⟩;rcases hB2_ne with ⟨v,hv⟩;let D1' := D1.erase u;let B2' := B2.erase v;let W := D1' ∪ B2';have hD1'ne : D1'.Nonempty := card_pos.mp (by rw [card_erase_of_mem hu];omega)
  have hue : g.eval (insert u C1) W = -1 := by
    rw [g.eval_incexc_empty (by grind [= disjoint_left,= mem_compl]),← sum_subset (powerset_mono.mpr subset_union_left) λ Z hZ hZn => ?_]
    . have hev : Even #D1' := by rw [card_erase_of_mem hu];rcases hD1_odd with ⟨m,hm⟩;exact ⟨m,by omega⟩
      rw [cz9 hD1'ne (λ Z => g.val (insert u C1 ∪ Z)) 1
        (by rw [show insert u C1 ∪ D1' = B1 by ext x;grind];exact hB1_zero)
        (λ Z hZ hne => hB1_sub _ (union_subset (insert_subset (sdiff_subset hu) hC1_sub) (Subset.trans hZ (Subset.trans (erase_subset u D1) sdiff_subset)))
          ⟨u,by simp⟩ λ e => hne (by ext x;have := Finset.ext_iff.mp e x;grind)),
        Even.neg_one_pow hev];ring
    . let Z1 := Z ∩ D1';let Z2 := Z ∩ B2';have hZeq : Z = Z1 ∪ Z2 := cz3 (mem_powerset.mp hZ)
      have hZ2ne : Z2.Nonempty := nonempty_iff_ne_empty.mpr λ he =>
        hZn (mem_powerset.mpr (by rw [hZeq,he,union_empty];exact inter_subset_right))
      rw [show insert u C1 ∪ Z = (insert u C1 ∪ Z1) ∪ Z2 by rw [hZeq,union_assoc]]
      by_cases e1 : insert u C1 ∪ Z1 = B1
      . rw [e1,union_comm,hB2_empty Z2 (Subset.trans inter_subset_right (erase_subset v B2)) hZ2ne,mul_zero]
      . rw [hstep6 _ (union_subset (insert_subset (sdiff_subset hu) hC1_sub) (Subset.trans inter_subset_right (Subset.trans (erase_subset u D1) sdiff_subset)))
          ⟨u,by simp⟩ e1 Z2 (Subset.trans inter_subset_right (erase_subset v B2)) hZ2ne (λ e => notMem_erase v B2 (mem_inter.mp (e ▸ hv)).2),mul_zero]
  have hC1W : Disjoint C1 W := disjoint_union_right.mpr
    ⟨disjoint_of_subset_right (erase_subset u D1) disjoint_sdiff,disjoint_of_subset_right (erase_subset v B2) (disjoint_of_subset_left hC1_sub hdisjB)⟩
  have hD1B2 : Disjoint D1 B2 := disjoint_of_subset_left sdiff_subset hdisjB;have huW : u ∉ W := by simp only [W,D1',B2',mem_union,mem_erase,not_or,not_and];exact ⟨λ h _ => h rfl,λ _ h => disjoint_left.mp hD1B2 hu h⟩
  have hvW : v ∉ W := by simp only [W,D1',B2',mem_union,mem_erase,not_or,not_and];exact ⟨λ _ h => disjoint_right.mp hD1B2 hv h,λ h _ => h rfl⟩
  have hve : g.eval (insert v C1) W = 1 := by
    rw [g.eval_eq_single_term (disjoint_insert_left.mpr ⟨hvW,hC1W⟩) subset_union_right λ Z hZW hZne => ?_]
    . rw [show insert v C1 ∪ B2' = C1 ∪ B2 by rw [insert_union,← union_insert,insert_erase hv]]
      have hc : #B2 = #B2' + 1 := (card_erase_add_one hv).symm;rw [hc,pow_succ] at hC1_sign;linarith
    . let Z1 := Z ∩ D1';let Z2 := Z ∩ B2';have hZeq : Z = Z1 ∪ Z2 := cz3 hZW;rw [show insert v C1 ∪ Z = (C1 ∪ Z1) ∪ insert v Z2 by rw [hZeq,insert_union,← union_assoc,← union_insert]]
      have hX1s : C1 ∪ Z1 ⊆ B1 := union_subset hC1_sub (Subset.trans inter_subset_right (Subset.trans (erase_subset u D1) sdiff_subset))
      by_cases e2 : Z2 = B2'
      . have hZ1ne : Z1.Nonempty := nonempty_iff_ne_empty.mpr λ he => hZne (by rw [hZeq,he,empty_union,e2])
        rw [e2,insert_erase hv];exact hC1_max _ hX1s (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,λ e => by
          rcases hZ1ne with ⟨x,hx⟩;exact disjoint_left.mp disjoint_sdiff (e.symm ▸ mem_union_right C1 hx) (mem_of_mem_erase (mem_inter.mp hx).2)⟩)
      . exact hstep6 _ hX1s (hC1_ne.mono subset_union_left)
          (λ e => (mem_union.mp (e ▸ sdiff_subset hu)).elim (disjoint_right.mp disjoint_sdiff hu) λ h => notMem_erase u D1 (mem_inter.mp h).2)
          _ (insert_subset hv (Subset.trans inter_subset_right (erase_subset v B2))) ⟨v,by simp⟩
          (λ e => e2 (Subset.antisymm inter_subset_right λ x hx => (mem_insert.mp (e ▸ mem_of_mem_erase hx)).resolve_left (ne_of_mem_erase hx)))
  have hg2 := hg.2 C1 W hC1W (hD1'ne.mono (Subset.trans subset_union_left subset_union_right)) u v
    (by simp [disjoint_right.mp disjoint_sdiff hu,huW]) (by simp [disjoint_right.mp (disjoint_of_subset_left hC1_sub hdisjB) hv,hvW])
  rw [hue,hve] at hg2;norm_num at hg2
lemma cze {g : Counter G} (hg : g.IsGood)
    {B1 B2 : Finset V} {x1 x2 y1 y2 : V} {s2 : ℤ} (hd : Disjoint B1 B2) (hs2 : s2 = 1 \/ s2 = -1)
    (hx1 : x1 ∈ B1) (hx2 : x2 ∈ B1) (hx12 : x1 ≠ x2) (hy1 : y1 ∈ B2) (hy2 : y2 ∈ B2) (hy12 : y1 ≠ y2)
    (hadj1 : G.Adj x1 y1) (hadj2 : G.Adj x2 y2) (hB1_0 : g.val B1 = 0) (hB2_0 : g.val B2 = 0)
    (hB1_sub : ∀ Z ⊆ B1,Z.Nonempty -> Z ≠ B1 -> g.val Z = 1)
    (hB2_sub : ∀ Z ⊆ B2,Z.Nonempty -> Z ≠ B2 -> g.val Z = s2)
    (hprop0 : ∀ X1 ⊆ B1,X1.Nonempty -> X1 ≠ B1 -> ∀ X2 ⊆ B2,X2.Nonempty -> X2 ≠ B2 -> g.val (X1 ∪ X2) = 0) :
    ∀ X1 ⊆ B1,X1.Nonempty -> ∀ X2 ⊆ B2,X2.Nonempty -> g.val (X1 ∪ X2) = 0 := by
  classical
  let S1 := B1.powerset.filter λ M => M = ∅ \/ g.val (M ∪ B2) ≠ 0;let S2 := B2.powerset.filter λ M => M = ∅ \/ g.val (M ∪ B1) ≠ 0;rcases exists_max_image S1 card ⟨∅,mem_filter.mpr ⟨empty_mem_powerset B1,Or.inl rfl⟩⟩ with ⟨M1,hM1S,hM1mc⟩;rcases exists_max_image S2 card ⟨∅,mem_filter.mpr ⟨empty_mem_powerset B2,Or.inl rfl⟩⟩ with ⟨M2,hM2S,hM2mc⟩;rcases mem_filter.mp hM1S with ⟨hM1p,hM1p'⟩;rcases mem_filter.mp hM2S with ⟨hM2p,hM2p'⟩;have hM1s := mem_powerset.mp hM1p;have hM2s := mem_powerset.mp hM2p
  have hM1max : ∀ M ⊆ B1,M1 ⊂ M -> g.val (M ∪ B2) = 0 := λ M hM hss => by
    by_contra hnz;have := hM1mc M (mem_filter.mpr ⟨mem_powerset.mpr hM,Or.inr hnz⟩);have := card_lt_card hss;omega
  have hM2max : ∀ M ⊆ B2,M2 ⊂ M -> g.val (M ∪ B1) = 0 := λ M hM hss => by
    by_contra hnz;have := hM2mc M (mem_filter.mpr ⟨mem_powerset.mpr hM,Or.inr hnz⟩);have := card_lt_card hss;omega
  have hcb : ∀ {A B M : Finset V} {a1 a2 b1 b2 : V},M ⊆ A -> a1 ∈ A -> a2 ∈ A -> a1 ≠ a2 →
      b1 ∈ B -> b2 ∈ B -> G.Adj a1 b1 -> G.Adj a2 b2 -> (M = ∅ \/ g.val (M ∪ B) ≠ 0) -> #M + 2 <= #A :=
    λ {A B M a1 a2 b1 b2} hMA ha1 ha2 ha12 hb1 hb2 h1 h2 hp => by
      rcases hp with rfl | hnz;· have : 1 < #A := one_lt_card.mpr ⟨a1,ha1,a2,ha2,ha12⟩;simp;omega
      have hsub : M ⊆ (A.erase a1).erase a2 := λ z hz => mem_erase.mpr
        ⟨λ e => hnz (g.val_eq_zero_of_adj (mem_union_left B (e ▸ hz)) (mem_union_right M hb2) h2),
         mem_erase.mpr ⟨λ e => hnz (g.val_eq_zero_of_adj (mem_union_left B (e ▸ hz)) (mem_union_right M hb1) h1),hMA hz⟩⟩
      have hlt : 1 < #A := one_lt_card.mpr ⟨a1,ha1,a2,ha2,ha12⟩;have hle := card_le_card hsub;rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm,ha2⟩),card_erase_of_mem ha1] at hle;omega
  have hM1c := hcb hM1s hx1 hx2 hx12 hy1 hy2 hadj1 hadj2 hM1p';have hM2c := hcb hM2s hy1 hy2 hy12 hx1 hx2 hadj1.symm hadj2.symm hM2p'
  have hsign : ∀ {A B M : Finset V} {s : ℤ},Disjoint A B -> B.Nonempty -> M ⊆ A -> M.Nonempty -> M ≠ A →
      s = 1 \/ s = -1 -> g.val M = s -> g.val (M ∪ B) ≠ 0 →
      (∀ Z ⊆ B,Z.Nonempty -> Z ≠ B -> g.val (M ∪ Z) = 0) -> (-1 : ℤ) ^ #B * g.val (M ∪ B) = -s :=
    λ {A B M s} hdAB hBne hMA hMne _ hs hMs hnz hZ0 => by
      have hev := g.eval_eq_two_terms (X := M) (Y := B) (by grind) (empty_subset _) Subset.rfl hBne.ne_empty.symm
        λ Z hZ h0 hne => hZ0 Z hZ (nonempty_iff_ne_empty.mpr h0) hne
      have hle1 := hg.1 M B (by grind) (hMne.mono subset_union_left);have hle2 := hg.abs_val_le_one (X := M ∪ B) (hMne.mono subset_union_left);rw [hev,card_empty,pow_zero,union_empty,one_mul,hMs] at hle1
      rcases Nat.even_or_odd #B with h | h <;> [rw [Even.neg_one_pow h] at hle1 ⊢;rw [Odd.neg_one_pow h] at hle1 ⊢] <;>
        (rw [abs_le] at hle1 hle2;rcases hs with rfl | rfl <;> omega)
  have hM1sign : M1.Nonempty -> (-1 : ℤ) ^ #B2 * g.val (M1 ∪ B2) = -1 := λ hne =>
    hsign hd ⟨y1,hy1⟩ hM1s hne (by intro e;rw [e] at hM1c;omega) (Or.inl rfl)
      (hB1_sub M1 hM1s hne (by intro e;rw [e] at hM1c;omega)) (hM1p'.resolve_left hne.ne_empty)
      λ Z hZ hZne hZneB => hprop0 M1 hM1s hne (by intro e;rw [e] at hM1c;omega) Z hZ hZne hZneB
  have hM2sign : M2.Nonempty -> (-1 : ℤ) ^ #B1 * g.val (M2 ∪ B1) = -s2 := λ hne =>
    hsign hd.symm ⟨x1,hx1⟩ hM2s hne (by intro e;rw [e] at hM2c;omega) hs2
      (hB2_sub M2 hM2s hne (by intro e;rw [e] at hM2c;omega)) (hM2p'.resolve_left hne.ne_empty)
      λ Z hZ hZne hZneB => by rw [union_comm];exact hprop0 Z hZ hZne hZneB M2 hM2s hne (by intro e;rw [e] at hM2c;omega)
  have hone : M1 = ∅ \/ M2 = ∅ := by
    by_contra hb;push Not at hb
    have h1pm : g.val (M1 ∪ B2) = 1 \/ g.val (M1 ∪ B2) = -1 := by have h1 := hg.abs_val_le_one (X := M1 ∪ B2) (hb.1.mono subset_union_left);have h2 := hM1p'.resolve_left hb.1.ne_empty;rw [abs_le] at h1;omega
    have h2pm : g.val (M2 ∪ B1) = 1 \/ g.val (M2 ∪ B1) = -1 := by have h1 := hg.abs_val_le_one (X := M2 ∪ B1) (hb.2.mono subset_union_left);have h2 := hM2p'.resolve_left hb.2.ne_empty;rw [abs_le] at h1;omega
    exact czB hg hd h1pm h2pm hprop0 hM1s hM2s hb.1 hb.2
      (by intro e;rw [e] at hM1c;omega) (by intro e;rw [e] at hM2c;omega) rfl rfl hM1max hM2max
  have hM1eq : M1 = ∅ := by
    by_contra hne;have hM1ne := nonempty_iff_ne_empty.mpr hne;have hM2eq := hone.resolve_left hne
    exact cz6 hg hd ⟨y1,hy1⟩ hB1_0 hB1_sub hprop0 hM1s hM1ne hM1c (hM1sign hM1ne)
      hM1max λ M hM hneM => hM2max M hM (hM2eq ▸ empty_ssubset.mpr hneM)
  have hM2eq : M2 = ∅ := by
    by_contra hne;have hM2ne := nonempty_iff_ne_empty.mpr hne
    rcases hs2 with rfl | rfl
    . exact cz6 hg hd.symm ⟨x1,hx1⟩ hB2_0 hB2_sub
        (λ A h1 h2 h3 B h4 h5 h6 => by rw [union_comm];exact hprop0 B h4 h5 h6 A h1 h2 h3)
        hM2s hM2ne hM2c (hM2sign hM2ne) hM2max λ M hM hneM => hM1max M hM (hM1eq ▸ empty_ssubset.mpr hneM)
    . exact cz6 hg.neg hd.symm ⟨x1,hx1⟩ (by simp [Counter.val_neg,hB2_0])
        (λ Z a b c => by simp [Counter.val_neg,hB2_sub Z a b c])
        (λ A h1 h2 h3 B h4 h5 h6 => by simp only [Counter.val_neg,neg_eq_zero,union_comm A B];exact hprop0 B h4 h5 h6 A h1 h2 h3)
        hM2s hM2ne hM2c (by simp only [Counter.val_neg,mul_neg];have := hM2sign hM2ne;omega)
        (λ M hM hss => by simp [Counter.val_neg,hM2max M hM hss])
        (λ M hM hneM => by simp only [Counter.val_neg,neg_eq_zero];exact hM1max M hM (hM1eq ▸ empty_ssubset.mpr hneM))
  intro X1 h1 h1ne X2 h2 h2ne
  by_cases e1 : X1 = B1
  . by_cases e2 : X2 = B2
    . rw [e1,e2];exact g.val_eq_zero_of_adj (mem_union_left B2 hx1) (mem_union_right B1 hy1) hadj1
    . rw [e1,union_comm];exact hM2max X2 h2 (hM2eq ▸ empty_ssubset.mpr h2ne)
  . by_cases e2 : X2 = B2
    . rw [e2];exact hM1max X1 h1 (hM1eq ▸ empty_ssubset.mpr h1ne)
    . exact hprop0 X1 h1 h1ne e1 X2 h2 h2ne e2
lemma czC {g : Counter G} (hg : g.IsGood) {B1 Bm1 : Finset V}
    (hdisjB : Disjoint B1 Bm1) (hB1_odd : Odd #B1) (hBm1_odd : Odd #Bm1)
    (hB1_ge3 : 3 <= #B1) (hBm1_ge3 : 3 <= #Bm1) (hB1_0 : g.val B1 = 0) (hBm1_0 : g.val Bm1 = 0)
    (hB1_sub : ∀ Z ⊆ B1,Z.Nonempty -> Z ≠ B1 -> g.val Z = 1)
    (hBm1_sub : ∀ Z ⊆ Bm1,Z.Nonempty -> Z ≠ Bm1 -> g.val Z = -1)
    (hcross : ∀ X1 ⊆ B1,X1.Nonempty -> ∀ X2 ⊆ Bm1,X2.Nonempty -> g.val (X1 ∪ X2) = 0) : False := by
  classical
  rcases card_pos.mp (by omega : 0 < #B1) with ⟨u,hu⟩;rcases card_pos.mp (by omega : 0 < #Bm1) with ⟨v,hv⟩;let W := B1.erase u ∪ Bm1.erase v
  have heval : ∀ {h : Counter G} {A B : Finset V} {a b : V},Disjoint A B -> Odd #A -> 3 <= #A →
      a ∈ A -> b ∈ B -> h.val A = 0 -> (∀ Z ⊆ A,Z.Nonempty -> Z ≠ A -> h.val Z = 1) →
      (∀ X1 ⊆ A,X1.Nonempty -> ∀ X2 ⊆ B,X2.Nonempty -> h.val (X1 ∪ X2) = 0) →
      h.eval {a} (A.erase a ∪ B.erase b) = -1 := λ {h A B a b} hd hodd hge3 ha hb hA0 hAs hcr => by
    rw [h.eval_incexc_empty (by grind [= disjoint_left,= mem_compl]),← sum_subset (powerset_mono.mpr subset_union_left) λ Z hZ hZn => ?_]
    . have hev : Even #(A.erase a) := by rw [card_erase_of_mem ha];rcases hodd with ⟨m,hm⟩;exact ⟨m,by omega⟩
      rw [cz9 (card_pos.mp (by rw [card_erase_of_mem ha];omega)) (λ Z => h.val ({a} ∪ Z)) 1
        (by rw [show ({a} : Finset V) ∪ A.erase a = A by ext x;grind];exact hA0)
        (λ Z hZ hne => hAs _ (by grind) ⟨a,by simp⟩ λ e => hne (by ext x;have := Finset.ext_iff.mp e x;grind)),
        Even.neg_one_pow hev];ring
    . let Z1 := Z ∩ A.erase a;let Z2 := Z ∩ B.erase b;have hZeq : Z = Z1 ∪ Z2 := cz3 (mem_powerset.mp hZ);have hZ2ne : Z2.Nonempty := nonempty_iff_ne_empty.mpr λ he => hZn (mem_powerset.mpr (by rw [hZeq,he,union_empty];exact inter_subset_right))
      rw [show ({a} : Finset V) ∪ Z = insert a Z1 ∪ Z2 by rw [hZeq,singleton_union,← insert_union],
        hcr _ (insert_subset ha (Subset.trans inter_subset_right (erase_subset a A))) ⟨a,by simp⟩
          Z2 (Subset.trans inter_subset_right (erase_subset b B)) hZ2ne,mul_zero]
  have hue : g.eval {u} W = -1 := heval hdisjB hB1_odd hB1_ge3 hu hv hB1_0 hB1_sub hcross
  have hve : g.eval {v} W = 1 := by
    have h := heval (h := g.neg) hdisjB.symm hBm1_odd hBm1_ge3 hv hu (by simp [Counter.val_neg,hBm1_0])
      (λ Z a b c => by simp [Counter.val_neg,hBm1_sub Z a b c])
      (λ A h1 h2 B h3 h4 => by simp only [Counter.val_neg,neg_eq_zero,union_comm A B];exact hcross B h3 h4 A h1 h2)
    rw [union_comm (Bm1.erase v) (B1.erase u),Counter.eval_neg] at h;change -g.eval {v} W = -1 at h;omega
  have hg2 := hg.2 ∅ W (by grind) (by rw [empty_union];exact (card_pos.mp (by rw [card_erase_of_mem hu];omega) : (B1.erase u).Nonempty).mono subset_union_left)
    u v (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl])
  change |g.eval {u} W - g.eval {v} W| <= 1 at hg2;grind
theorem czp {g : Counter G} (hg : g.IsGood) (u v : V) :
    |g.val {u} - g.val {v}| <= 1 := by
  classical
  have hmain : ∀ {h : Counter G},h.IsGood -> (∃ u1 um1,h.val {u1} = 1 /\ h.val {um1} = -1) →
      (∀ a b,h.val {a} = -1 -> h.val {b} = 0 -> ¬ G.Adj a b) -> False := by
    intro h hh ⟨u1,um1,hu1,hum1⟩ hno_m1;have hno0 := czJ hh hu1 hum1 hno_m1;rcases czq hh hu1 hum1 with ⟨_,_,hind1,hindm1,_⟩;let A1 := univ.filter λ x => h.val {x} = 1;let Am1 := univ.filter λ x => h.val {x} = -1
    have hdich : ∀ x,h.val {x} = 1 \/ h.val {x} = -1 := λ x => by
      have := hh.abs_val_le_one (X := {x}) ⟨x,by simp⟩;have := hno0 x;grind
    have hdeg1 := czu hh hu1 hum1 hno0
    have hdegm1 : ∀ x,h.val {x} = -1 -> ∃ w1 w2,w1 ≠ w2 /\ G.Adj x w1 /\ G.Adj x w2 := λ x hx =>
      czu hh.neg (u1 := um1) (um1 := u1) (by simp [Counter.val_neg,hum1])
        (by simp [Counter.val_neg,hu1]) (λ y => by simp [Counter.val_neg];exact hno0 y) x (by simp [Counter.val_neg,hx])
    rcases czn hh hu1 hum1 hno0 with ⟨k1,P,hk1_3,hk1_odd,hP2,hmin1,hP⟩
    rcases czn hh.neg (u1 := um1) (um1 := u1) (by simp [Counter.val_neg,hum1])
      (by simp [Counter.val_neg,hu1]) (λ x => by simp [Counter.val_neg];exact hno0 x) with
      ⟨km1,Q,hkm1_3,hkm1_odd,hQ2,hminm1_raw,hQ_raw⟩
    have hAm1_eq : univ.filter (λ x => h.neg.val {x} = 1) = Am1 := ext λ x => by simp only [Am1,mem_filter,mem_univ,true_and,Counter.val_neg];omega
    rw [hAm1_eq] at hminm1_raw hQ_raw
    have hminm1 : ∀ B ⊆ Am1,B.Nonempty -> #B < km1 -> h.val B = -1 := λ B hB hne hlt => by
      have := hminm1_raw B hB hne hlt;simp only [Counter.val_neg] at this;omega
    let E : Finset V -> Finset V -> Prop := λ p q => ∃ x ∈ p,∃ y ∈ q,G.Adj x y
    rcases czk (P := P) (Q := Q) (E := E)
      (λ p hp => by
        rcases one_lt_card.mp (by omega : 1 < #P) with ⟨a,ha,b,hb,hab⟩;have ⟨p',hp',hne⟩ : ∃ p' ∈ P,p' ≠ p := if e : a = p then ⟨b,hb,e ▸ hab.symm⟩ else ⟨a,ha,e⟩;rcases (hP.1 p' hp').1 with ⟨x,hxp'⟩;rcases hdeg1 x (mem_filter.mp ((hP.1 p' hp').2 hxp')).2 with ⟨y,_,_,hxy,_⟩
        rcases hQ_raw.2.1 y (mem_filter.mpr ⟨mem_univ _,(hdich y).resolve_left λ h1 =>
          hind1 x y (mem_filter.mp ((hP.1 p' hp').2 hxp')).2 h1 hxy⟩) with ⟨q',hq',hyq'⟩
        exact ⟨p',hp',q',hq',hne,x,hxp',y,hyq',hxy⟩)
      (λ q hq => by
        rcases one_lt_card.mp (by omega : 1 < #Q) with ⟨a,ha,b,hb,hab⟩;have ⟨q',hq',hne⟩ : ∃ q' ∈ Q,q' ≠ q := if e : a = q then ⟨b,hb,e ▸ hab.symm⟩ else ⟨a,ha,e⟩;rcases (hQ_raw.1 q' hq').1 with ⟨y,hyq'⟩;rcases hdegm1 y (mem_filter.mp ((hQ_raw.1 q' hq').2 hyq')).2 with ⟨x,_,_,hyx,_⟩
        rcases hP.2.1 x (mem_filter.mpr ⟨mem_univ _,(hdich x).resolve_right λ hm1 =>
          hindm1 y x (mem_filter.mp ((hQ_raw.1 q' hq').2 hyq')).2 hm1 hyx⟩) with ⟨p',hp',hxp'⟩
        exact ⟨p',hp',q',hq',hne,x,hxp',y,hyq',hyx.symm⟩)
      (card_pos.mp (by omega)) with
      ⟨p1,hp1,p2,hp2,q1,hq1,q2,hq2,hp12,hq12,⟨x1,hx1p1,y1,hy1q1,hadj1⟩,⟨x2,hx2p2,y2,hy2q2,hadj2⟩⟩
    rcases hP.exists_mem_of_diff hp1 hp2 hp12 hx1p1 hx2p2 with ⟨B1,hB1H,hx1B1,hx2B1⟩;rcases hQ_raw.exists_mem_of_diff hq1 hq2 hq12 hy1q1 hy2q2 with ⟨Bm1,hBm1H,hy1Bm1,hy2Bm1⟩;rcases mem_filter.mp hB1H with ⟨hB1p,hB1c,hB1_0⟩;rcases mem_filter.mp hBm1H with ⟨hBm1p,hBm1c,hBm1_0⟩;simp only [Counter.val_neg,neg_eq_zero] at hBm1_0;have hB1A := mem_powerset.mp hB1p;have hBm1A := mem_powerset.mp hBm1p
    have hBd : Disjoint B1 Bm1 := disjoint_left.mpr λ x h1 h2 => by
      have := (mem_filter.mp (hB1A h1)).2;have := (mem_filter.mp (hBm1A h2)).2;omega
    have hB1s : ∀ Z ⊆ B1,Z.Nonempty -> Z ≠ B1 -> h.val Z = 1 := λ Z hZ hne hneB =>
      hmin1 Z (by grind) hne (by have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZ,hneB⟩);omega)
    have hBm1s : ∀ Z ⊆ Bm1,Z.Nonempty -> Z ≠ Bm1 -> h.val Z = -1 := λ Z hZ hne hneB =>
      hminm1 Z (by grind) hne (by have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZ,hneB⟩);omega)
    have hcross := cze hh hBd (Or.inr rfl) hx1B1 hx2B1
      (λ e => by have := hP.2.2.1 p1 hp1 p2 hp2 hp12;grind [= disjoint_left,= mem_compl]) hy1Bm1 hy2Bm1
      (λ e => by have := hQ_raw.2.2.1 q1 hq1 q2 hq2 hq12;grind [= disjoint_left,= mem_compl]) hadj1 hadj2 hB1_0 hBm1_0 hB1s hBm1s (czM hh hBd hB1s hBm1s)
    exact czC hh hBd (hB1c ▸ hk1_odd) (hBm1c ▸ hkm1_odd) (by omega) (by omega) hB1_0 hBm1_0 hB1s hBm1s hcross
  by_contra hgt;have := hg.abs_val_le_one (X := {u}) ⟨u,by simp⟩;have := hg.abs_val_le_one (X := {v}) ⟨v,by simp⟩
  have hex : ∃ u1 um1,g.val {u1} = 1 /\ g.val {um1} = -1 := by
    by_cases h : g.val {u} = 1 /\ g.val {v} = -1;exact ⟨u,v,h⟩
    by_cases h' : g.val {v} = 1 /\ g.val {u} = -1;exact ⟨v,u,h'⟩
    exfalso;grind
  rcases hex with ⟨u1,um1,hu1,hum1⟩;have hno_both := (czq hg hu1 hum1).2.2.2.2
  by_cases hno_m1 : ∀ a b,g.val {a} = -1 -> g.val {b} = 0 -> ¬ G.Adj a b
  . exact hmain hg ⟨u1,um1,hu1,hum1⟩ hno_m1
  . exact hmain hg.neg ⟨um1,u1,by simp [Counter.val_neg,hum1],by simp [Counter.val_neg,hu1]⟩
      λ a b ha hb hadj => hno_both ⟨⟨a,b,by simp [Counter.val_neg] at ha;omega,
        by simp [Counter.val_neg] at hb;omega,hadj⟩,by push Not at hno_m1;exact hno_m1⟩
end Sec3
section Sec4
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma cza {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) :
    Nonempty V /\ g.val ∅ = 2 /\ (∀ v : V,g.val {v} = 1) ∧
    (∀ S : Finset V,S.Nonempty -> Sᶜ.Nonempty -> ∃ x ∈ S,∃ y ∉ S,G.Adj x y) := by
  have hne : Nonempty V := by
    by_contra he;rw [not_nonempty_iff] at he;have h1 : cz0 G ∅ ∅ = 1 := by have h := czr G;rwa [eq_empty_of_isEmpty (univ : Finset V)] at h
    have : |g.val ∅| = 1 := by rw [Counter.val,g.abs_eval_eq,h1];simp
    grind
  have hv1 : ∀ v : V,g.val ∅ = 2 /\ g.val {v} = 1 := λ v => by
    have h1 := hg.abs_sub_insert_left (X := ∅) (Y := ∅) (v := v) (by grind) (by simp);have h2 := hg.abs_val_le_one (X := {v}) ⟨v,by simp⟩
    change |g.val ∅ - g.val {v}| <= 1 at h1;grind
  have h0 : g.val ∅ = 2 := (hv1 (Classical.arbitrary V)).1
  have hconn : ∀ S : Finset V,S.Nonempty -> Sᶜ.Nonempty -> ∃ x ∈ S,∃ y ∉ S,G.Adj x y := λ S hS hSc => by
    by_contra hno;push Not at hno;have hsep := czv (G := G) (S := S) (X := ∅) (Y := ∅) hno;simp only [empty_inter,empty_union] at hsep;have h1 : |cz0 G ∅ Sᶜ| <= 1 := by rw [← g.abs_eval_eq];exact hg.1 ∅ Sᶜ (by grind [= disjoint_left,= mem_compl]) (by simpa using hSc)
    have h2 : |cz0 G ∅ S| <= 1 := by rw [← g.abs_eval_eq];exact hg.1 ∅ S (by grind [= disjoint_left,= mem_compl]) (by simpa using hS)
    have hp : |cz0 G ∅ ∅| <= 1 := by rw [hsep,abs_mul];exact mul_le_one₀ h1 (abs_nonneg _) h2
    rw [← g.abs_eval_eq] at hp;change |g.val ∅| <= 1 at hp;grind
  exact ⟨hne,h0,λ v => (hv1 v).2,hconn⟩
def czt (g : Counter G) (u v : V) : Prop := u = v \/ g.val {u,v} = 1
lemma czc {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) :
    (∀ u,czt g u u) /\ (∀ {u v},czt g u v -> czt g v u) ∧
    (∀ {u v w},czt g u v -> czt g v w -> czt g u w) ∧
    (∀ {u v},czt g u v -> ¬ G.Adj u v) /\ (∀ {u v},¬ czt g u v -> g.val {u,v} = 0) := by
  rcases cza hg hge2 with ⟨_,h0,hv1,_⟩
  have hpv : ∀ u v,u ≠ v -> g.val {u,v} = 0 \/ g.val {u,v} = 1 := λ u v huv =>
    hg.val_insert_of_one (X := {v}) (v := u) (by grind) (hv1 v)
  have hsym : ∀ {u v},czt g u v -> czt g v u := λ h => h.elim (λ e => Or.inl e.symm) λ h1 => Or.inr (by rwa [pair_comm])
  have htr : ∀ {u v w},czt g u v -> czt g v w -> czt g u w := λ {u v w} huv hvw => by
    by_cases huw : u = w;· exact Or.inl huw
    by_cases h1 : u = v;· exact h1 ▸ hvw
    by_cases h2 : v = w;· exact h2 ▸ huv
    have guv := huv.resolve_left h1;have gvw := hvw.resolve_left h2
    right;by_contra hne1
    have guw := (hpv u w huw).resolve_right hne1;have h0w : g.eval ∅ {w} = 1 := by rw [g.eval_singleton_right (notMem_empty w)];change g.val ∅ - g.val {w} = 1;linarith [hv1 w]
    have hvw_e : g.eval {v} {w} = 0 := by rw [g.eval_singleton_right (by grind),hv1 v,pair_comm w v,gvw];ring
    have hne0 : g.val {w,u,v} ≠ 0 := λ hz => by
      have huv_w : g.eval {u,v} {w} = 1 := by rw [g.eval_singleton_right (by grind),guv,hz];ring
      have hs := hg.sophie_conf (X := ∅) (Y := {w}) (u := u) (v := v) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl])
        (by change g.eval ∅ {w} = g.eval {u,v} {w};linarith) (by omega)
      change g.eval ∅ {w} = g.eval {v} {w} at hs;omega
    have heq1 : g.val {w,u,v} = 1 := (hg.val_insert_of_one (X := {u,v}) (v := w) (by grind) guv).resolve_left hne0
    have hs := hg.sophie_conf (X := {w}) (Y := ∅) (u := v) (v := u) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl])
      (by change g.val {w} = g.val {v,u,w};rw [show ({v,u,w} : Finset V) = {w,u,v} by ext x;grind,hv1 w,heq1])
      (by change g.val {w} ≠ 0;linarith [hv1 w])
    change g.val {w} = g.val {u,w} at hs;linarith [hv1 w]
  exact ⟨λ _ => Or.inl rfl,hsym,htr,λ {u v} h hadj => h.elim hadj.ne λ h1 => by
      have := g.val_eq_zero_of_adj (X := {u,v}) (by simp) (by simp) hadj;omega,
    λ h => (hpv _ _ λ e => h (Or.inl e)).resolve_right λ h1 => h (Or.inr h1)⟩
def cz5 (g : Counter G) : Finset (Finset V) :=
  open scoped Classical in univ.image λ u => univ.filter (czt g u)
lemma cz1 {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) :
    (∀ C ∈ cz5 g,C.Nonempty /\ czd G C) /\ (∀ u : V,∃ C ∈ cz5 g,u ∈ C) ∧
    (∀ C1 ∈ cz5 g,∀ C2 ∈ cz5 g,C1 ≠ C2 -> Disjoint C1 C2) ∧
    (∀ C ∈ cz5 g,∀ u ∈ C,∀ v ∈ C,czt g u v) ∧
    (∀ C1 ∈ cz5 g,∀ C2 ∈ cz5 g,C1 ≠ C2 -> ∀ u ∈ C1,∀ v ∈ C2,¬ czt g u v) := by
  classical
  rcases czc hg hge2 with ⟨hr,hs,ht,hna,_⟩
  refine ⟨λ C hC => ?_,λ u => ⟨univ.filter (czt g u),mem_image_of_mem _ (mem_univ u),mem_filter.mpr ⟨mem_univ _,hr u⟩⟩,
    λ C1 h1 C2 h2 hne => ?_,λ C hC u hu v hv => ?_,λ C1 h1 C2 h2 hne u hu v hv huv => ?_⟩
  . rcases mem_image.mp hC with ⟨u,_,rfl⟩;exact ⟨⟨u,mem_filter.mpr ⟨mem_univ _,hr u⟩⟩,λ a ha b hb _ hadj => hna (ht (hs (mem_filter.mp ha).2) (mem_filter.mp hb).2) hadj⟩
  . rcases mem_image.mp h1 with ⟨u,_,rfl⟩;rcases mem_image.mp h2 with ⟨v,_,rfl⟩;rw [disjoint_left];intro x hx1 hx2;apply hne;have huv := ht (mem_filter.mp hx1).2 (hs (mem_filter.mp hx2).2);ext y;simp only [mem_filter,mem_univ,true_and];exact ⟨λ h => ht (hs huv) h,λ h => ht huv h⟩
  . rcases mem_image.mp hC with ⟨w,_,rfl⟩;exact ht (hs (mem_filter.mp hu).2) (mem_filter.mp hv).2
  . rcases mem_image.mp h1 with ⟨a,_,rfl⟩;rcases mem_image.mp h2 with ⟨b,_,rfl⟩
    apply hne;have hab := ht (ht (mem_filter.mp hu).2 huv) (hs (mem_filter.mp hv).2)
    ext y;simp only [mem_filter,mem_univ,true_and];exact ⟨λ h => ht (hs hab) h,λ h => ht hab h⟩
lemma czE {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) {a b c d : V}
    (hab : ¬ czt g a b) (hac : ¬ czt g a c) (had : ¬ czt g a d)
    (hbc : ¬ czt g b c) (hbd : ¬ czt g b d) (hcd : ¬ czt g c d) :
    g.eval ∅ {a,b,c,d} = -2 - g.val {a,b,c} - g.val {a,b,d} - g.val {a,c,d} - g.val {b,c,d} + g.val {a,b,c,d} := by
  rcases cza hg hge2 with ⟨_,h0,hv1,_⟩;rcases czc hg hge2 with ⟨hr,_,_,_,hz⟩;have hne : ∀ {x y},¬ czt g x y -> x ≠ y := λ h e => h (e ▸ hr _)
  have hev := g.eval_quad_right (X := ∅) (hne hab) (hne hac) (hne had) (hne hbc) (hne hbd) (hne hcd)
    (notMem_empty _) (notMem_empty _) (notMem_empty _) (notMem_empty _)
  change g.eval ∅ {a,b,c,d} = g.val ∅ - g.val {a} - g.val {b} - g.val {c} - g.val {d}
    + g.val {a,b} + g.val {a,c} + g.val {a,d} + g.val {b,c} + g.val {b,d} + g.val {c,d}
    - g.val {a,b,c} - g.val {a,b,d} - g.val {a,c,d} - g.val {b,c,d} + g.val {a,b,c,d} at hev
  rw [h0,hv1 a,hv1 b,hv1 c,hv1 d,hz hab,hz hac,hz had,hz hbc,hz hbd,hz hcd] at hev;linarith
lemma czz {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) :
    2 <= #(cz5 g) /\ #(cz5 g) <= 4 := by
  classical
  rcases cza hg hge2 with ⟨hneV,h0,hv1,hconn⟩;rcases czc hg hge2 with ⟨hr,hs,ht,hna,hz⟩;rcases cz1 hg hge2 with ⟨hC_ne,hC_cov,hC_disj,hC_same,hC_diff⟩
  have hge_2 : 2 <= #(cz5 g) := by
    by_contra hlt;have h1 : #(cz5 g) = 1 := by rcases hneV with ⟨u0⟩;rcases hC_cov u0 with ⟨C0,hC0,_⟩;have := card_pos.mpr ⟨C0,hC0⟩;omega
    rcases card_eq_one.mp h1 with ⟨C0,hC0_eq⟩
    have hall : ∀ A : Finset V,czd G A := λ A a _ b _ _ hadj => by
      rcases hC_cov a with ⟨Ca,hCa,ha⟩;rcases hC_cov b with ⟨Cb,hCb,hb⟩;rw [hC0_eq,mem_singleton] at hCa hCb;subst Ca;subst Cb;exact hna (hC_same C0 (by rw [hC0_eq];simp) a ha b hb) hadj
    have hf0 : cz0 G ∅ ∅ = 0 := by
      unfold cz0;rw [show (∑ A : Finset V,if czd G A /\ ∅ ⊆ A /\ Disjoint A ∅ then (-1 : ℤ) ^ #A else 0) =
        ∑ A ∈ (univ : Finset V).powerset,(-1 : ℤ) ^ #A by rw [powerset_univ];exact sum_congr rfl λ A _ => by simp [hall A],
        cz4,if_neg univ_nonempty.ne_empty]
    have : g.val ∅ = 0 := by rw [Counter.val,Counter.eval,hf0,mul_zero]
    omega
  have hle_4 : #(cz5 g) <= 4 := by
    by_contra hgt4
    have hvee : ∃ v1 v2 v3 : V,¬ czt g v1 v2 /\ ¬ czt g v1 v3 /\ ¬ czt g v2 v3 /\ G.Adj v1 v2 /\ G.Adj v1 v3 := by
      by_contra hno
      have hall : ∀ y x z,G.Adj y x -> G.Adj y z -> czt g x z := λ y x z hyx hyz => by
        by_contra hxz;exact hno ⟨y,x,z,λ h => hna h hyx,λ h => hna h hyz,hxz,hyx,hyz⟩
      rcases one_lt_card.mp (by omega : 1 < #(cz5 g)) with ⟨C1,hC1,C2,hC2,hne12⟩;rcases (hC_ne C1 hC1).1 with ⟨a1,ha1⟩;rcases (hC_ne C2 hC2).1 with ⟨a2,ha2⟩;have hdisj12 := hC_disj C1 hC1 C2 hC2 hne12;rcases hconn C1 ⟨a1,ha1⟩ ⟨a2,by grind [= disjoint_left,= mem_compl]⟩ with ⟨u0,_,v0,_,huv0⟩
      let S := univ.filter λ x => (czt g x u0 /\ ∀ z,G.Adj x z -> czt g z v0) \/ (czt g x v0 /\ ∀ z,G.Adj x z -> czt g z u0);rcases hC_cov u0 with ⟨Cu,hCu,huCu⟩;rcases hC_cov v0 with ⟨Cv,hCv,hvCv⟩;have hlt : #({Cu,Cv} : Finset (Finset V)) < #(cz5 g) := by have := card_le_two (a := Cu) (b := Cv);omega
      rcases exists_mem_notMem_of_card_lt_card hlt with ⟨C3,hC3,hnot⟩;rcases (hC_ne C3 hC3).1 with ⟨w,hwC3⟩
      have hwSc : w ∈ Sᶜ := mem_compl.mpr λ hwS => by
        rcases (mem_filter.mp hwS).2 with ⟨h,_⟩ | ⟨h,_⟩
        . exact hC_diff C3 hC3 Cu hCu (by grind) w hwC3 u0 huCu h
        . exact hC_diff C3 hC3 Cv hCv (by grind) w hwC3 v0 hvCv h
      rcases hconn S ⟨u0,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨hr u0,λ z h => hall u0 z v0 h huv0⟩⟩⟩ ⟨w,hwSc⟩ with ⟨x,hxS,y,hyn,hxy⟩;apply hyn;refine mem_filter.mpr ⟨mem_univ _,?_⟩;rcases (mem_filter.mp hxS).2 with ⟨hxu,hxn⟩ | ⟨hxv,hxn⟩
      . exact Or.inr ⟨hxn y hxy,λ z hyz => ht (hall y z x hyz hxy.symm) hxu⟩
      . exact Or.inl ⟨hxn y hxy,λ z hyz => ht (hall y z x hyz hxy.symm) hxv⟩
    rcases hvee with ⟨v1,v2,v3,hr12,hr13,hr23,hadj12,hadj13⟩;rcases hC_cov v1 with ⟨C1,hC1,hv1C⟩;rcases hC_cov v2 with ⟨C2,hC2,hv2C⟩;rcases hC_cov v3 with ⟨C3,hC3,hv3C⟩
    have hrem : 1 < #(cz5 g \ {C1,C2,C3}) := by
      have h1 := card_le_card (show cz5 g ⊆ (cz5 g \ {C1,C2,C3}) ∪ {C1,C2,C3} by grind)
      have h2 := card_union_le (cz5 g \ {C1,C2,C3}) {C1,C2,C3};have h3 : #({C1,C2,C3} : Finset (Finset V)) <= 3 := le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two);omega
    rcases one_lt_card.mp hrem with ⟨C4,hC4e,C5,hC5e,hne45⟩;have hC4 := (mem_sdiff.mp hC4e).1;have hC4n := (mem_sdiff.mp hC4e).2;have hC5 := (mem_sdiff.mp hC5e).1;have hC5n := (mem_sdiff.mp hC5e).2;rcases (hC_ne C4 hC4).1 with ⟨v4,hv4C⟩;rcases (hC_ne C5 hC5).1 with ⟨v5,hv5C⟩;have hr14 := hC_diff C1 hC1 C4 hC4 (λ e => hC4n (by simp [e])) v1 hv1C v4 hv4C;have hr24 := hC_diff C2 hC2 C4 hC4 (λ e => hC4n (by simp [e])) v2 hv2C v4 hv4C;have hr34 := hC_diff C3 hC3 C4 hC4 (λ e => hC4n (by simp [e])) v3 hv3C v4 hv4C;have hr15 := hC_diff C1 hC1 C5 hC5 (λ e => hC5n (by simp [e])) v1 hv1C v5 hv5C;have hr25 := hC_diff C2 hC2 C5 hC5 (λ e => hC5n (by simp [e])) v2 hv2C v5 hv5C;have hr35 := hC_diff C3 hC3 C5 hC5 (λ e => hC5n (by simp [e])) v3 hv3C v5 hv5C;have hr45 := hC_diff C4 hC4 C5 hC5 hne45 v4 hv4C v5 hv5C;have hne : ∀ {a b},¬ czt g a b -> a ≠ b := λ h e => h (e ▸ hr _);have hz12 : ∀ S : Finset V,v1 ∈ S -> v2 ∈ S -> g.val S = 0 := λ _ h1 h2 => g.val_eq_zero_of_adj h1 h2 hadj12;have hz13 : ∀ S : Finset V,v1 ∈ S -> v3 ∈ S -> g.val S = 0 := λ _ h1 h2 => g.val_eq_zero_of_adj h1 h2 hadj13
    have htr : ∀ a b c,¬ czt g a b -> ¬ czt g a c -> ¬ czt g b c -> g.val {a,b,c} = 0 \/ g.val {a,b,c} = -1 := λ a b c hab hac hbc => by
      have hev := g.eval_triple_right (X := ∅) (hne hab) (hne hac) (hne hbc) (notMem_empty _) (notMem_empty _) (notMem_empty _);change g.eval ∅ {a,b,c} = g.val ∅ - g.val {a} - g.val {b} - g.val {c} + g.val {a,b} + g.val {a,c} + g.val {b,c} - g.val {a,b,c} at hev;rw [h0,hv1 a,hv1 b,hv1 c,hz hab,hz hac,hz hbc] at hev;have h1 := hg.1 ∅ {a,b,c} (disjoint_empty_left _) ⟨a,by simp⟩
      have h2 := hg.abs_val_le_one (X := {a,b,c}) ⟨a,by simp⟩;rw [hev,abs_le] at h1;rw [abs_le] at h2;omega
    have hq : ∀ {a b c d},¬ czt g a b -> ¬ czt g a c -> ¬ czt g a d -> ¬ czt g b c -> ¬ czt g b d -> ¬ czt g c d →
        g.val {a,b,c} = 0 -> g.val {a,b,d} = 0 -> g.val {a,c,d} = 0 -> g.val {a,b,c,d} = 0 -> g.val {b,c,d} = -1 :=
      λ {a b c d} hab hac had hbc hbd hcd z1 z2 z3 z4 => by
        have hev := czE hg hge2 hab hac had hbc hbd hcd;have h1 := hg.1 ∅ {a,b,c,d} (disjoint_empty_left _) ⟨a,by simp⟩
        have h2 := htr b c d hbc hbd hcd;rw [hev,z1,z2,z3,z4,abs_le] at h1;omega
    have h234 : g.val {v2,v3,v4} = -1 := hq hr12 hr13 hr14 hr23 hr24 hr34
      (hz12 _ (by simp) (by simp)) (hz12 _ (by simp) (by simp)) (hz13 _ (by simp) (by simp)) (hz12 _ (by simp) (by simp))
    have h235 : g.val {v2,v3,v5} = -1 := hq hr12 hr13 hr15 hr23 hr25 hr35
      (hz12 _ (by simp) (by simp)) (hz12 _ (by simp) (by simp)) (hz13 _ (by simp) (by simp)) (hz12 _ (by simp) (by simp))
    have h145 : g.val {v1,v4,v5} = -1 := (htr v1 v4 v5 hr14 hr15 hr45).resolve_left λ h145_0 => by
      have h245 := hq hr12 hr14 hr15 hr24 hr25 hr45 (hz12 _ (by simp) (by simp)) (hz12 _ (by simp) (by simp)) h145_0 (hz12 _ (by simp) (by simp));have h345 := hq hr13 hr14 hr15 hr34 hr35 hr45 (hz13 _ (by simp) (by simp)) (hz13 _ (by simp) (by simp)) h145_0 (hz13 _ (by simp) (by simp))
      have hv5e : g.eval {v5} {v2,v3,v4} <= -1 := by have hev := g.eval_triple_right (X := {v5}) (hne hr23) (hne hr24) (hne hr34) (by simp [hne hr25]) (by simp [hne hr35]) (by simp [hne hr45]);rw [hv1 v5,hz hr25,hz hr35,hz hr45,h235,h245,h345] at hev;have h1 := hg.abs_val_le_one (X := {v2,v3,v4,v5}) ⟨v2,by simp⟩;rw [abs_le] at h1;omega
      have hv1e : g.eval {v1} {v2,v3,v4} = 1 := by
        have hev := g.eval_triple_right (X := {v1}) (hne hr23) (hne hr24) (hne hr34) (by simp [(hne hr12).symm]) (by simp [(hne hr13).symm]) (by simp [(hne hr14).symm])
        rw [hv1 v1,pair_comm v2 v1,hz hr12,pair_comm v3 v1,hz hr13,pair_comm v4 v1,hz hr14,
          hz12 {v2,v1,v3} (by simp) (by simp),hz12 {v2,v1,v4} (by simp) (by simp),
          hz13 {v3,v1,v4} (by simp) (by simp),hz12 {v2,v3,v1,v4} (by simp) (by simp)] at hev;linarith
      have hg2 := hg.2 ∅ {v2,v3,v4} (disjoint_empty_left _) ⟨v2,by simp⟩ v1 v5 (by simp [hne hr12,hne hr13,hne hr14]) (by simp [(hne hr25).symm,(hne hr35).symm,(hne hr45).symm])
      change |g.eval {v1} {v2,v3,v4} - g.eval {v5} {v2,v3,v4}| <= 1 at hg2;rw [abs_le] at hg2;omega
    have hz45 : ∀ {x},¬ czt g v1 x -> ¬ czt g x v4 -> ¬ czt g x v5 -> G.Adj v1 x -> g.val {x,v4,v5} = 0 :=
      λ {x} hr1x hrx4 hrx5 hadj => (htr x v4 v5 hrx4 hrx5 hr45).resolve_right λ hm1 => by
        have hev := g.eval_pair_right (X := {v4,v5}) (hne hr1x) (by simp [hne hr14,hne hr15]) (by simp [hne hrx4,hne hrx5])
        rw [hz hr45,h145,hm1,g.val_eq_zero_of_adj (X := {v1,x,v4,v5}) (by simp) (by simp) hadj] at hev
        have h1 := hg.1 {v4,v5} {v1,x} (disjoint_insert_left.mpr ⟨by simp [(hne hr14).symm,(hne hrx4).symm],disjoint_singleton_left.mpr (by simp [(hne hr15).symm,(hne hrx5).symm])⟩) ⟨v4,by simp⟩
        rw [hev,abs_le] at h1;omega
    have h245 := hz45 hr12 hr24 hr25 hadj12;have h345 := hz45 hr13 hr34 hr35 hadj13
    have h2345 : g.val {v2,v3,v4,v5} = -1 := by
      have hev := g.eval_pair_right (X := {v2,v3}) (hne hr45) (by simp [(hne hr24).symm,(hne hr34).symm]) (by simp [(hne hr25).symm,(hne hr35).symm])
      rw [hz hr23,show ({v4,v2,v3} : Finset V) = {v2,v3,v4} by rw [insert_comm v4 v2 {v3},pair_comm v4 v3],
        show ({v5,v2,v3} : Finset V) = {v2,v3,v5} by rw [insert_comm v5 v2 {v3},pair_comm v5 v3],
        show ({v4,v2,v3,v5} : Finset V) = {v2,v3,v4,v5} by rw [insert_comm v4 v2 {v3,v5},insert_comm v4 v3 {v5}],h234,h235] at hev
      have h1 := hg.1 {v2,v3} {v4,v5} (disjoint_insert_left.mpr ⟨by simp [hne hr24,hne hr25],disjoint_singleton_left.mpr (by simp [hne hr34,hne hr35])⟩) ⟨v2,by simp⟩
      have h2 := hg.abs_val_le_one (X := {v2,v3,v4,v5}) ⟨v2,by simp⟩;rw [hev,abs_le] at h1;rw [abs_le] at h2;omega
    have he1 : g.eval {v4} {v2} = 1 := by rw [g.eval_singleton_right (by simp [hne hr24]),hv1 v4,hz hr24];ring
    have he2 : g.eval {v5,v4} {v2} = 0 := by rw [g.eval_singleton_right (by simp [hne hr25,hne hr24]),pair_comm v5 v4,hz hr45,h245];ring
    have he3 : g.eval {v3,v5,v4} {v2} = 1 := by rw [g.eval_singleton_right (by simp [hne hr23,hne hr25,hne hr24]),pair_comm v5 v4,h345,h2345];ring
    have hs := hg.sophie_conf (X := {v4}) (Y := {v2}) (u := v3) (v := v5) (by simp [(hne hr24).symm])
      (by simp [hne hr34,(hne hr23).symm]) (by simp [(hne hr45).symm,(hne hr25).symm]) (by linarith) (by omega);omega
  exact ⟨hge_2,hle_4⟩
lemma czx {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) {C1 C2 X : Finset V}
    (hC1 : C1 ∈ cz5 g) (hC2 : C2 ∈ cz5 g) (hne12 : C1 ≠ C2)
    (hXsub : X ⊆ C1 ∪ C2) (_hX1 : (X ∩ C1).Nonempty) (hX2 : (X ∩ C2).Nonempty)
    (hXnz : g.val X ≠ 0) (hmin : ∀ X' ⊆ X,g.val X' ≠ 0 -> X' = X \/ X' ⊆ C1 \/ X' ⊆ C2)
    (hX1_gt1 : 1 < #(X ∩ C1)) : ∃ B ⊆ X ∩ C1,B.Nonempty /\ g.val B = 0 := by
  classical
  rcases cza hg hge2 with ⟨_,_,hv1,_⟩;rcases cz1 hg hge2 with ⟨_,_,hC_disj,_,_⟩;have hC12 := hC_disj C1 hC1 C2 hC2 hne12;let X1 := X ∩ C1;let X2 := X ∩ C2;have hXeq : X = X1 ∪ X2 := cz3 hXsub;by_contra hno;push Not at hno
  have hB1 : ∀ B ⊆ X1,B.Nonempty -> g.val B = 1 := λ B => by
    induction B using Finset.induction with
    | empty => intro _ hne;exact absurd hne (by simp)
    | @insert a t ha ih =>
      intro hsub _;by_cases ht : t.Nonempty
      . exact (hg.val_insert_of_one ha (ih (by grind) ht)).resolve_left (hno _ hsub ⟨a,by simp⟩)
      . rw [not_nonempty_iff_eq_empty] at ht;subst ht;exact hv1 a
  exact czA hg (by grind [= disjoint_left,= mem_compl]) hX1_gt1 hX2 hB1 (λ A hA hAne B hB hBne hne => by
    by_contra hnz;rcases hmin (A ∪ B) (by grind) hnz with heq | h1 | h2
    . rcases hne with e | e
      . exact e (by ext x;have := Finset.ext_iff.mp (hXeq.symm.trans heq.symm) x;grind)
      . exact e (by ext x;have := Finset.ext_iff.mp (hXeq.symm.trans heq.symm) x;grind)
    . rcases hBne with ⟨b,hb⟩;exact disjoint_right.mp hC12 (inter_subset_right (hB hb)) (h1 (mem_union_right A hb))
    . rcases hAne with ⟨a,ha⟩;exact disjoint_left.mp hC12 (inter_subset_right (hA ha)) (h2 (mem_union_left B ha))) (hXeq ▸ hXnz)
def czD (g : Counter G) (D B : Finset V) : Prop :=
  B ⊆ D /\ B.Nonempty /\ g.val B ≠ 1 /\ ∀ B' ⊆ D,B'.Nonempty -> #B' < #B -> g.val B' = 1
def czs (g : Counter G) (D : Finset V) : Finset (Finset V) :=
  open scoped Classical in D.powerset.filter (czD g D)
lemma cz7 {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅)
    {C D : Finset V} (hC : C ∈ cz5 g) (hDC : D ⊆ C) {v : V} (hnbr : ∀ w,G.Adj v w -> w ∈ D) :
    ∃ B,czD g D B := by
  classical
  rcases cza hg hge2 with ⟨_,h0,hv1,hconn⟩;rcases czc hg hge2 with ⟨_,_,_,hna,hz⟩;rcases cz1 hg hge2 with ⟨hC_ne,hC_cov,hC_disj,hC_same,hC_diff⟩;rcases czz hg hge2 with ⟨hge_2,_⟩
  have hv_nbr : ∃ w,G.Adj v w := by
    rcases one_lt_card.mp (by omega : 1 < #(cz5 g)) with ⟨Ca,hCa,Cb,hCb,hneab⟩;rcases (hC_ne Ca hCa).1 with ⟨a,ha⟩;rcases (hC_ne Cb hCb).1 with ⟨b,hb⟩;have hdisj := hC_disj Ca hCa Cb hCb hneab;have hvc : ({v} : Finset V)ᶜ.Nonempty := if e : v = a then ⟨b,by grind [= disjoint_left,= mem_compl]⟩ else ⟨a,by grind [= disjoint_left,= mem_compl]⟩
    rcases hconn {v} ⟨v,by simp⟩ hvc with ⟨x,hx,w,_,hxw⟩;rw [mem_singleton] at hx;exact ⟨w,hx ▸ hxw⟩
  have hvC : v ∉ C := λ hvC => by rcases hv_nbr with ⟨w,hvw⟩;exact hna (hC_same C hC v hvC w (hDC (hnbr w hvw))) hvw
  have hex_u : ∃ u,u ∉ C /\ u ≠ v := by
    by_contra hno;push Not at hno
    have hf0 : cz0 G ∅ {v} = 0 := by
      have htot : cz0 G ∅ {v} = ∑ A ∈ C.powerset,(-1 : ℤ) ^ #A := by
        rw [← sum_congr rfl λ A hA => if_pos (⟨λ a ha b hb _ hadj => hna (hC_same C hC a (mem_powerset.mp hA ha) b (mem_powerset.mp hA hb)) hadj,
          empty_subset A,by grind [= disjoint_left,= mem_compl]⟩ : czd G A /\ ∅ ⊆ A /\ Disjoint A {v})]
        unfold cz0;symm;refine sum_subset (subset_univ _) λ A _ hA => if_neg λ ⟨_,_,hd⟩ => hA ?_;rw [mem_powerset];intro x hx;by_contra hxC;exact disjoint_left.mp hd hx (mem_singleton.mpr (hno x hxC))
      rw [htot,cz4,if_neg (hC_ne C hC).1.ne_empty]
    have hg0 : g.eval ∅ {v} = 0 := by rw [Counter.eval,hf0,mul_zero]
    have hg1 : g.eval ∅ {v} = 1 := by rw [g.eval_singleton_right (notMem_empty v)];change g.val ∅ - g.val {v} = 1;linarith [hv1 v]
    omega
  rcases hex_u with ⟨u,huC,huv⟩
  have huD0 : g.eval {u} D = 0 := by
    by_contra hnz
    rcases g.exists_adj_of_eval_ne_zero (by grind [= disjoint_left,= mem_compl]) hnz (by grind [= disjoint_left,= mem_compl]) (by grind [= disjoint_left,= mem_compl])
      (λ x hx hadj => huC (hDC (hnbr u ((mem_singleton.mp hx) ▸ hadj.symm)))) with ⟨w,_,hwD,_,hvw⟩
    exact hwD (hnbr w hvw)
  have hex_Z : ∃ k,∃ Z ⊆ D,Z.Nonempty /\ #Z = k /\ g.val (insert u Z) ≠ 0 := by
    by_contra hno;push Not at hno
    have hev := g.eval_eq_single_term (X := {u}) (Y := D) (Z0 := ∅) (by grind [= disjoint_left,= mem_compl]) (empty_subset _)
      λ Z hZD hne => by rw [singleton_union];exact hno #Z Z hZD (nonempty_iff_ne_empty.mpr hne) rfl
    simp only [card_empty,pow_zero,union_empty,one_mul,hv1 u] at hev;omega
  let k0 := Nat.find hex_Z;rcases Nat.find_spec hex_Z with ⟨Z,hZD,hZne,hZk0,hZnz⟩
  rcases hC_cov u with ⟨Cu,hCu,huCu⟩;have hneC : C ≠ Cu := λ e => huC (e ▸ huCu)
  have hZgt1 : 1 < #Z := by
    by_contra hle;have h1 : #Z = 1 := by have := card_pos.mpr hZne;omega
    rcases card_eq_one.mp h1 with ⟨z,rfl⟩;exact hZnz (hz (hC_diff Cu hCu C hC hneC.symm u huCu z (hDC (hZD (mem_singleton_self z)))))
  have hint : insert u Z ∩ C = Z := by ext x;grind
  rcases czx hg hge2 hC hCu hneC (X := insert u Z) (by grind) (hint.symm ▸ hZne)
    ⟨u,mem_inter.mpr ⟨mem_insert_self u Z,huCu⟩⟩ hZnz (λ X' hX' hX'nz => by
      by_cases huX' : u ∈ X'
      . by_cases hne' : (X'.erase u).Nonempty
        . have hge : k0 <= #(X'.erase u) := by
            by_contra hlt
            exact Nat.find_min hex_Z (Nat.lt_of_not_le hlt)
              ⟨X'.erase u,λ x hx => hZD ((mem_insert.mp (hX' (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)),hne',rfl,by rwa [insert_erase huX']⟩
          have heq : X'.erase u = Z := eq_of_subset_of_card_le (by grind) (by omega);exact Or.inl (by rw [← insert_erase huX',heq])
        . rw [not_nonempty_iff_eq_empty] at hne';exact Or.inr (Or.inr λ x hx => by
            by_cases e : x = u;exact e ▸ huCu;have := Finset.ext_iff.mp hne' x;grind)
      . exact Or.inr (Or.inl (by grind))) (hint.symm ▸ hZgt1) with ⟨B0,hB0s,hB0ne,hB0_0⟩
  have hex_B : ∃ k,∃ B ⊆ D,B.Nonempty /\ #B = k /\ g.val B ≠ 1 := ⟨#B0,B0,by grind,hB0ne,rfl,by omega⟩
  rcases Nat.find_spec hex_B with ⟨B,hBD,hBne,hBc,hBne1⟩;exact ⟨B,hBD,hBne,hBne1,λ B' h1 h2 hlt => by by_contra h;exact Nat.find_min hex_B (hBc ▸ hlt) ⟨B',h1,h2,rfl,h⟩⟩
lemma czi {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅)
    {C D B : Finset V} (hC : C ∈ cz5 g) (hDC : D ⊆ C) (hB : czD g D B) :
    g.val B = 0 /\ Even #B /\ 4 <= #B := by
  rcases cza hg hge2 with ⟨_,h0,hv1,_⟩;rcases cz1 hg hge2 with ⟨_,_,_,hC_same,_⟩;rcases hB with ⟨hBD,hBne,hBne1,hBmin⟩
  have hge3 : 3 <= #B := by
    by_contra hlt;have := card_pos.mpr hBne
    by_cases h1 : #B = 1
    . rcases card_eq_one.mp h1 with ⟨x,rfl⟩;exact hBne1 (hv1 x)
    . rcases card_eq_two.mp (by omega : #B = 2) with ⟨x,y,hxy,rfl⟩;exact hBne1 ((hC_same C hC x (hDC (hBD (by simp))) y (hDC (hBD (by simp)))).resolve_left hxy)
  have hB0 : g.val B = 0 := by rcases hBne with ⟨x,hx⟩;exact (hg.val_of_erase_one hx (hBmin _ (by grind) (card_pos.mp (by rw [card_erase_of_mem hx];omega)) (card_erase_lt_of_mem hx))).resolve_right hBne1
  have hev : Even #B := by
    have hz := g.eval_zerosum_two (X := ∅) (Y := B) (Z1 := ∅) (Z2 := B) (by grind) hBne (empty_subset _) Subset.rfl hBne.ne_empty.symm 1
      λ Z hZ h0' hneB => by rw [empty_union];exact hBmin Z (by grind) (nonempty_iff_ne_empty.mpr h0') (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZ,hneB⟩))
    have hle := hg.1 ∅ B (by grind) (by simpa using hBne);rw [hz,card_empty,pow_zero,empty_union,empty_union,h0,hB0] at hle;rcases Nat.even_or_odd #B with he | ho;exact he;rw [Odd.neg_one_pow ho] at hle;norm_num at hle
  exact ⟨hB0,hev,by rcases hev with ⟨m,hm⟩;omega⟩
lemma cz8 {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅)
    {C D : Finset V} (hC : C ∈ cz5 g) (hDC : D ⊆ C) (hhas : ∃ B,czD g D B) :
    ∃ P : Finset (Finset V),4 <= #P /\ IsPart D P (czs g D) := by
  classical
  rcases cza hg hge2 with ⟨_,h0,_,_⟩;rcases hhas with ⟨B0,hB0⟩;rcases czi hg hge2 hC hDC hB0 with ⟨_,hB0_ev,hB0_4⟩;let k := #B0
  have hall_c : ∀ B,czD g D B -> #B = k := λ B hB => by
    by_contra hne;rcases lt_or_gt_of_ne hne with h | h
    . exact hB.2.2.1 (hB0.2.2.2 B hB.1 hB.2.1 h)
    . exact hB0.2.2.1 (hB.2.2.2 B0 hB0.1 hB0.2.1 h)
  rcases czo (D := D) (ℋ := czs g D) (k := k)
    (λ B hB => by unfold czs at hB;exact ⟨mem_powerset.mp (mem_filter.mp hB).1,hall_c B (mem_filter.mp hB).2⟩)
    (λ X hXD hXc ⟨B,hBH,hBX⟩ => by
      have hB : czD g D B := by unfold czs at hBH;exact (mem_filter.mp hBH).2
      have hBc := hall_c B hB;rcases czi hg hge2 hC hDC hB with ⟨hB0',hBev,_⟩;have hodd : Odd (k - 1) := by rcases hB0_ev with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩
      rcases czy hg (by omega) (by omega) (by rw [h0,Odd.neg_one_pow hodd];ring)
        (λ Z hZD hZne hZlt => hB0.2.2.2 Z hZD hZne hZlt) hXD hXc hBX hBc hB0' with ⟨B',hB'X,hB'ne,hB'c,hB'0⟩
      have hB' : czD g D B' := ⟨by grind,card_pos.mp (by omega),by omega,λ Z hZD hZne hZlt => hB0.2.2.2 Z hZD hZne (by omega)⟩
      exact ⟨B,hBH,B',by unfold czs;exact mem_filter.mpr ⟨mem_powerset.mpr hB'.1,hB'⟩,hB'ne.symm,hBX,hB'X⟩) with ⟨P,hP⟩
  have hP4 : 4 <= #P := by
    choose cls hclsP hucls using λ u (hu : u ∈ B0) => hP.2.1 u (hB0.1 hu)
    have hinj : ∀ (a : V) (ha : a ∈ B0) (b : V) (hb : b ∈ B0),cls a ha = cls b hb -> a = b := λ a ha b hb heq => by
      by_contra hab
      exact ((hP.2.2.2 a (hB0.1 ha) b (hB0.1 hb) hab).mp ⟨cls a ha,hclsP a ha,hucls a ha,heq ▸ hucls b hb⟩)
        ⟨B0,by unfold czs;exact mem_filter.mpr ⟨mem_powerset.mpr hB0.1,hB0⟩,ha,hb⟩
    have hmap : #(B0.attach.image λ x => cls x.1 x.2) <= #P :=
      card_le_card λ p hp => by rcases mem_image.mp hp with ⟨x,_,rfl⟩;exact hclsP x.1 x.2
    rw [card_image_of_injective _ (λ x y hxy => Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)),card_attach] at hmap;omega
  exact ⟨P,hP4,hP⟩
lemma czF {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅)
    {C1 C2 D1 D2 : Finset V} {P1 P2 : Finset (Finset V)}
    (hC1 : C1 ∈ cz5 g) (hC2 : C2 ∈ cz5 g) (hne12 : C1 ≠ C2) (hD1 : D1 ⊆ C1) (hD2 : D2 ⊆ C2)
    (hP1_ge4 : 4 <= #P1) (hP1 : IsPart D1 P1 (czs g D1)) (hP2 : IsPart D2 P2 (czs g D2)) :
    (∃ p ∈ P1,∀ x ∈ D1,∀ y ∈ D2,G.Adj x y -> x ∈ p) ∨
    (∃ q ∈ P2,∀ x ∈ D1,∀ y ∈ D2,G.Adj x y -> y ∈ q) := by
  classical
  rcases cza hg hge2 with ⟨_,h0,_,_⟩;rcases czc hg hge2 with ⟨_,_,_,_,hz⟩;rcases cz1 hg hge2 with ⟨_,_,hC_disj,_,hC_diff⟩;have hC12 := hC_disj C1 hC1 C2 hC2 hne12;by_contra hne;push Not at hne;rcases hne with ⟨hno1,hno2⟩;let E : Finset V -> Finset V -> Prop := λ p q => ∃ x ∈ p,∃ y ∈ q,G.Adj x y
  rcases czk (P := P1) (Q := P2) (E := E)
    (λ p hp => by
      rcases hno1 p hp with ⟨x,hx1,y,hy2,hxy,hxp⟩;rcases hP1.2.1 x hx1 with ⟨p',hp',hxp'⟩;rcases hP2.2.1 y hy2 with ⟨q',hq',hyq'⟩;exact ⟨p',hp',q',hq',λ e => hxp (e ▸ hxp'),x,hxp',y,hyq',hxy⟩)
    (λ q hq => by
      rcases hno2 q hq with ⟨x,hx1,y,hy2,hxy,hyq⟩;rcases hP1.2.1 x hx1 with ⟨p',hp',hxp'⟩;rcases hP2.2.1 y hy2 with ⟨q',hq',hyq'⟩;exact ⟨p',hp',q',hq',λ e => hyq (e ▸ hyq'),x,hxp',y,hyq',hxy⟩)
    (card_pos.mp (by omega)) with
    ⟨p1,hp1,p2,hp2,q1,hq1,q2,hq2,hp12,hq12,⟨x1,hx1p1,y1,hy1q1,hadj1⟩,⟨x2,hx2p2,y2,hy2q2,hadj2⟩⟩
  rcases hP1.exists_mem_of_diff hp1 hp2 hp12 hx1p1 hx2p2 with ⟨B1,hB1f,hx1B1,hx2B1⟩;rcases hP2.exists_mem_of_diff hq1 hq2 hq12 hy1q1 hy2q2 with ⟨B2,hB2f,hy1B2,hy2B2⟩;have hB1 : czD g D1 B1 := by unfold czs at hB1f;exact (mem_filter.mp hB1f).2
  have hB2 : czD g D2 B2 := by unfold czs at hB2f;exact (mem_filter.mp hB2f).2
  rcases czi hg hge2 hC1 hD1 hB1 with ⟨hB1_0,hB1_ev,_⟩;rcases czi hg hge2 hC2 hD2 hB2 with ⟨hB2_0,hB2_ev,_⟩;have hB1C : B1 ⊆ C1 := Subset.trans hB1.1 hD1;have hB2C : B2 ⊆ C2 := Subset.trans hB2.1 hD2;have hBdisj : Disjoint B1 B2 := disjoint_of_subset_left hB1C (disjoint_of_subset_right hB2C hC12)
  have hB1s : ∀ Z ⊆ B1,Z.Nonempty -> Z ≠ B1 -> g.val Z = 1 := λ Z hZ hne hneB =>
    hB1.2.2.2 Z (Subset.trans hZ hB1.1) hne (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZ,hneB⟩))
  have hB2s : ∀ Z ⊆ B2,Z.Nonempty -> Z ≠ B2 -> g.val Z = 1 := λ Z hZ hne hneB =>
    hB2.2.2.2 Z (Subset.trans hZ hB2.1) hne (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZ,hneB⟩))
  have hprop0 : ∀ X1 ⊆ B1,X1.Nonempty -> X1 ≠ B1 -> ∀ X2 ⊆ B2,X2.Nonempty -> X2 ≠ B2 -> g.val (X1 ∪ X2) = 0 := by
    by_contra hbad;push Not at hbad
    have hex : ∃ s,∃ X1 ⊆ B1,X1.Nonempty /\ X1 ≠ B1 /\ ∃ X2 ⊆ B2,X2.Nonempty /\ X2 ≠ B2 /\ #X1 + #X2 = s /\ g.val (X1 ∪ X2) ≠ 0 := by rcases hbad with ⟨X1,h1,h2,h3,X2,h4,h5,h6,h7⟩;exact ⟨#X1 + #X2,X1,h1,h2,h3,X2,h4,h5,h6,rfl,h7⟩
    let s0 := Nat.find hex;rcases Nat.find_spec hex with ⟨X1,hX1B,hX1ne,hX1neB,X2,hX2B,hX2ne,hX2neB,hs0,hnz⟩
    have hi1 : (X1 ∪ X2) ∩ C1 = X1 := ext λ x => by
      simp only [mem_inter,mem_union];exact ⟨λ ⟨hx,hxC⟩ => hx.resolve_right λ hx2 => disjoint_left.mp hC12 hxC (hB2C (hX2B hx2)),λ hx => ⟨Or.inl hx,hB1C (hX1B hx)⟩⟩
    have hi2 : (X1 ∪ X2) ∩ C2 = X2 := ext λ x => by
      simp only [mem_inter,mem_union];exact ⟨λ ⟨hx,hxC⟩ => hx.resolve_left λ hx1 => disjoint_right.mp hC12 hxC (hB1C (hX1B hx1)),λ hx => ⟨Or.inr hx,hB2C (hX2B hx)⟩⟩
    have hmin_c : ∀ X' ⊆ X1 ∪ X2,g.val X' ≠ 0 -> X' = X1 ∪ X2 \/ X' ⊆ C1 \/ X' ⊆ C2 := λ X' hX' hX'nz => by
      let A := X' ∩ X1;let B := X' ∩ X2;have hX'eq : X' = A ∪ B := cz3 hX'
      by_cases hA : A.Nonempty
      . by_cases hB : B.Nonempty
        . left;by_contra hneX
          have hd1 := disjoint_of_subset_left hX1B (disjoint_of_subset_right hX2B hBdisj)
          have hlt : #A + #B < s0 := by have h1 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hX',hneX⟩);have hd2 : Disjoint A B := disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd1);rw [card_union_of_disjoint hd1,hX'eq,card_union_of_disjoint hd2] at h1;omega
          exact Nat.find_min hex hlt ⟨A,Subset.trans inter_subset_right hX1B,hA,λ e => hX1neB (Subset.antisymm hX1B (e ▸ inter_subset_right)),
            B,Subset.trans inter_subset_right hX2B,hB,λ e => hX2neB (Subset.antisymm hX2B (e ▸ inter_subset_right)),rfl,hX'eq ▸ hX'nz⟩
        . rw [not_nonempty_iff_eq_empty] at hB;exact Or.inr (Or.inl (by rw [hX'eq,hB,union_empty];exact Subset.trans inter_subset_right (Subset.trans hX1B hB1C)))
      . rw [not_nonempty_iff_eq_empty] at hA;exact Or.inr (Or.inr (by rw [hX'eq,hA,empty_union];exact Subset.trans inter_subset_right (Subset.trans hX2B hB2C)))
    by_cases hg1 : 1 < #X1
    . rcases czx hg hge2 hC1 hC2 hne12 (union_subset (Subset.trans (Subset.trans hX1B hB1C) subset_union_left) (Subset.trans (Subset.trans hX2B hB2C) subset_union_right))
        (hi1.symm ▸ hX1ne) (hi2.symm ▸ hX2ne) hnz hmin_c (hi1.symm ▸ hg1) with ⟨B,hBX,hBne,hB0⟩
      rw [hi1] at hBX;have := hB1s B (Subset.trans hBX hX1B) hBne (λ e => hX1neB (Subset.antisymm hX1B (e ▸ hBX)));omega
    . by_cases hg2 : 1 < #X2
      . rcases czx hg hge2 hC2 hC1 hne12.symm (X := X1 ∪ X2)
          (union_subset (Subset.trans (Subset.trans hX1B hB1C) subset_union_right) (Subset.trans (Subset.trans hX2B hB2C) subset_union_left))
          (hi2.symm ▸ hX2ne) (hi1.symm ▸ hX1ne) hnz
          (λ X' h1 h2 => by rcases hmin_c X' h1 h2 with h | h | h;exact Or.inl h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h))
          (hi2.symm ▸ hg2) with ⟨B,hBX,hBne,hB0⟩
        rw [hi2] at hBX;have := hB2s B (Subset.trans hBX hX2B) hBne (λ e => hX2neB (Subset.antisymm hX2B (e ▸ hBX)));omega
      . rcases card_eq_one.mp (by have := card_pos.mpr hX1ne;omega : #X1 = 1) with ⟨a,rfl⟩
        rcases card_eq_one.mp (by have := card_pos.mpr hX2ne;omega : #X2 = 1) with ⟨b,rfl⟩
        rw [singleton_union] at hnz;exact hnz (hz (hC_diff C1 hC1 C2 hC2 hne12 a (hB1C (hX1B (mem_singleton_self a))) b (hB2C (hX2B (mem_singleton_self b)))))
  have hcross := cze hg hBdisj (Or.inl rfl) hx1B1 hx2B1
    (λ e => disjoint_left.mp (hP1.2.2.1 p1 hp1 p2 hp2 hp12) hx1p1 (e ▸ hx2p2)) hy1B2 hy2B2
    (λ e => disjoint_left.mp (hP2.2.2.1 q1 hq1 q2 hq2 hq12) hy1q1 (e ▸ hy2q2)) hadj1 hadj2 hB1_0 hB2_0 hB1s hB2s hprop0
  have hev := g.eval_incexc_empty (X := ∅) (Y := B1 ∪ B2) (disjoint_empty_left _)
  rw [← sum_subset (union_subset (powerset_mono.mpr subset_union_left) (powerset_mono.mpr subset_union_right)) λ Z hZ hZn => by
    rw [empty_union,show Z = (Z ∩ B1) ∪ (Z ∩ B2) from cz3 (mem_powerset.mp hZ),
      hcross _ inter_subset_right (nonempty_iff_ne_empty.mpr λ he => hZn (mem_union_right _ (mem_powerset.mpr (by rw [cz3 (mem_powerset.mp hZ),he,empty_union];exact inter_subset_right))))
      _ inter_subset_right (nonempty_iff_ne_empty.mpr λ he => hZn (mem_union_left _ (mem_powerset.mpr (by rw [cz3 (mem_powerset.mp hZ),he,union_empty];exact inter_subset_right)))),mul_zero]] at hev
  have hsu := sum_union_inter (s₁ := B1.powerset) (s₂ := B2.powerset) (f := λ Z => (-1 : ℤ) ^ #Z * g.val (∅ ∪ Z))
  have hsumB : ∀ {B : Finset V},B.Nonempty -> Even #B -> g.val B = 0 -> (∀ Z ⊆ B,Z.Nonempty -> Z ≠ B -> g.val Z = 1) →
      ∑ Z ∈ B.powerset,(-1 : ℤ) ^ #Z * g.val (∅ ∪ Z) = 0 := λ {B} hne hB_ev hB0 hBs => by
    have h1 := cz9 hne (λ Z => if Z = ∅ then 1 else g.val Z) 1 (by rw [if_neg hne.ne_empty];exact hB0)
      λ Z hZ hneB => by by_cases h0' : Z = ∅;rw [if_pos h0'];rw [if_neg h0'];exact hBs Z hZ (nonempty_iff_ne_empty.mpr h0') hneB
    rw [Even.neg_one_pow hB_ev,mul_one,← add_sum_erase _ _ (empty_mem_powerset B),if_pos rfl,card_empty,pow_zero,mul_one] at h1;rw [← add_sum_erase _ _ (empty_mem_powerset B),card_empty,pow_zero,one_mul,empty_union,h0]
    have h2 : ∑ Z ∈ B.powerset.erase ∅,(-1 : ℤ) ^ #Z * g.val (∅ ∪ Z) =
        ∑ Z ∈ B.powerset.erase ∅,(-1 : ℤ) ^ #Z * (if Z = ∅ then 1 else g.val Z) :=
      sum_congr rfl λ Z hZ => by rw [empty_union,if_neg (ne_of_mem_erase hZ)]
    linarith
  rw [show B1.powerset ∩ B2.powerset = {∅} by ext Z;simp only [mem_inter,mem_powerset,mem_singleton];exact ⟨λ ⟨h1,h2⟩ => eq_empty_of_forall_notMem λ x hx => disjoint_left.mp hBdisj (h1 hx) (h2 hx),λ e => e ▸ ⟨empty_subset _,empty_subset _⟩⟩,
    sum_singleton,card_empty,pow_zero,empty_union,one_mul,h0,hsumB hB1.2.1 hB1_ev hB1_0 hB1s,hsumB hB2.2.1 hB2_ev hB2_0 hB2s] at hsu
  have hle := hg.1 ∅ (B1 ∪ B2) (disjoint_empty_left _) (by rw [empty_union];exact hB1.2.1.mono subset_union_left);rw [hev,abs_le] at hle;linarith
lemma czh {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅)
    {C1 C2 : Finset V} {P2 : Finset (Finset V)} (hC1 : C1 ∈ cz5 g) (hC2 : C2 ∈ cz5 g) (hne12 : C1 ≠ C2)
    (hP2_ge4 : 4 <= #P2) (hP2 : IsPart C2 P2 (czs g C2)) :
    ∀ p1 ∈ P2,∃ x ∈ C2,∃ y : V,y ∉ C1 /\ y ∉ C2 /\ G.Adj x y /\ x ∉ p1 := by
  classical
  rcases cza hg hge2 with ⟨_,_,_,hconn⟩;rcases cz1 hg hge2 with ⟨hC_ne,_,hC_disj,_,_⟩;intro p1 hp1;by_contra hno;push Not at hno;let A1 := C1.filter λ x => ∃ y ∈ C2,G.Adj x y;rcases one_lt_card.mp (by omega : 1 < #P2) with ⟨a,ha,b,hb,hab⟩;have ⟨p2,hp2,hp21⟩ : ∃ p2 ∈ P2,p2 ≠ p1 := if e : a = p1 then ⟨b,hb,e ▸ hab.symm⟩ else ⟨a,ha,e⟩;rcases (hP2.1 p2 hp2).1 with ⟨v,hvp2⟩;have hvC2 := (hP2.1 p2 hp2).2 hvp2
  have hv_nbr : ∀ w,G.Adj v w -> w ∈ A1 := λ w hvw => by
    have hw2 : w ∉ C2 := λ hw => (hC_ne C2 hC2).2 hvC2 hw hvw.ne hvw;have hw1 : w ∈ C1 := by by_contra h;have := hP2.2.2.1 p2 hp2 p1 hp1 hp21;have := hno v hvC2 w h hw2 hvw;grind [= disjoint_left,= mem_compl]
    exact mem_filter.mpr ⟨hw1,v,hvC2,hvw.symm⟩
  rcases cz8 hg hge2 hC1 (filter_subset _ C1) (cz7 hg hge2 hC1 (filter_subset _ C1) hv_nbr) with ⟨Q,hQ4,hQ⟩;rcases czF hg hge2 hC1 hC2 hne12 (filter_subset _ C1) Subset.rfl hQ4 hQ hP2 with ⟨q,hq,hq_all⟩ | ⟨p,hp,hp_all⟩
  . rcases one_lt_card.mp (by omega : 1 < #Q) with ⟨a,ha,b,hb,hab⟩;have ⟨q',hq',hne⟩ : ∃ q' ∈ Q,q' ≠ q := if e : a = q then ⟨b,hb,e ▸ hab.symm⟩ else ⟨a,ha,e⟩;rcases (hQ.1 q' hq').1 with ⟨x,hxq'⟩;rcases (mem_filter.mp ((hQ.1 q' hq').2 hxq')).2 with ⟨y,hyC2,hxy⟩;have := hQ.2.2.1 q' hq' q hq hne;have := hq_all x ((hQ.1 q' hq').2 hxq') y hyC2 hxy;grind [= disjoint_left,= mem_compl]
  . have hlt : #({p1,p} : Finset (Finset V)) < #P2 := by have := card_le_two (a := p1) (b := p);omega
    rcases exists_mem_notMem_of_card_lt_card hlt with ⟨p',hp',hnot⟩
    rcases (hP2.1 p' hp').1 with ⟨w,hwp'⟩;have hwC2 := (hP2.1 p' hp').2 hwp'
    rcases (hC_ne C1 hC1).1 with ⟨c1,hc1⟩;have hdisj12 := hC_disj C1 hC1 C2 hC2 hne12;rcases hconn {w} ⟨w,by simp⟩ ⟨c1,by grind [= disjoint_left,= mem_compl]⟩ with ⟨u,hu,z,_,huz⟩;rw [mem_singleton] at hu;subst u
    have hz2 : z ∉ C2 := λ hz => (hC_ne C2 hC2).2 hwC2 hz huz.ne huz;have hz1 : z ∈ C1 := by by_contra h;have := hP2.2.2.1 p' hp' p1 hp1 (by grind [= disjoint_left,= mem_compl]);have := hno w hwC2 z h hz2 huz;grind [= disjoint_left,= mem_compl]
    have := hP2.2.2.1 p' hp' p hp (by grind [= disjoint_left,= mem_compl]);have := hp_all z (mem_filter.mpr ⟨hz1,w,hwC2,huz.symm⟩) w hwC2 huz.symm;grind [= disjoint_left,= mem_compl]
lemma czL {g : Counter G} (hg : g.IsGood) (hG : ¬ HasForbiddenCycle' G)
    (hge2 : 2 <= g.val ∅) (hcard3 : #(cz5 g) = 3) : False := by
  classical
  rcases cza hg hge2 with ⟨hneV,_,_,_⟩;rcases cz1 hg hge2 with ⟨hC_ne,hC_cov,hC_disj,_,_⟩;rcases card_eq_three.mp hcard3 with ⟨Ca,Cb,Cc,hab,hac,hbc,hceq⟩;have hCa : Ca ∈ cz5 g := by rw [hceq];simp
  have hCb : Cb ∈ cz5 g := by rw [hceq];simp
  have hCc : Cc ∈ cz5 g := by rw [hceq];simp
  have htri : ∀ u : V,u ∈ Ca \/ u ∈ Cb \/ u ∈ Cc := λ u => by
    rcases hC_cov u with ⟨C,hC,hu⟩;rw [hceq] at hC;grind
  have hno_out : ∃ C1 C2 C3,cz5 g = {C1,C2,C3} /\ C1 ≠ C2 /\ C1 ≠ C3 /\ C2 ≠ C3 /\ ∃ v ∈ C2,∀ x ∈ C1,¬ G.Adj v x := by
    let col : V -> Fin 3 := λ u => if u ∈ Ca then 0 else if u ∈ Cb then 1 else 2
    have hcol : ∀ u v,G.Adj u v -> col u ≠ col v := λ u v huv => by
      dsimp only [col]
      by_cases hua : u ∈ Ca <;> by_cases hva : v ∈ Ca
      . exact absurd huv ((hC_ne Ca hCa).2 hua hva huv.ne)
      . rw [if_pos hua,if_neg hva];split_ifs <;> decide
      . rw [if_neg hua,if_pos hva];split_ifs <;> decide
      . by_cases hub : u ∈ Cb <;> by_cases hvb : v ∈ Cb
        . exact absurd huv ((hC_ne Cb hCb).2 hub hvb huv.ne)
        . rw [if_neg hua,if_pos hub,if_neg hva,if_neg hvb];decide
        . rw [if_neg hua,if_neg hub,if_neg hva,if_pos hvb];decide
        . exact absurd huv ((hC_ne Cc hCc).2 ((htri u).resolve_left hua |>.resolve_left hub) ((htri v).resolve_left hva |>.resolve_left hvb) huv.ne)
    have hnot : ¬ ∀ u,∃ v,G.Adj u v /\ col v = col u + 1 := λ hout => hG (czl G col hcol hout)
    push Not at hnot;rcases hnot with ⟨v,hv⟩
    by_cases hva : v ∈ Ca
    . refine ⟨Cb,Ca,Cc,by rw [hceq];ext X;simp [or_left_comm],hab.symm,hbc,hac,v,hva,λ x hxb hadj => ?_⟩
      have := hC_disj Ca hCa Cb hCb hab;exact hv x hadj (by simp [col,hva,show x ∉ Ca by grind,hxb])
    . by_cases hvb : v ∈ Cb
      . refine ⟨Cc,Cb,Ca,by rw [hceq];ext X;simp [or_left_comm,or_comm],hbc.symm,hac.symm,hab.symm,v,hvb,λ x hxc hadj => ?_⟩
        have := hC_disj Ca hCa Cc hCc hac;have := hC_disj Cb hCb Cc hCc hbc;exact hv x hadj (by simp [col,hva,hvb,show x ∉ Ca by grind,show x ∉ Cb by grind])
      . refine ⟨Ca,Cc,Cb,by rw [hceq];ext X;simp [or_comm],hac,hab,hbc.symm,v,(htri v).resolve_left hva |>.resolve_left hvb,λ x hxa hadj => ?_⟩
        exact hv x hadj (by simp [col,hva,hvb,hxa])
  rcases hno_out with ⟨C1,C2,C3,hcomp3,h12,h13,h23,v,hvC2,hv_no1⟩;have hC1 : C1 ∈ cz5 g := by rw [hcomp3];simp
  have hC2 : C2 ∈ cz5 g := by rw [hcomp3];simp
  have hC3 : C3 ∈ cz5 g := by rw [hcomp3];simp
  have hcov3 : ∀ u : V,u ∈ C1 \/ u ∈ C2 \/ u ∈ C3 := λ u => by
    rcases hC_cov u with ⟨C,hC,hu⟩;rw [hcomp3] at hC;simp only [mem_insert,mem_singleton] at hC;rcases hC with rfl | rfl | rfl <;> tauto
  rcases cz8 hg hge2 hC3 Subset.rfl (cz7 hg hge2 hC3 Subset.rfl (v := v) λ w hvw =>
    (hcov3 w).resolve_left (λ h => hv_no1 w h hvw) |>.resolve_left (λ h => (hC_ne C2 hC2).2 hvC2 h hvw.ne hvw)) with ⟨P3,hP3_4,hP3⟩
  have hno_base : ∀ {Cx Cy},cz5 g = {Cx,Cy,C3} -> Cx ≠ Cy -> Cx ≠ C3 -> Cy ≠ C3 -> ¬ ∃ B,czD g Cy B :=
    λ {Cx Cy} heq hxy hx3 hy3 hCy_has => by
      have hCx : Cx ∈ cz5 g := by rw [heq];simp
      have hCy : Cy ∈ cz5 g := by rw [heq];simp
      have hcov' : ∀ u : V,u ∈ Cx \/ u ∈ Cy \/ u ∈ C3 := λ u => by rcases hC_cov u with ⟨C,hC,hu⟩;rw [heq] at hC;grind
      rcases cz8 hg hge2 hCy Subset.rfl hCy_has with ⟨Py,hPy_4,hPy⟩;rcases czF hg hge2 hCy hC3 hy3 Subset.rfl Subset.rfl hPy_4 hPy hP3 with ⟨p,hp,hp_all⟩ | ⟨q,hq,hq_all⟩
      . rcases czh hg hge2 hCx hCy hxy hPy_4 hPy p hp with ⟨x,hxCy,y,hyCx,hyCy,hxy_a,hxp⟩;exact hxp (hp_all x hxCy y ((hcov' y).resolve_left hyCx |>.resolve_left hyCy) hxy_a)
      . rcases czh hg hge2 hCx hC3 hx3 hP3_4 hP3 q hq with ⟨x,hxC3,y,hyCx,hyC3,hxy_a,hxq⟩;exact hxq (hq_all y ((hcov' y).resolve_left hyCx |>.resolve_right hyC3) x hxC3 hxy_a.symm)
  have hC2_no := hno_base hcomp3 h12 h13 h23;have hC1_no := hno_base (by rw [hcomp3];ext X;simp [or_left_comm]) h12.symm h23 h13
  have hC1_val1 : g.val C1 = 1 := by
    by_contra hne1;have hex : ∃ k,∃ B ⊆ C1,B.Nonempty /\ #B = k /\ g.val B ≠ 1 := ⟨#C1,C1,Subset.rfl,(hC_ne C1 hC1).1,rfl,hne1⟩
    rcases Nat.find_spec hex with ⟨B,hB1,hBne,hBc,hBne1⟩;exact hC1_no ⟨B,hB1,hBne,hBne1,λ B' h1 h2 hlt => by by_contra h;exact Nat.find_min hex (hBc ▸ hlt) ⟨B',h1,h2,rfl,h⟩⟩
  have hdisj12 := hC_disj C1 hC1 C2 hC2 h12
  rcases g.exists_adj_of_eval_ne_zero (X := C1) (Y := ∅) (v := v) (by grind [= disjoint_left,= mem_compl]) (by change g.val C1 ≠ 0;omega)
    (by grind) (notMem_empty v) (λ x hx hxv => hv_no1 x hx hxv.symm) with ⟨u,huC1,_,huNC1,hvu⟩
  have huC3 : u ∈ C3 := (hcov3 u).resolve_left huC1 |>.resolve_left λ hu => (hC_ne C2 hC2).2 hvC2 hu hvu.ne hvu
  exact hC2_no (cz7 hg hge2 hC2 Subset.rfl (v := u) λ w huw =>
    (hcov3 w).resolve_left (λ h => huNC1 w h huw.symm) |>.resolve_right (λ h => (hC_ne C3 hC3).2 huC3 h huw.ne huw))
lemma czH {g : Counter G} (hg : g.IsGood) (hge2 : 2 <= g.val ∅) (hcard4 : #(cz5 g) = 4) :
    ∃ C1 C2 C3 C4 : Finset V,cz5 g = {C1,C2,C3,C4} ∧
      C1 ≠ C2 /\ C1 ≠ C3 /\ C1 ≠ C4 /\ C2 ≠ C3 /\ C2 ≠ C4 /\ C3 ≠ C4 ∧
      ∀ x y : V,G.Adj x y -> x ∈ C1 \/ y ∈ C1 := by
  classical
  rcases cza hg hge2 with ⟨_,_,_,hconn⟩;rcases cz1 hg hge2 with ⟨hC_ne,hC_cov,hC_disj,_,hC_diff⟩;let e := (Fintype.equivFinOfCardEq (show Fintype.card (cz5 g) = 4 by simp [hcard4])).symm
  let K : Fin 4 -> Finset V := λ i => (e i).1;have hKinj : Function.Injective K := λ i j h => e.injective (Subtype.ext h);have hKmem : ∀ i,K i ∈ cz5 g := λ i => (e i).2;have hKsurj : ∀ C ∈ cz5 g,∃ i,K i = C := λ C hC => ⟨e.symm ⟨C,hC⟩,by simp [K]⟩
  let E : Fin 4 -> Fin 4 -> Prop := λ i j => i ≠ j /\ ∃ x ∈ K i,∃ y ∈ K j,G.Adj x y;have hEsym : ∀ {i j},E i j -> E j i := λ ⟨hne,x,hx,y,hy,hxy⟩ => ⟨hne.symm,y,hy,x,hx,hxy.symm⟩
  have hEdeg : ∀ i : Fin 4,∃ j : Fin 4,E i j := λ i => by
    let j : Fin 4 := if i = 0 then 1 else 0;have hij : i ≠ j := by fin_cases i <;> decide
    rcases (hC_ne (K j) (hKmem j)).1 with ⟨y,hy⟩;have hdisj := hC_disj (K i) (hKmem i) (K j) (hKmem j) (hKinj.ne hij);rcases hconn (K i) (hC_ne (K i) (hKmem i)).1 ⟨y,by grind [= disjoint_left,= mem_compl]⟩ with ⟨x,hx,z,hzn,hxz⟩
    rcases hC_cov z with ⟨Cz,hCz,hzCz⟩;rcases hKsurj Cz hCz with ⟨l,rfl⟩;exact ⟨l,λ h => hzn (h ▸ hzCz),x,hx,z,hzCz,hxz⟩
  have hEno2 : ∀ i j k l : Fin 4,i ≠ j -> i ≠ k -> i ≠ l -> j ≠ k -> j ≠ l -> k ≠ l -> ¬ (E i j /\ E k l) :=
    λ i j k l hij hik hil hjk hjl hkl ⟨⟨_,a,ha,b,hb,hab⟩,⟨_,c,hc,d,hd,hcd⟩⟩ => by
      have hev := czE hg hge2 (hC_diff _ (hKmem i) _ (hKmem j) (hKinj.ne hij) a ha b hb)
        (hC_diff _ (hKmem i) _ (hKmem k) (hKinj.ne hik) a ha c hc) (hC_diff _ (hKmem i) _ (hKmem l) (hKinj.ne hil) a ha d hd)
        (hC_diff _ (hKmem j) _ (hKmem k) (hKinj.ne hjk) b hb c hc) (hC_diff _ (hKmem j) _ (hKmem l) (hKinj.ne hjl) b hb d hd)
        (hC_diff _ (hKmem k) _ (hKmem l) (hKinj.ne hkl) c hc d hd)
      rw [g.val_eq_zero_of_adj (X := {a,b,c}) (by simp) (by simp) hab,g.val_eq_zero_of_adj (X := {a,b,d}) (by simp) (by simp) hab,
        g.val_eq_zero_of_adj (X := {a,c,d}) (by simp) (by simp) hcd,g.val_eq_zero_of_adj (X := {b,c,d}) (by simp) (by simp) hcd,
        g.val_eq_zero_of_adj (X := {a,b,c,d}) (by simp) (by simp) hab] at hev
      have := hg.1 ∅ {a,b,c,d} (by grind [= disjoint_left,= mem_compl]) ⟨a,by simp⟩;grind [= disjoint_left,= mem_compl]
  have hcenter : ∃ i0 : Fin 4,∀ i j : Fin 4,E i j -> i = i0 \/ j = i0 := by
    by_contra hnc;push Not at hnc
    rcases hEdeg 0 with ⟨b,h0b⟩;have hb0 : b ≠ 0 := h0b.1.symm
    have hcd : ∃ c d : Fin 4,c ≠ 0 /\ c ≠ b /\ d ≠ 0 /\ d ≠ b /\ c ≠ d /\ ∀ x : Fin 4,x = 0 \/ x = b \/ x = c \/ x = d := by
      fin_cases b
      . exact absurd rfl hb0
      . exact ⟨2,3,by decide,by decide,by decide,by decide,by decide,λ x => by fin_cases x <;> decide⟩
      . exact ⟨1,3,by decide,by decide,by decide,by decide,by decide,λ x => by fin_cases x <;> decide⟩
      . exact ⟨1,2,by decide,by decide,by decide,by decide,by decide,λ x => by fin_cases x <;> decide⟩
    rcases hcd with ⟨c,d,hc0,hcb,hd0,hdb,hcd_ne,hall⟩;have hncd : ¬ E c d := λ h => hEno2 0 b c d hb0.symm hc0.symm hd0.symm hcb.symm hdb.symm hcd_ne ⟨h0b,h⟩
    have hst : ∀ u v : Fin 4,u ≠ v -> u ≠ c -> u ≠ d -> v ≠ c -> v ≠ d -> (∀ x,x = u \/ x = v \/ x = c \/ x = d) →
        E u v -> E c u -> False := λ u v huv huc hud hvc hvd hall' huv' hcu => by
      rcases hEdeg d with ⟨xd,hxd⟩
      have hxdu : xd = u := by
        rcases hall' xd with h | h | h | h;exact h
        . exact absurd ⟨hcu,h ▸ hxd⟩ (hEno2 c u d v huc.symm hcd_ne hvc.symm hud huv hvd.symm)
        . exact absurd (hEsym (h ▸ hxd)) hncd
        . exact absurd h.symm hxd.1
      subst xd;rcases hnc u with ⟨i,j,hij,hiu,hju⟩;rcases (hall' i).resolve_left hiu with hi | hi | hi <;> rcases (hall' j).resolve_left hju with hj | hj | hj
      . exact hij.1 (hi.trans hj.symm)
      . exact hEno2 d u v c hud.symm hvd.symm hcd_ne.symm huv huc hvc ⟨hxd,hi ▸ hj ▸ hij⟩
      . exact hEno2 c u v d huc.symm hvc.symm hcd_ne huv hud hvd ⟨hcu,hi ▸ hj ▸ hij⟩
      . exact hEno2 d u c v hud.symm hcd_ne.symm hvd.symm huc huv hvc.symm ⟨hxd,hi ▸ hj ▸ hij⟩
      . exact hij.1 (hi.trans hj.symm)
      . exact hncd (hi ▸ hj ▸ hij)
      . exact hEno2 c u d v huc.symm hcd_ne hvc.symm hud huv hvd.symm ⟨hcu,hi ▸ hj ▸ hij⟩
      . exact hncd (hEsym (hi ▸ hj ▸ hij))
      . exact hij.1 (hi.trans hj.symm)
    rcases hEdeg c with ⟨xc,hxc⟩;rcases hall xc with h | h | h | h
    . exact hst 0 b hb0.symm hc0.symm hd0.symm hcb.symm hdb.symm hall h0b (h ▸ hxc)
    . exact hst b 0 hb0 hcb.symm hdb.symm hc0.symm hd0.symm (λ x => by rcases hall x with h' | h' | h' | h' <;> tauto) (hEsym h0b) (h ▸ hxc)
    . exact hxc.1 h.symm
    . exact hncd (h ▸ hxc)
  rcases hcenter with ⟨i0,hi0⟩
  have hoth : ∃ i1 i2 i3 : Fin 4,i0 ≠ i1 /\ i0 ≠ i2 /\ i0 ≠ i3 /\ i1 ≠ i2 /\ i1 ≠ i3 /\ i2 ≠ i3 /\ ∀ j,j = i0 \/ j = i1 \/ j = i2 \/ j = i3 := by
    fin_cases i0
    . exact ⟨1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,λ j => by fin_cases j <;> decide⟩
    . exact ⟨0,2,3,by decide,by decide,by decide,by decide,by decide,by decide,λ j => by fin_cases j <;> decide⟩
    . exact ⟨0,1,3,by decide,by decide,by decide,by decide,by decide,by decide,λ j => by fin_cases j <;> decide⟩
    . exact ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide,λ j => by fin_cases j <;> decide⟩
  rcases hoth with ⟨i1,i2,i3,h01,h02,h03,h12,h13,h23,hall4⟩;refine ⟨K i0,K i1,K i2,K i3,?_,hKinj.ne h01,hKinj.ne h02,hKinj.ne h03,hKinj.ne h12,hKinj.ne h13,hKinj.ne h23,λ x y hxy => ?_⟩
  . ext C;simp only [mem_insert,mem_singleton]
    exact ⟨λ hC => by rcases hKsurj C hC with ⟨j,rfl⟩;rcases hall4 j with rfl | rfl | rfl | rfl <;> tauto,
      λ h => by rcases h with rfl | rfl | rfl | rfl <;> exact hKmem _⟩
  . rcases hC_cov x with ⟨Cx,hCx,hxCx⟩;rcases hC_cov y with ⟨Cy,hCy,hyCy⟩;rcases hKsurj Cx hCx with ⟨ix,rfl⟩;rcases hKsurj Cy hCy with ⟨iy,rfl⟩;rcases hi0 ix iy ⟨λ h => (hC_ne (K ix) hCx).2 hxCx (h ▸ hyCy) hxy.ne hxy,x,hxCx,y,hyCy,hxy⟩ with rfl | rfl
    . exact Or.inl hxCx
    . exact Or.inr hyCy
lemma czG {C1 : Finset V} {Comp : Fin 3 -> Finset V}
    (hC1_ind : czd G C1) (hall_C1 : ∀ x y,G.Adj x y -> x ∈ C1 \/ y ∈ C1)
    (hComp_ne : ∀ i : Fin 3,(Comp i).Nonempty) (hComp_d1 : ∀ i,Disjoint (Comp i) C1)
    (hComp_d : ∀ i j,i ≠ j -> Disjoint (Comp i) (Comp j)) (hcov : ∀ u,u ∉ C1 -> ∃ i : Fin 3,u ∈ Comp i)
    (hC1_nbr : ∀ x ∈ C1,∀ i j : Fin 3,i ≠ j -> (∀ y ∈ Comp i,¬ G.Adj x y) -> ∃ z ∈ Comp j,G.Adj x z)
    (h_nbr : ∀ i j : Fin 3,i ≠ j -> ∀ u ∈ Comp i,∃ x ∈ C1,G.Adj u x /\ ∀ y ∈ Comp j,¬ G.Adj x y) :
    HasForbiddenCycle' G := by
  classical
  let U := {u : V // u ∉ C1};have hUne : Nonempty U := by rcases hComp_ne 0 with ⟨u,hu⟩;have := hComp_d1 0;exact ⟨⟨u,by grind [= disjoint_left,= mem_compl]⟩⟩
  choose clsU hclsM using λ u : U => hcov u.1 u.2
  have hclsEq : ∀ (u : U) i,u.1 ∈ Comp i -> clsU u = i := λ u i hi => by
    by_contra hne;have := hComp_d _ _ hne;have := hclsM u;grind [= disjoint_left,= mem_compl]
  let J : U -> U -> Prop := λ u v => clsU v = clsU u + 1 /\ ∃ x ∈ C1,G.Adj u.1 x /\ G.Adj v.1 x /\ ∀ y ∈ Comp (clsU u - 1),¬ G.Adj x y;have hJirr : ∀ u : U,¬ J u u := λ u h => by have h1 := h.1;generalize clsU u = c at h1;fin_cases c <;> simp at h1
  have hJout : ∀ u : U,∃ v : U,J u v := λ u => by
    rcases h_nbr (clsU u) (clsU u - 1) (by generalize clsU u = c;fin_cases c <;> decide) u.1 (hclsM u) with ⟨x,hxC1,hux,hxno⟩;rcases hC1_nbr x hxC1 (clsU u - 1) (clsU u + 1) (by generalize clsU u = c;fin_cases c <;> decide) hxno with ⟨v0,hv0,hxv0⟩;have hv0n : v0 ∉ C1 := by have := hComp_d1 (clsU u + 1);grind [= disjoint_left,= mem_compl]
    exact ⟨⟨v0,hv0n⟩,hclsEq ⟨v0,hv0n⟩ _ hv0,x,hxC1,hux,hxv0.symm,hxno⟩
  rcases czb J hJirr hJout with ⟨m,hm2,w,hw⟩;rcases czw (by omega) (λ i => clsU (w i)) (λ i j h => ((hw i j).mpr h).1) with ⟨k,rfl⟩;have hk_pos : 0 < k := by omega
  choose x hxC1 hxw0 hxw1 hxno using λ t : Fin (3 * k) =>
    ((hw t ⟨(t.val + 1) % (3 * k),Nat.mod_lt _ (by omega)⟩).mpr rfl).2
  have hmod1 : ∀ a : ℕ,a < 3 * k -> (a + 1) % (3 * k) = if a + 1 < 3 * k then a + 1 else 0 := λ a ha => by
    split_ifs with h;exact Nat.mod_eq_of_lt h;rw [show a + 1 = 3 * k by omega,Nat.mod_self]
  have hx_iff : ∀ t s : Fin (3 * k),G.Adj (x t) (w s).1 ↔ s = t \/ (t.val + 1) % (3 * k) = s.val := λ t s => by
    refine ⟨λ hadj => ?_,λ h => h.elim (λ e => e ▸ (hxw0 t).symm) λ hn => by
      rw [show s = ⟨(t.val + 1) % (3 * k),Nat.mod_lt _ (by omega)⟩ from Fin.ext hn.symm];exact (hxw1 t).symm⟩
    have hc : clsU (w s) = clsU (w t) \/ clsU (w s) = clsU (w t) + 1 \/ clsU (w s) = clsU (w t) - 1 := by generalize clsU (w s) = a;generalize clsU (w t) = b;fin_cases a <;> fin_cases b <;> decide
    rcases hc with hs | hn | hp
    . left;have h1 := ((hw t ⟨(t.val + 1) % (3 * k),Nat.mod_lt _ (by omega)⟩).mpr rfl).1
      have hmod := (hw s ⟨(t.val + 1) % (3 * k),Nat.mod_lt _ (by omega)⟩).mp ⟨hs.symm ▸ h1,x t,hxC1 t,hadj.symm,hxw1 t,hs.symm ▸ hxno t⟩;dsimp at hmod;rw [hmod1 s.val s.isLt,hmod1 t.val t.isLt] at hmod;apply Fin.ext;split_ifs at hmod <;> omega
    . exact Or.inr ((hw t s).mp ⟨hn,x t,hxC1 t,hxw0 t,hadj.symm,hxno t⟩)
    . exact absurd hadj (hxno t (w s).1 (hp ▸ hclsM (w s)))
  let cyc : Fin (3 * (2 * k)) -> V := λ i => if i.val % 2 = 0 then (w ⟨i.val / 2,by omega⟩).1 else x ⟨i.val / 2,by omega⟩
  have hcyc_inj : Function.Injective cyc := λ i j hij => by
    have hi := i.isLt;have hj := j.isLt
    by_cases hi2 : i.val % 2 = 0 <;> by_cases hj2 : j.val % 2 = 0
    . simp only [cyc,if_pos hi2,if_pos hj2] at hij;have := congrArg Fin.val (w.injective (Subtype.ext hij));dsimp at this;exact Fin.ext (by omega)
    . simp only [cyc,if_pos hi2,if_neg hj2] at hij;exact absurd (hij ▸ hxC1 _) (w _).2
    . simp only [cyc,if_neg hi2,if_pos hj2] at hij;exact absurd (hij.symm ▸ hxC1 _) (w _).2
    . simp only [cyc,if_neg hi2,if_neg hj2] at hij;let ti : Fin (3 * k) := ⟨i.val / 2,by omega⟩;let tj : Fin (3 * k) := ⟨j.val / 2,by omega⟩
      have r1 := (hx_iff ti tj).mp (hij ▸ (hxw0 tj).symm);have r2 := (hx_iff ti ⟨(tj.val + 1) % (3 * k),Nat.mod_lt _ (by omega)⟩).mp (hij ▸ (hxw1 tj).symm)
      have hti : ti = tj := by
        rcases r1 with he | hs1;exact he.symm;rcases r2 with he2 | hs2
        . exfalso;have hv2 := congrArg Fin.val he2;dsimp at hv2
          rw [hmod1 ti.val ti.isLt] at hs1;rw [hmod1 tj.val tj.isLt] at hv2;split_ifs at hs1 hv2 <;> omega
        . exfalso;dsimp at hs2;have h1 := hs2.symm.trans hs1;rw [hmod1 tj.val tj.isLt] at h1;split_ifs at h1 <;> omega
      have := congrArg Fin.val hti;dsimp [ti,tj] at this;exact Fin.ext (by omega)
  refine ⟨2 * k,by omega,⟨cyc,hcyc_inj⟩,λ i j => ?_⟩
  have hi := i.isLt;have hj := j.isLt
  have hmod2 : ∀ a : ℕ,a < 3 * (2 * k) -> (a + 1) % (3 * (2 * k)) = if a + 1 < 3 * (2 * k) then a + 1 else 0 := λ a ha => by
    split_ifs with h;exact Nat.mod_eq_of_lt h;rw [show a + 1 = 3 * (2 * k) by omega,Nat.mod_self]
  have hms : ∀ a b : Fin (3 * (2 * k)),a.val % 2 = 0 -> b.val % 2 ≠ 0 →
      (((a.val + 1) % (3 * (2 * k)) = b.val \/ (b.val + 1) % (3 * (2 * k)) = a.val) ↔
        (⟨a.val / 2,by omega⟩ : Fin (3 * k)) = ⟨b.val / 2,by omega⟩ \/ (b.val / 2 + 1) % (3 * k) = a.val / 2) := λ a b ha2 hb2 => by
    rw [hmod2 a.val a.isLt,hmod2 b.val b.isLt,hmod1 (b.val / 2) (by omega),Fin.ext_iff];dsimp;split_ifs <;> omega
  by_cases hi2 : i.val % 2 = 0 <;> by_cases hj2 : j.val % 2 = 0
  . simp only [Function.Embedding.coeFn_mk,cyc,if_pos hi2,if_pos hj2]
    exact ⟨λ h => absurd h λ h => (hall_C1 _ _ h).elim (w _).2 (w _).2,
      λ h => by rw [hmod2 i.val hi,hmod2 j.val hj] at h;split_ifs at h <;> omega⟩
  . simp only [Function.Embedding.coeFn_mk,cyc,if_pos hi2,if_neg hj2];rw [SimpleGraph.adj_comm,hx_iff,hms i j hi2 hj2]
  . simp only [Function.Embedding.coeFn_mk,cyc,if_neg hi2,if_pos hj2];rw [hx_iff,← hms j i hj2 hi2,or_comm]
  . simp only [Function.Embedding.coeFn_mk,cyc,if_neg hi2,if_neg hj2]
    exact ⟨λ h => absurd h (hC1_ind (hxC1 _) (hxC1 _) h.ne),
      λ h => by rw [hmod2 i.val hi,hmod2 j.val hj] at h;split_ifs at h <;> omega⟩
lemma czK {g : Counter G} (hg : g.IsGood) (hG : ¬ HasForbiddenCycle' G)
    (hge2 : 2 <= g.val ∅) (hcard4 : #(cz5 g) = 4) : False := by
  classical
  rcases cz1 hg hge2 with ⟨hC_ne,hC_cov,hC_disj,_,_⟩;rcases czH hg hge2 hcard4 with ⟨C1,C2,C3,C4,hcomp4,h12,h13,h14,h23,h24,h34,hall_C1⟩;have hC1 : C1 ∈ cz5 g := by rw [hcomp4];simp
  have hC2 : C2 ∈ cz5 g := by rw [hcomp4];simp
  have hC3 : C3 ∈ cz5 g := by rw [hcomp4];simp
  have hC4 : C4 ∈ cz5 g := by rw [hcomp4];simp
  have hcov4 : ∀ u : V,u ∈ C1 \/ u ∈ C2 \/ u ∈ C3 \/ u ∈ C4 := λ u => by
    rcases hC_cov u with ⟨C,hC,hu⟩;rw [hcomp4] at hC;simp only [mem_insert,mem_singleton] at hC;rcases hC with rfl | rfl | rfl | rfl <;> tauto
  let Comp : Fin 3 -> Finset V := ![C2,C3,C4];have hCm : ∀ i : Fin 3,Comp i ∈ cz5 g := λ i => by fin_cases i <;> assumption
  have hCn1 : ∀ i : Fin 3,Comp i ≠ C1 := λ i => by fin_cases i <;> exact Ne.symm (by assumption)
  have hCinj : Function.Injective Comp := λ i j hij => by
    fin_cases i <;> fin_cases j <;> dsimp [Comp] at hij
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  have hCnoB : ∀ i : Fin 3,¬ ∃ B,czD g (Comp i) B := λ i hhas => by
    rcases cz8 hg hge2 (hCm i) Subset.rfl hhas with ⟨Pi,hPi4,hPi⟩;rcases card_pos.mp (by omega : 0 < #Pi) with ⟨p0,hp0⟩;rcases czh hg hge2 hC1 (hCm i) (hCn1 i).symm hPi4 hPi p0 hp0 with ⟨x,hx,y,hy1,_,hxy,_⟩;have := hC_disj C1 hC1 (Comp i) (hCm i) (hCn1 i).symm;have := hall_C1 x y hxy;grind
  have hijk3 : ∀ i j l : Fin 3,i ≠ j -> l = i \/ l = j \/ l = -(i + j) := by decide
  have hC1_nbr : ∀ x ∈ C1,∀ i j : Fin 3,i ≠ j -> (∀ y ∈ Comp i,¬ G.Adj x y) -> ∃ z ∈ Comp j,G.Adj x z :=
    λ x hxC1 i j hij hno_i => by
      by_contra hno_j;push Not at hno_j
      exact hCnoB (-(i + j)) (cz7 hg hge2 (hCm _) Subset.rfl (v := x) λ w hxw => by
        have hw1 : w ∉ C1 := λ hw => (hC_ne C1 hC1).2 hxC1 hw hxw.ne hxw;rcases (hcov4 w).resolve_left hw1 with hw | hw | hw
        . exact ((hijk3 i j 0 hij).resolve_left (λ e => hno_i w (e ▸ hw) hxw) |>.resolve_left (λ e => hno_j w (e ▸ hw) hxw)) ▸ hw
        . exact ((hijk3 i j 1 hij).resolve_left (λ e => hno_i w (e ▸ hw) hxw) |>.resolve_left (λ e => hno_j w (e ▸ hw) hxw)) ▸ hw
        . exact ((hijk3 i j 2 hij).resolve_left (λ e => hno_i w (e ▸ hw) hxw) |>.resolve_left (λ e => hno_j w (e ▸ hw) hxw)) ▸ hw)
  have hCval1 : ∀ j : Fin 3,g.val (Comp j) = 1 := λ j => by
    by_contra hne1;have hex : ∃ k,∃ B ⊆ Comp j,B.Nonempty /\ #B = k /\ g.val B ≠ 1 := ⟨#(Comp j),Comp j,Subset.rfl,(hC_ne _ (hCm j)).1,rfl,hne1⟩;rcases Nat.find_spec hex with ⟨B,hB1,hBne,hBc,hBne1⟩;exact hCnoB j ⟨B,hB1,hBne,hBne1,λ B' h1 h2 hlt => by by_contra h;exact Nat.find_min hex (hBc ▸ hlt) ⟨B',h1,h2,rfl,h⟩⟩
  have h_nbr : ∀ i j : Fin 3,i ≠ j -> ∀ u ∈ Comp i,∃ x ∈ C1,G.Adj u x /\ ∀ y ∈ Comp j,¬ G.Adj x y := λ i j hij u hu => by
    have hdij := hC_disj _ (hCm i) _ (hCm j) (hCinj.ne hij);have hdi1 := hC_disj _ (hCm i) C1 hC1 (hCn1 i);have hdj1 := hC_disj _ (hCm j) C1 hC1 (hCn1 j)
    rcases g.exists_adj_of_eval_ne_zero (X := Comp j) (Y := ∅) (v := u) (by grind [= disjoint_left,= mem_compl])
      (by change g.val (Comp j) ≠ 0;rw [hCval1 j];omega) (by grind) (notMem_empty u)
      (λ y hy hyu => by have := hall_C1 y u hyu;grind) with ⟨x,_,_,hxNj,hux⟩
    exact ⟨x,(hall_C1 u x hux).resolve_left (by grind),hux,λ y hy hxy => hxNj y hy hxy.symm⟩
  exact hG (czG (hC_ne C1 hC1).2 hall_C1 (λ i => (hC_ne _ (hCm i)).1)
    (λ i => hC_disj _ (hCm i) C1 hC1 (hCn1 i)) (λ i j hij => hC_disj _ (hCm i) _ (hCm j) (hCinj.ne hij))
    (λ u hu => by rcases (hcov4 u).resolve_left hu with h | h | h;exact ⟨0,h⟩;exact ⟨1,h⟩;exact ⟨2,h⟩) hC1_nbr h_nbr)
theorem czm {g : Counter G} (hg : g.IsGood)
    (hG : ¬ HasForbiddenCycle' G) : |g.val ∅| <= 1 := by
  classical
  have hnot : ∀ {h : Counter G},h.IsGood -> 2 <= h.val ∅ -> False := λ {h} hh hge2 => by
    rcases czz hh hge2 with ⟨hge_2,hle_4⟩
    by_cases h2 : #(cz5 h) = 2
    . rcases card_eq_two.mp h2 with ⟨C1,C2,h12,hcomp2⟩;have hC1 : C1 ∈ cz5 h := by rw [hcomp2];simp
      have hC2 : C2 ∈ cz5 h := by rw [hcomp2];simp
      rcases cz1 hh hge2 with ⟨hC_ne,hC_cov,_,_,_⟩;have hcov2 : ∀ u : V,u ∈ C1 \/ u ∈ C2 := λ u => by rcases hC_cov u with ⟨C,hC,hu⟩;rw [hcomp2] at hC;grind
      rcases (hC_ne C1 hC1).1 with ⟨v,hvC1⟩
      rcases cz8 hh hge2 hC2 Subset.rfl (cz7 hh hge2 hC2 Subset.rfl (v := v) λ w hvw =>
        (hcov2 w).resolve_left λ hw => (hC_ne C1 hC1).2 hvC1 hw hvw.ne hvw) with ⟨P2,hP2_4,hP2⟩
      rcases card_pos.mp (by omega : 0 < #P2) with ⟨p0,hp0⟩;rcases czh hh hge2 hC1 hC2 h12 hP2_4 hP2 p0 hp0 with ⟨_,_,y,hy1,hy2,_,_⟩;exact (hcov2 y).elim hy1 hy2
    . by_cases h3 : #(cz5 h) = 3
      . exact czL hh hG hge2 h3
      . exact czK hh hG hge2 (by omega)
  by_contra hgt
  by_cases hp : 2 <= g.val ∅
  . exact hnot hg hp
  . exact hnot hg.neg (by rw [Counter.val_neg];grind)
end Sec4
section Main
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
lemma czj {G : SimpleGraph V} {X Y : Finset V}
    (hXY : Disjoint X Y) (hXind : czd G X) :
    open scoped Classical in
    let S : Finset V := univ.filter (λ w => w ∉ X /\ w ∉ Y /\ ∀ x ∈ X,¬ G.Adj x w)
    ∀ Z : Finset (S : Set V),
      cz0 G (X ∪ Z.map (Function.Embedding.subtype (S : Set V))) Y =
        (-1 : ℤ) ^ #X * cz0 (G.induce (S : Set V)) Z ∅ := by
  classical
  intro S Z;let emb : (S : Set V) ↪ V := Function.Embedding.subtype (S : Set V)
  have hdisjX : ∀ B : Finset (S : Set V),Disjoint X (B.map emb) := λ B =>
    disjoint_left.mpr λ x hx hB => by rcases mem_map.mp hB with ⟨w,_,rfl⟩;exact (mem_filter.mp w.2).2.1 hx
  have hdisjY : ∀ B : Finset (S : Set V),Disjoint (B.map emb) Y := λ B =>
    disjoint_left.mpr λ x hB hxY => by rcases mem_map.mp hB with ⟨w,_,rfl⟩;exact (mem_filter.mp w.2).2.2.1 hxY
  have hind_iff : ∀ B : Finset (S : Set V),czd (G.induce (S : Set V)) B ↔ czd G (X ∪ B.map emb) := λ B =>
    ⟨λ hB a ha b hb hab hadj => by
      rcases mem_union.mp ha with haX | haB <;> rcases mem_union.mp hb with hbX | hbB
      . exact hXind haX hbX hab hadj
      . rcases mem_map.mp hbB with ⟨wb,_,rfl⟩;exact (mem_filter.mp wb.2).2.2.2 a haX hadj
      . rcases mem_map.mp haB with ⟨wa,_,rfl⟩;exact (mem_filter.mp wa.2).2.2.2 b hbX hadj.symm
      . rcases mem_map.mp haB with ⟨wa,hwa,rfl⟩;rcases mem_map.mp hbB with ⟨wb,hwb,rfl⟩;exact hB hwa hwb (λ e => hab (congrArg Subtype.val e)) hadj,
     λ hI a ha b hb hab hadj => hI (mem_union_right X (mem_map_of_mem emb ha)) (mem_union_right X (mem_map_of_mem emb hb))
      (λ e => hab (Subtype.ext e)) hadj⟩
  unfold cz0;rw [mul_sum];symm;let filtA := (univ : Finset (Finset V)).filter λ A => X ⊆ A /\ A \ X ⊆ S
  have hsubA : (∑ A : Finset V,if czd G A /\ X ∪ Z.map emb ⊆ A /\ Disjoint A Y then (-1 : ℤ) ^ #A else 0) =
      ∑ A ∈ filtA,if czd G A /\ X ∪ Z.map emb ⊆ A /\ Disjoint A Y then (-1 : ℤ) ^ #A else 0 := by
    symm;refine sum_subset (subset_univ _) λ A _ hA => if_neg λ ⟨hI,hXA,hAY⟩ => hA ?_
    have hXs : X ⊆ A := by grind
    refine mem_filter.mpr ⟨mem_univ _,hXs,λ w hw => ?_⟩;rcases mem_sdiff.mp hw with ⟨hwA,hwX⟩;exact mem_filter.mpr ⟨mem_univ _,hwX,disjoint_left.mp hAY hwA,λ x hx hadj => hI (hXs hx) hwA hadj.ne hadj⟩
  rw [hsubA]
  refine sum_nbij' (λ B => X ∪ B.map emb) (λ A => (A \ X).subtype (· ∈ S))
    (λ B _ => mem_filter.mpr ⟨mem_univ _,subset_union_left,λ w hw => by
      rcases mem_sdiff.mp hw with ⟨hwU,hwX⟩;rcases mem_map.mp ((mem_union.mp hwU).resolve_left hwX) with ⟨z,_,rfl⟩;exact z.2⟩)
    (λ _ _ => mem_univ _)
    (λ B _ => ext λ z => by
      simp only [mem_subtype,mem_sdiff,mem_union,mem_map]
      exact ⟨λ ⟨h1,h2⟩ => by rcases h1.resolve_left h2 with ⟨w,hw,hwz⟩;exact (Subtype.ext hwz) ▸ hw,
        λ hz => ⟨Or.inr ⟨z,hz,rfl⟩,(mem_filter.mp z.2).2.1⟩⟩)
    (λ A hA => by
      rcases (mem_filter.mp hA).2 with ⟨hXA,hAS⟩;ext w;simp only [mem_union,mem_map,mem_subtype,mem_sdiff]
      exact ⟨λ hw => hw.elim (λ h => hXA h) (λ ⟨z,⟨hzA,_⟩,hzw⟩ => hzw ▸ hzA),
        λ hwA => if hwX : w ∈ X then Or.inl hwX else Or.inr ⟨⟨w,hAS (mem_sdiff.mpr ⟨hwA,hwX⟩)⟩,⟨hwA,hwX⟩,rfl⟩⟩)
    λ B _ => by
      have hZsub : Z ⊆ B ↔ Z.map emb ⊆ X ∪ B.map emb := ⟨λ h => Subset.trans (map_subset_map.mpr h) subset_union_right,
        λ h z hz => by rcases mem_map.mp ((mem_union.mp (h (mem_map_of_mem emb hz))).resolve_left (mem_filter.mp z.2).2.1) with ⟨w,hw,hwz⟩;exact (Subtype.ext hwz) ▸ hw⟩
      have hcond : (czd (G.induce (S : Set V)) B /\ Z ⊆ B /\ Disjoint B ∅) ↔
          (czd G (X ∪ B.map emb) /\ X ∪ Z.map emb ⊆ X ∪ B.map emb /\ Disjoint (X ∪ B.map emb) Y) := by
        rw [hind_iff B,hZsub,union_subset_iff]
        exact ⟨λ ⟨h1,h2,_⟩ => ⟨h1,⟨subset_union_left,h2⟩,disjoint_union_left.mpr ⟨hXY,hdisjY B⟩⟩,
          λ ⟨h1,⟨_,h2⟩,_⟩ => ⟨h1,h2,disjoint_empty_right B⟩⟩
      by_cases h : czd (G.induce (S : Set V)) B /\ Z ⊆ B /\ Disjoint B ∅
      . rw [if_pos h,if_pos (hcond.mp h),card_union_of_disjoint (hdisjX B),card_map,pow_add]
      . rw [if_neg h,if_neg (mt hcond.mpr h),mul_zero]
theorem czI : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n -> ∀ (G : SimpleGraph V),¬ HasForbiddenCycle' G →
    ∀ g : Counter G,|g.val ∅| <= 1 /\ ∀ u v : V,|g.val {u} - g.val {v}| <= 1 := by
  intro n;induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard G hG g;classical
    have hS_lt : ∀ X Y : Finset V,(X ∪ Y).Nonempty →
        let S : Finset V := univ.filter λ w => w ∉ X /\ w ∉ Y /\ ∀ x ∈ X,¬ G.Adj x w
        Fintype.card (S : Set V) < n := λ X Y hne => by
      intro S;rw [show Fintype.card (S : Set V) = #S from Fintype.card_coe S,← hcard,← card_univ];refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,λ heq => ?_⟩);rcases hne with ⟨z,hz⟩;rcases (mem_filter.mp (heq ▸ mem_univ z)).2 with ⟨h1,h2,_⟩;exact (mem_union.mp hz).elim h1 h2
    have h1 : ∀ X Y : Finset V,Disjoint X Y -> (X ∪ Y).Nonempty -> |cz0 G X Y| <= 1 := λ X Y hXY hne => by
      by_cases hXind : czd G X
      . have heq := czj hXY hXind ∅;simp only [map_empty,union_empty] at heq;rw [heq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        simpa [Counter.val,Counter.eval] using
          (ih _ (hS_lt X Y hne) _ rfl (G.induce _) (λ h => hG (czf G _ h)) ⟨1,Or.inl rfl⟩).1
      . rw [cz2 hXind];norm_num
    have hgood : g.IsGood := by
      refine ⟨λ X Y hXY hne => by rw [g.abs_eval_eq];exact h1 X Y hXY hne,λ X Y hXY hne u v hu hv => ?_⟩
      rw [show |g.eval (insert u X) Y - g.eval (insert v X) Y| = |cz0 G (insert u X) Y - cz0 G (insert v X) Y| by
        simp only [Counter.eval];rw [← mul_sub,abs_mul,g.abs_sign,one_mul]]
      by_cases hXind : czd G X
      . let S : Finset V := univ.filter λ w => w ∉ X /\ w ∉ Y /\ ∀ x ∈ X,¬ G.Adj x w
        have hnotind : ∀ z,z ∉ X ∪ Y -> z ∉ S -> ¬ czd G (insert z X) := λ z hz hzS hI => hzS
          (mem_filter.mpr ⟨mem_univ _,by grind,by grind,λ x hx hadj => hI (mem_insert_of_mem hx) (mem_insert_self z X) hadj.ne hadj⟩)
        by_cases huS : u ∈ S
        . by_cases hvS : v ∈ S
          . have hequ := czj hXY hXind ({⟨u,huS⟩} : Finset (S : Set V));have heqv := czj hXY hXind ({⟨v,hvS⟩} : Finset (S : Set V));simp only [map_singleton,union_singleton] at hequ heqv;change cz0 G (insert u X) Y = _ at hequ;change cz0 G (insert v X) Y = _ at heqv;rw [hequ,heqv,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
            simpa [Counter.val,Counter.eval] using
              (ih _ (hS_lt X Y hne) _ rfl (G.induce _) (λ h => hG (czf G _ h)) ⟨1,Or.inl rfl⟩).2
                ⟨u,huS⟩ ⟨v,hvS⟩
          . rw [cz2 (hnotind v hv hvS),sub_zero];exact h1 (insert u X) Y (by grind) ⟨u,by simp⟩
        . rw [cz2 (hnotind u hu huS),zero_sub,abs_neg];exact h1 (insert v X) Y (by grind) ⟨v,by simp⟩
      . rw [cz2 (λ h => hXind (h.mono (by exact_mod_cast subset_insert u X))),
          cz2 (λ h => hXind (h.mono (by exact_mod_cast subset_insert v X)))];norm_num
    exact ⟨czm hgood hG,czp hgood⟩
end Main
theorem abs_eulerIndep_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ¬ HasForbiddenCycle G) : |eulerIndep G| <= 1 := by
  let g : Counter G := ⟨1,Or.inl rfl⟩;have h := (czI n (Fin n) (Fintype.card_fin n) G hG g).1
  simpa [Counter.val,Counter.eval,g,czg] using h
end OMA.Arxiv2009.CSSS

namespace OMA.Arxiv2009.MV
open OMA.S_arxiv_2009_11077
open CategoryTheory Limits AlgebraicTopology
open scoped BigOperators
abbrev WedgeSpheres (k : ℕ) [NeZero k] : Type :=
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single (0 : Fin k) 1
  {x : EuclideanSpace ℝ (Fin k) // dist x e0 = 1 \/ dist x (-e0) = 1}
section Setup
abbrev Mod2 := ModuleCat.{0} (ZMod 2)
abbrev mz0C := ChainComplex Mod2 ℕ
abbrev R2 : Mod2 := ModuleCat.of (ZMod 2) (ZMod 2)
abbrev Sing (X : Type) [TopologicalSpace X] : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)
abbrev mzb (X : Type) [TopologicalSpace X] : mz0C := (Sing X).chainComplex R2
abbrev mzw (n : ℕ) (X : Type) [TopologicalSpace X] : Mod2 := (mzb X).homology n
abbrev mz4 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    mzb X ⟶ mzb Y := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) R2
abbrev mz0Y (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    mzw n X ⟶ mzw n Y := HomologicalComplex.homologyMap (mz4 f) n
abbrev Δop (n : ℕ) : SimplexCategoryᵒᵖ := .op (SimplexCategory.mk n)
abbrev mz1g (n : ℕ) : mz0C ⥤ Mod2 :=
  HomologicalComplex.eval Mod2 (ComplexShape.down ℕ) n
lemma mz0e {A B : Mod2} (f : A ⟶ B) : f + f = 0 := by ext x;change f x + f x = 0;rw [← two_smul (ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul]
lemma mz0X {A B : Mod2} (f : A ⟶ B) : -f = f := by rw [neg_eq_iff_add_eq_zero,mz0e]
lemma mzK {A B : Mod2} (k : ℕ) (f : A ⟶ B) : ((-1 : ℤ) ^ k) • f = f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_comm,mul_smul,ih,neg_one_zsmul,mz0X]
lemma mz04 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) : mz0Y n f = mz0Y n g :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H R2 n
def mza {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : mzw n X ≅ mzw n Y where
  hom := mz0Y n e.toFun
  inv := mz0Y n e.invFun
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp,
      show mz4 e.toFun ≫ mz4 e.invFun = mz4 (e.invFun.comp e.toFun) by
        rw [← Functor.map_comp];rfl]
    calc HomologicalComplex.homologyMap (mz4 (e.invFun.comp e.toFun)) n
        = HomologicalComplex.homologyMap (mz4 (ContinuousMap.id X)) n :=
          mz04 e.left_inv.some n
      _ = 𝟙 _ := by rw [show mz4 (ContinuousMap.id X) = 𝟙 (mzb X) by simp [mz4],
          HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp,
      show mz4 e.invFun ≫ mz4 e.toFun = mz4 (e.toFun.comp e.invFun) by
        rw [← Functor.map_comp];rfl]
    calc HomologicalComplex.homologyMap (mz4 (e.toFun.comp e.invFun)) n
        = HomologicalComplex.homologyMap (mz4 (ContinuousMap.id Y)) n :=
          mz04 e.right_inv.some n
      _ = 𝟙 _ := by rw [show mz4 (ContinuousMap.id Y) = 𝟙 (mzb Y) by simp [mz4],
          HomologicalComplex.homologyMap_id]
def mz7 {A B : Mod2} (e : A ≅ B) : A ≃ₗ[ZMod 2] B where
  toFun := e.hom
  invFun := e.inv
  map_add' := map_add e.hom.hom
  map_smul' := map_smul e.hom.hom
  left_inv _ := by simp
  right_inv _ := by simp
def mz18 (α : Type) [Fintype α] [DecidableEq α] :
    (∐ λ _ : α ↦ R2) ≅ ModuleCat.of (ZMod 2) (α -> ZMod 2) where
  hom := Sigma.desc λ a ↦
    ModuleCat.ofHom (LinearMap.single (R := ZMod 2) (φ := λ _ : α ↦ ZMod 2) a)
  inv := ModuleCat.ofHom
    { toFun := λ f ↦ ∑ a : α,(Sigma.ι (λ _ : α ↦ R2) a) (f a)
      map_add' := λ _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := λ r f ↦ by
        simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum];exact Finset.sum_congr rfl λ a _ ↦ map_smul (Sigma.ι (λ _ : α ↦ R2) a).hom r (f a) }
  hom_inv_id := colimit.hom_ext λ j ↦ ModuleCat.hom_ext (LinearMap.ext λ r ↦ by
    have hdesc : (Sigma.ι (λ _ : α ↦ R2) j.as ≫ Sigma.desc (λ a ↦ ModuleCat.ofHom
        (LinearMap.single (R := ZMod 2) (φ := λ _ : α ↦ ZMod 2) a))) r = Pi.single j.as r := by
      rw [colimit.ι_desc];rfl
    change ∑ a : α,(Sigma.ι (λ _ : α ↦ R2) a) ((Sigma.ι (λ _ : α ↦ R2) j.as ≫
      Sigma.desc (λ a ↦ ModuleCat.ofHom
        (LinearMap.single (R := ZMod 2) (φ := λ _ : α ↦ ZMod 2) a))) r a) =
      (Sigma.ι (λ _ : α ↦ R2) j.as) r
    rw [hdesc,Finset.sum_eq_single j.as]
    . simp
    . intro a _ ha;simp [Pi.single_eq_of_ne ha]
    . intro h;exact (h (Finset.mem_univ _)).elim)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext λ f ↦ funext λ b ↦ by
    have hdesc : ∀ a : α,(Sigma.desc (λ a' ↦ ModuleCat.ofHom
        (LinearMap.single (R := ZMod 2) (φ := λ _ : α ↦ ZMod 2) a')))
        ((Sigma.ι (λ _ : α ↦ R2) a) (f a)) = Pi.single a (f a) := λ a ↦
      ConcreteCategory.congr_hom (colimit.ι_desc (Cofan.mk (ModuleCat.of (ZMod 2) (α -> ZMod 2))
        (λ a' ↦ ModuleCat.ofHom
          (LinearMap.single (R := ZMod 2) (φ := λ _ : α ↦ ZMod 2) a'))) ⟨a⟩) (f a)
    change (Sigma.desc (λ a' ↦ ModuleCat.ofHom
        (LinearMap.single (R := ZMod 2) (φ := λ _ : α ↦ ZMod 2) a')))
      (∑ a : α,(Sigma.ι (λ _ : α ↦ R2) a) (f a)) b = f b
    rw [map_sum];simp_rw [hdesc];rw [Finset.sum_apply,Finset.sum_eq_single b]
    . simp
    . intro a _ ha;simp [Pi.single_eq_of_ne ha.symm]
    . intro h;exact (h (Finset.mem_univ _)).elim)
lemma mz0y (α : Type) [Fintype α] :
    Module.Finite (ZMod 2) (∐ λ _ : α ↦ R2 : Mod2) ∧
      Module.finrank (ZMod 2) (∐ λ _ : α ↦ R2 : Mod2) = Fintype.card α := by
  classical
  let le := mz7 (mz18 α);exact ⟨Module.Finite.equiv le.symm,by rw [le.finrank_eq,Module.finrank_pi]⟩
lemma mzd (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] {n : ℕ} (hn : n ≠ 0) : IsZero (mzw n X) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace Mod2 n R2 (TopCat.of X) hn
lemma mzL (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] [Fintype X] :
    Module.Finite (ZMod 2) (mzw 0 X) /\ Module.finrank (ZMod 2) (mzw 0 X) = Fintype.card X := by
  let e : mzw 0 X ≅ ∐ λ _ : X ↦ R2 :=
    singularHomologyFunctorZeroOfTotallyDisconnectedSpace Mod2 R2 (TopCat.of X)
  let le := mz7 e;have ⟨hfin,hdim⟩ := mz0y X;exact ⟨Module.Finite.equiv le.symm,by rw [le.finrank_eq,hdim]⟩
lemma mz5 (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) : IsZero (mzw n X) :=
  IsZero.of_iso (mzd Unit hn)
    (mza (ContractibleSpace.hequiv_unit (X := X)).some n)
lemma mz6 (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Module.Finite (ZMod 2) (mzw 0 X) /\ Module.finrank (ZMod 2) (mzw 0 X) = 1 := by
  let e : mzw 0 X ≅ ∐ λ _ : ZerothHomotopy (TopCat.of X) ↦ R2 :=
    TopCat.singularHomology₀Iso (TopCat.of X) R2
  let le := mz7 e
  let u : Unique (ZerothHomotopy (TopCat.of X)) := Nonempty.some (by
    rw [unique_iff_subsingleton_and_nonempty]
    exact ⟨inferInstanceAs (Subsingleton (ZerothHomotopy X)),
      inferInstanceAs (Nonempty (ZerothHomotopy X))⟩)
  have ⟨hfin,hdim⟩ := @mz0y (ZerothHomotopy (TopCat.of X)) (@Unique.fintype _ u);exact ⟨Module.Finite.equiv le.symm,by rw [le.finrank_eq,hdim,@Fintype.card_unique _ u _]⟩
lemma mz0E (A B : Mod2) [Module.Finite (ZMod 2) A] [Module.Finite (ZMod 2) B] :
    Module.Finite (ZMod 2) (A ⊞ B : Mod2) ∧
      Module.finrank (ZMod 2) (A ⊞ B : Mod2) =
        Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B := by
  let fst : (A ⊞ B : Mod2) ⟶ A := biprod.fst;let snd : (A ⊞ B : Mod2) ⟶ B := biprod.snd;let inl : A ⟶ (A ⊞ B : Mod2) := biprod.inl;let inr : B ⟶ (A ⊞ B : Mod2) := biprod.inr
  let le : (A ⊞ B : Mod2) ≃ₗ[ZMod 2] (A × B) :=
    { toFun := λ x ↦ (fst x,snd x)
      invFun := λ p ↦ inl p.1 + inr p.2
      map_add' := λ _ _ ↦ by ext <;> simp
      map_smul' := λ _ _ ↦ by ext <;> simp
      left_inv := λ x ↦ ConcreteCategory.congr_hom (biprod.total (X := A) (Y := B)) x
      right_inv := λ p ↦ by
        ext
        . change fst (inl p.1 + inr p.2) = p.1;rw [map_add]
          exact (congr_arg₂ (· + ·) (by rw [← ConcreteCategory.comp_apply,biprod.inl_fst];rfl)
            (by rw [← ConcreteCategory.comp_apply,biprod.inr_fst];rfl)).trans (add_zero _)
        . change snd (inl p.1 + inr p.2) = p.2;rw [map_add]
          exact (congr_arg₂ (· + ·) (by rw [← ConcreteCategory.comp_apply,biprod.inl_snd];rfl)
            (by rw [← ConcreteCategory.comp_apply,biprod.inr_snd];rfl)).trans (zero_add _) }
  exact ⟨Module.Finite.equiv le.symm,by rw [le.finrank_eq,Module.finrank_prod]⟩
def mzW (K L : mz0C) (n : ℕ) :
    (K ⊞ L).homology n ≅ K.homology n ⊞ L.homology n where
  hom := biprod.lift (HomologicalComplex.homologyMap biprod.fst n)
    (HomologicalComplex.homologyMap biprod.snd n)
  inv := biprod.desc (HomologicalComplex.homologyMap biprod.inl n)
    (HomologicalComplex.homologyMap biprod.inr n)
  hom_inv_id := by
    rw [biprod.lift_desc,← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_add,
      biprod.total,HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    . rw [biprod.inl_desc_assoc,Category.assoc,biprod.lift_fst,
        ← HomologicalComplex.homologyMap_comp,biprod.inl_fst,
        HomologicalComplex.homologyMap_id,Category.comp_id,biprod.inl_fst]
    . rw [biprod.inl_desc_assoc,Category.assoc,biprod.lift_snd,
        ← HomologicalComplex.homologyMap_comp,biprod.inl_snd,
        HomologicalComplex.homologyMap_zero,Category.comp_id,biprod.inl_snd]
    . rw [biprod.inr_desc_assoc,Category.assoc,biprod.lift_fst,
        ← HomologicalComplex.homologyMap_comp,biprod.inr_fst,
        HomologicalComplex.homologyMap_zero,Category.comp_id,biprod.inr_fst]
    . rw [biprod.inr_desc_assoc,Category.assoc,biprod.lift_snd,
        ← HomologicalComplex.homologyMap_comp,biprod.inr_snd,
        HomologicalComplex.homologyMap_id,Category.comp_id,biprod.inr_snd]
lemma mz0M {A B : Mod2} (hA : IsZero A) (hB : IsZero B) : IsZero (A ⊞ B : Mod2) := by
  rw [IsZero.iff_id_eq_zero,← biprod.total,hA.eq_of_tgt biprod.fst 0,hB.eq_of_tgt biprod.snd 0,
    zero_comp,zero_comp,add_zero]
lemma mzn {A : Mod2} (hA : IsZero A) :
    Module.Finite (ZMod 2) A /\ Module.finrank (ZMod 2) A = 0 := by
  have : Subsingleton A := ⟨λ x y ↦ by
    have h0 : (𝟙 A : A ⟶ A) = 0 := hA.eq_of_src _ _
    rw [show x = 0 by simpa using ConcreteCategory.congr_hom h0 x,
        show y = 0 by simpa using ConcreteCategory.congr_hom h0 y]⟩
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩
lemma mz0f {A B C D : Mod2} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (h1 : (ShortComplex.mk f g hfg).Exact) (h2 : (ShortComplex.mk g h hgh).Exact)
    (hA : IsZero A) (hD : IsZero D) : IsIso g := by
  have : Mono g := (ShortComplex.mk f g hfg).exact_iff_mono (hA.eq_of_src _ _) |>.mp h1;have : Epi g := (ShortComplex.mk g h hgh).exact_iff_epi (hD.eq_of_tgt _ _) |>.mp h2;exact isIso_of_mono_of_epi g
lemma mz16 {A B C D : Mod2} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hfg : f ≫ g = 0) (hgh : g ≫ h = 0) [Mono f] [Epi h]
    (h1 : (ShortComplex.mk f g hfg).Exact) (h2 : (ShortComplex.mk g h hgh).Exact)
    [Module.Finite (ZMod 2) B] [Module.Finite (ZMod 2) C] [Module.Finite (ZMod 2) D] :
    Module.Finite (ZMod 2) A ∧
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) C =
        Module.finrank (ZMod 2) B + Module.finrank (ZMod 2) D := by
  have hf_inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance;have hh_surj : Function.Surjective h.hom := (ModuleCat.epi_iff_surjective h).mp inferInstance;have h1' : LinearMap.range f.hom = LinearMap.ker g.hom := h1.moduleCat_range_eq_ker;have h2' : LinearMap.range g.hom = LinearMap.ker h.hom := h2.moduleCat_range_eq_ker;have h_g_rn := LinearMap.finrank_range_add_finrank_ker g.hom;have h_h_rn := LinearMap.finrank_range_add_finrank_ker h.hom;rw [← h1',LinearMap.finrank_range_of_inj hf_inj] at h_g_rn;rw [LinearMap.range_eq_top.mpr hh_surj,finrank_top,← h2'] at h_h_rn;exact ⟨Module.Finite.of_injective f.hom hf_inj,by omega⟩
end Setup
section AffineSubdivision
abbrev Δ (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))
abbrev Aff (n : ℕ) (Y : Type) : Type := (Fin (n + 1) -> Y) →₀ ZMod 2
lemma mz0m {n : ℕ} {Y : Type} (c : Aff n Y) : c + c = 0 := by
  ext v;simp only [Finsupp.coe_add,Pi.add_apply,Finsupp.coe_zero,Pi.zero_apply];have : ∀ x : ZMod 2,x + x = 0 := by decide
  exact this _
lemma mzm {n : ℕ} {Y M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    {f g : Aff n Y →ₗ[ZMod 2] M} (h : ∀ v,f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  refine Finsupp.lhom_ext' λ v ↦ LinearMap.ext λ r ↦ ?_;have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,h1,map_smul,h]
def mzo {n : ℕ} {Y : Type} (i : Fin (n + 2)) (v : Fin (n + 2) -> Y) : Fin (n + 1) -> Y :=
  v ∘ Fin.succAbove i
def mzz {n : ℕ} {Y : Type} : Aff (n + 1) Y →ₗ[ZMod 2] Aff n Y :=
  Finsupp.lsum (ZMod 2) λ v ↦
    LinearMap.toSpanSingleton (ZMod 2) (Aff n Y)
      (∑ i : Fin (n + 2),Finsupp.single (mzo i v) 1)
@[simp]
lemma mzB {n : ℕ} {Y : Type} (v : Fin (n + 2) -> Y) :
    mzz (Finsupp.single v 1) = ∑ i : Fin (n + 2),Finsupp.single (mzo i v) 1 := by
  simp [mzz]
def affAug {Y : Type} : Aff 0 Y →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) λ _ ↦ LinearMap.id
@[simp]
lemma mz0P {Y : Type} (v : Fin 1 -> Y) :
    affAug (Finsupp.single v 1) = 1 := by
  simp [affAug]
lemma mz1d {Y : Type} (c : Aff 1 Y) : affAug (mzz c) = 0 := by
  have h : (affAug (Y := Y)).comp (mzz (n := 0) (Y := Y)) = 0 := by
    refine mzm λ v ↦ ?_
    simp only [LinearMap.comp_apply,LinearMap.zero_apply,mzB,map_sum,mz0P,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    decide
  exact LinearMap.congr_fun h c
lemma mz14 {n : ℕ} {Y : Type} (c : Aff (n + 2) Y) : mzz (mzz c) = 0 := by
  have h : (mzz (n := n) (Y := Y)).comp (mzz (n := n + 1) (Y := Y)) = 0 :=
    mzm λ v ↦ by
      simp only [LinearMap.comp_apply,LinearMap.zero_apply,mzB,map_sum]
      let f : Fin (n + 3) × Fin (n + 2) -> Aff n Y :=
        λ p ↦ Finsupp.single (mzo p.2 (mzo p.1 v)) 1
      change ∑ i : Fin (n + 3),∑ j : Fin (n + 2),f (i,j) = 0;rw [← Finset.sum_product',Finset.univ_product_univ];let S₁ := Finset.univ.filter λ p : Fin (n + 3) × Fin (n + 2) ↦ p.1.val <= p.2.val;let S₂ := Finset.univ.filter λ p : Fin (n + 3) × Fin (n + 2) ↦ p.2.val < p.1.val
      have hsplit : Finset.univ = S₁ ∪ S₂ := by
        ext p;simp only [S₁,S₂,Finset.mem_univ,Finset.mem_union,Finset.mem_filter,true_and,
          true_iff];omega
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr λ p h1 h2 ↦ by
        simp only [S₁,S₂,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2;omega
      have hbij : ∑ p ∈ S₁,f p = ∑ p ∈ S₂,f p := by
        refine Finset.sum_bij (λ p hp ↦ (p.2.succ,⟨p.1.val,by
            have := (Finset.mem_filter.mp hp).2;omega⟩)) ?_ ?_ ?_ ?_
        . intro p hp;have := (Finset.mem_filter.mp hp).2
          simp only [S₂,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_succ];omega
        . intro p₁ _ p₂ _ h;simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_succ] at h;ext <;> omega
        . intro q hq;have := (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.castSucc,⟨q.1.val - 1,by omega⟩),by
            simp only [S₁,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc];omega,
            Prod.ext (Fin.ext (by simp;omega)) (Fin.ext (by simp))⟩
        . intro p hp;have := (Finset.mem_filter.mp hp).2
          dsimp only [f,mzo];congr 1;ext k;simp only [Function.comp_apply];congr 1;simp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Fin.lt_def] at * <;> omega
      rw [hsplit,Finset.sum_union hdisj,hbij,mz0m]
  exact LinearMap.congr_fun h c
def mz03 {n : ℕ} {Y Z : Type} (f : Y -> Z) :
    Aff n Y →ₗ[ZMod 2] Aff n Z :=
  Finsupp.lsum (ZMod 2) λ v ↦
    LinearMap.toSpanSingleton (ZMod 2) (Aff n Z) (Finsupp.single (f ∘ v) 1)
@[simp]
lemma mzE {n : ℕ} {Y Z : Type} (f : Y -> Z) (v : Fin (n + 1) -> Y) :
    mz03 f (Finsupp.single v 1) = Finsupp.single (f ∘ v) 1 := by
  simp [mz03]
lemma mz0V {n : ℕ} {Y Z : Type} (f : Y -> Z) (c : Aff (n + 1) Y) :
    mzz (mz03 f c) = mz03 f (mzz c) := by
  have h : (mzz (n := n)).comp (mz03 f) = (mz03 f).comp (mzz (n := n)) :=
    mzm λ v ↦ by simp [mzo,Function.comp_assoc]
  exact LinearMap.congr_fun h c
def mzU {n : ℕ} {Y : Type} (b : Y) :
    Aff n Y →ₗ[ZMod 2] Aff (n + 1) Y :=
  Finsupp.lsum (ZMod 2) λ v ↦
    LinearMap.toSpanSingleton (ZMod 2) (Aff (n + 1) Y) (Finsupp.single (Fin.cons b v) 1)
@[simp]
lemma mz0b {n : ℕ} {Y : Type} (b : Y) (v : Fin (n + 1) -> Y) :
    mzU b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [mzU]
lemma mz0F {n : ℕ} {Y Z : Type} (f : Y -> Z) (b : Y) (c : Aff n Y) :
    mz03 f (mzU b c) = mzU (f b) (mz03 f c) := by
  have h : (mz03 f).comp (mzU (n := n) b) = (mzU (f b)).comp (mz03 f) := by
    refine mzm λ v ↦ ?_;simp only [LinearMap.comp_apply,mz0b,mzE]
    congr 1;ext i;refine Fin.cases ?_ ?_ i <;> simp
  exact LinearMap.congr_fun h c
lemma mz0O {Y : Type} (b : Y) (c : Aff 0 Y) :
    mzz (mzU b c) = c + (affAug c) • Finsupp.single (λ _ : Fin 1 ↦ b) 1 := by
  have h : (mzz (n := 0) (Y := Y)).comp (mzU b) =
      LinearMap.id + affAug.smulRight (Finsupp.single (λ _ : Fin 1 ↦ b) 1) := by
    refine mzm λ v ↦ ?_
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,
      LinearMap.smulRight_apply,mz0b,mzB,mz0P,one_smul]
    rw [Fin.sum_univ_two];have h0 : mzo (0 : Fin 2) (Fin.cons b v) = v := by ext i;fin_cases i;rfl
    have h1 : mzo (1 : Fin 2) (Fin.cons b v) = λ _ : Fin 1 ↦ b := by ext i;fin_cases i;rfl
    rw [h0,h1]
  exact LinearMap.congr_fun h c
lemma mz07 {n : ℕ} {Y : Type} (b : Y) (c : Aff (n + 1) Y) :
    mzz (mzU b c) = c + mzU b (mzz c) := by
  have h : (mzz (n := n + 1) (Y := Y)).comp (mzU b) =
      LinearMap.id + (mzU b).comp (mzz (n := n) (Y := Y)) := by
    refine mzm λ v ↦ ?_
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,mz0b,
      mzB,map_sum]
    rw [Fin.sum_univ_succ];have h0 : mzo (0 : Fin (n + 3)) (Fin.cons b v) = v := by ext i;simp [mzo]
    have hs : ∀ j : Fin (n + 2),
        mzo j.succ (Fin.cons b v) = Fin.cons b (mzo j v) := by
      intro j;ext i;refine Fin.cases ?_ ?_ i
      . simp [mzo,Fin.succAbove]
      . intro k;simp [mzo,Fin.succ_succAbove_succ]
    simp [h0,hs]
  exact LinearMap.congr_fun h c
def mzs {m n : ℕ} (v : Fin (n + 1) -> Δ m) : Δ m :=
  ⟨(1 / (n + 1 : ℝ)) • ∑ i : Fin (n + 1),(v i : Fin (m + 1) -> ℝ),by
    refine ⟨λ j ↦ ?_,?_⟩
    . simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];exact mul_nonneg (by positivity) (Finset.sum_nonneg λ i _ ↦ (v i).2.1 j)
    . simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,← Finset.mul_sum];rw [Finset.sum_comm]
      have hsum : ∑ i : Fin (n + 1),∑ j : Fin (m + 1),(v i) j = (n + 1 : ℝ) := by simp [stdSimplex.sum_eq_one]
      rw [hsum]
      field_simp⟩
@[simp]
lemma mz19 {m n : ℕ} (v : Fin (n + 1) -> Δ m) (j : Fin (m + 1)) :
    (mzs v) j = (1 / (n + 1 : ℝ)) * ∑ i : Fin (n + 1),(v i) j := by
  change ((1 / (n + 1 : ℝ)) • ∑ i : Fin (n + 1),(v i : Fin (m + 1) -> ℝ)) j = _;simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
def mzR {m : ℕ} : (n : ℕ) -> Aff n (Δ m) →ₗ[ZMod 2] Aff n (Δ m)
  | 0 => LinearMap.id
  | n + 1 =>
    Finsupp.lsum (ZMod 2) λ v ↦
      LinearMap.toSpanSingleton (ZMod 2) (Aff (n + 1) (Δ m))
        (mzU (mzs v) (mzR n (mzz (Finsupp.single v 1))))
@[simp]
lemma mz17 {m : ℕ} (c : Aff 0 (Δ m)) : mzR 0 c = c := rfl
@[simp]
lemma mzV {m n : ℕ} (v : Fin (n + 2) -> Δ m) :
    mzR (n + 1) (Finsupp.single v 1) =
      mzU (mzs v) (mzR n (mzz (Finsupp.single v 1))) := by
  simp [mzR]
lemma mz0x {m : ℕ} : ∀ (n : ℕ) (c : Aff (n + 1) (Δ m)),
    mzz (mzR (n + 1) c) = mzR n (mzz c)
  | 0,c => by
    have h : (mzz (n := 0) (Y := Δ m)).comp (mzR 1) =
        (mzR 0).comp (mzz (n := 0) (Y := Δ m)) := by
      refine mzm λ v ↦ ?_
      simp only [LinearMap.comp_apply,mzV,mz17,mz0O,
        mz1d,zero_smul,add_zero]
    exact LinearMap.congr_fun h c
  | n + 1,c => by
    have h : (mzz (n := n + 1) (Y := Δ m)).comp (mzR (n + 2)) =
        (mzR (n + 1)).comp (mzz (n := n + 1) (Y := Δ m)) := by
      refine mzm λ v ↦ ?_;simp only [LinearMap.comp_apply,mzV,mz07];rw [mz0x n,mz14,map_zero,map_zero,add_zero]
    exact LinearMap.congr_fun h c
lemma mz0o {m k : ℕ} (f : Δ m -> Δ k)
    (hf : ∀ (r : ℕ) (v : Fin (r + 1) -> Δ m),f (mzs v) = mzs (f ∘ v)) :
    ∀ (n : ℕ) (c : Aff n (Δ m)),mz03 f (mzR n c) = mzR n (mz03 f c)
  | 0,c => by simp
  | n + 1,c => by
    have h : (mz03 f).comp (mzR (m := m) (n + 1)) =
        (mzR (m := k) (n + 1)).comp (mz03 f) := by
      refine mzm λ v ↦ ?_
      simp only [LinearMap.comp_apply,mzV,mz0F,hf,mz0o f hf n,
        ← mz0V,mzE]
    exact LinearMap.congr_fun h c
def hAff {m : ℕ} : (n : ℕ) -> Aff n (Δ m) →ₗ[ZMod 2] Aff (n + 1) (Δ m)
  | 0 => 0
  | n + 1 =>
    Finsupp.lsum (ZMod 2) λ v ↦
      LinearMap.toSpanSingleton (ZMod 2) (Aff (n + 2) (Δ m))
        (mzU (mzs v)
          (mzR (n + 1) (Finsupp.single v 1) + Finsupp.single v 1 +
            hAff n (mzz (Finsupp.single v 1))))
@[simp]
lemma mz1f {m : ℕ} (c : Aff 0 (Δ m)) : hAff 0 c = 0 := rfl
@[simp]
lemma mz0d {m n : ℕ} (v : Fin (n + 2) -> Δ m) :
    hAff (n + 1) (Finsupp.single v 1) =
      mzU (mzs v)
        (mzR (n + 1) (Finsupp.single v 1) + Finsupp.single v 1 +
          hAff n (mzz (Finsupp.single v 1))) := by
  simp [hAff]
lemma mz0B {m : ℕ} : ∀ (n : ℕ) (c : Aff (n + 1) (Δ m)),
    mzz (hAff (n + 1) c) + hAff n (mzz c) = mzR (n + 1) c + c
  | 0,c => by
    have h : (mzz (n := 1) (Y := Δ m)).comp (hAff 1) +
        (hAff (m := m) 0).comp (mzz (n := 0) (Y := Δ m)) =
        mzR (m := m) 1 + LinearMap.id := by
      refine mzm λ v ↦ ?_
      simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,mz0d,
        mz1f,add_zero,mz07,map_add,mz0x,mz17]
      rw [add_add_add_comm,mz0m,add_zero]
    exact LinearMap.congr_fun h c
  | n + 1,c => by
    have h : (mzz (n := n + 2) (Y := Δ m)).comp (hAff (n + 2)) +
        (hAff (m := m) (n + 1)).comp (mzz (n := n + 1) (Y := Δ m)) =
        mzR (m := m) (n + 2) + LinearMap.id := by
      refine mzm λ v ↦ ?_
      simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,mz0d,
        mz07]
      have hbd : mzz (mzR (n + 2) (Finsupp.single v 1) + Finsupp.single v 1 +
          hAff (n + 1) (mzz (Finsupp.single v 1))) = 0 := by
        simp only [map_add,mz0x];have ih := mz0B n (mzz (Finsupp.single v 1));rw [mz14,map_zero,add_zero] at ih;rw [ih,mz0m]
      rw [hbd,map_zero,add_zero,add_assoc,add_assoc,mz0m,add_zero]
    exact LinearMap.congr_fun h c
lemma mz13 {m k : ℕ} (f : Δ m -> Δ k)
    (hf : ∀ (r : ℕ) (v : Fin (r + 1) -> Δ m),f (mzs v) = mzs (f ∘ v)) :
    ∀ (n : ℕ) (c : Aff n (Δ m)),mz03 f (hAff n c) = hAff n (mz03 f c)
  | 0,c => by simp
  | n + 1,c => by
    have h : (mz03 f).comp (hAff (m := m) (n + 1)) = (hAff (m := k) (n + 1)).comp (mz03 f) := by
      refine mzm λ v ↦ ?_
      simp only [LinearMap.comp_apply,mz0d,mz0F,hf,map_add,
        mz0o f hf,mz13 f hf n,← mz0V,mzE]
    exact LinearMap.congr_fun h c
lemma mz12 {m n : ℕ} (v : Fin (n + 1) -> Δ m) {M : ℝ}
    (hv : ∀ i j,dist (v i) (v j) <= M) (k : Fin (n + 1)) :
    dist (v k) (mzs v) <= (n / (n + 1 : ℝ)) * M := by
  rw [Subtype.dist_eq,dist_eq_norm];have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdiff : (v k).1 - (mzs v).1 =
      (1 / (n + 1 : ℝ)) • ∑ j : Fin (n + 1),((v k).1 - (v j).1) := by
    ext t
    simp only [mzs,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    change (v k).1 t - 1 / ((n : ℝ) + 1) * ∑ i,(v i).1 t =
      1 / ((n : ℝ) + 1) * (((n : ℝ) + 1) * (v k).1 t - ∑ x,(v x).1 t)
    field_simp
  rw [hdiff,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hsum : ∑ j : Fin (n + 1),((v k).1 - (v j).1) =
      ∑ j ∈ Finset.univ.erase k,((v k).1 - (v j).1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),sub_self,zero_add]
  rw [hsum]
  calc (1 / (n + 1 : ℝ)) * ‖∑ j ∈ Finset.univ.erase k,((v k).1 - (v j).1)‖
      <= (1 / (n + 1 : ℝ)) * ∑ j ∈ Finset.univ.erase k,‖(v k).1 - (v j).1‖ := by gcongr;exact norm_sum_le _ _
    _ <= (1 / (n + 1 : ℝ)) * ∑ _j ∈ Finset.univ.erase k,M := by
        gcongr with j _
        simpa [Subtype.dist_eq,dist_eq_norm] using hv k j
    _ = (n / (n + 1 : ℝ)) * M := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,
          Fintype.card_fin]
        simp only [Nat.add_sub_cancel,nsmul_eq_mul];ring
lemma mz0z {m n : ℕ} (v : Fin (n + 1) -> Δ m) :
    (mzs v).1 ∈ convexHull ℝ (Set.range λ i ↦ (v i).1) := by
  have h1 : (mzs v).1 =
      Finset.univ.centerMass (λ _ : Fin (n + 1) ↦ (1 : ℝ)) (λ i ↦ (v i).1) := by
    ext t
    simp only [mzs,Finset.centerMass,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_smul,
      one_div,Nat.cast_add,Nat.cast_one]
    rfl
  rw [h1]
  exact Finset.univ.centerMass_mem_convexHull (λ _ _ ↦ zero_le_one) (by simp;positivity)
    (λ i _ ↦ Set.mem_range_self i)
lemma mzy {α : Type*} {v w : α} (hw : w ∈ (Finsupp.single v (1 : ZMod 2)).support) :
    w = v := by
  rw [Finsupp.mem_support_iff] at hw;by_contra hne;exact hw (Finsupp.single_eq_of_ne hne)
lemma mzu {m : ℕ} :
    ∀ (n : ℕ) (v : Fin (n + 1) -> Δ m) (M : ℝ) (_hM : 0 <= M)
      (_hv : ∀ i j,dist (v i) (v j) <= M) (w : Fin (n + 1) -> Δ m),
      w ∈ (mzR n (Finsupp.single v 1)).support →
        (∀ i,(w i).1 ∈ convexHull ℝ (Set.range λ j ↦ (v j).1)) ∧
        (∀ i j,dist (w i) (w j) <= (n / (n + 1 : ℝ)) * M)
  | 0,v,_,_,_,w,hw => by
    obtain rfl := mzy hw
    exact ⟨λ i ↦ subset_convexHull ℝ _ (Set.mem_range_self i),λ i j ↦ by
      fin_cases i;fin_cases j;simp⟩
  | n + 1,v,M,hM,hv,w,hw => by
    rw [mzV,mzB,map_sum,map_sum] at hw
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    set c := mzR n (Finsupp.single (mzo k v) 1)
    have hlin : mzU (mzs v) c = ∑ u ∈ c.support,(c u) • Finsupp.single (Fin.cons (mzs v) u) 1 := by
      conv_lhs => rw [← Finsupp.sum_single c]
      simp only [Finsupp.sum,map_sum]
      exact Finset.sum_congr rfl λ u _ ↦ by
        rw [show Finsupp.single u (c u) = (c u) • Finsupp.single u 1 by simp,map_smul,mz0b]
    rw [hlin] at hk
    obtain ⟨w',hw',hweq⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hk)
    obtain rfl := mzy (Finsupp.support_smul hweq)
    obtain ⟨hcvx',hdiam'⟩ := mzu n (mzo k v) M hM (λ _ _ ↦ hv _ _) w' hw'
    have hsub : convexHull ℝ (Set.range λ j ↦ (mzo k v j).1) ⊆
        convexHull ℝ (Set.range λ j ↦ (v j).1) :=
      convexHull_mono (by rintro _ ⟨j,rfl⟩;exact Set.mem_range_self _)
    refine ⟨λ i ↦ Fin.cases (mz0z v) (λ j ↦ hsub (hcvx' j)) i,λ i j ↦ ?_⟩
    have hratio : (n : ℝ) / (n + 1 : ℝ) <= ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) := by push_cast;rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
    have hball : ∀ x ∈ convexHull ℝ (Set.range λ l ↦ (v l).1),
        dist x (mzs v).1 <= (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * M := λ x hx ↦
      Metric.mem_closedBall.mp (convexHull_min (by
        rintro _ ⟨l,rfl⟩;rw [Metric.mem_closedBall]
        simpa [Subtype.dist_eq] using mz12 v hv l) (convex_closedBall _ _) hx)
    refine Fin.cases (Fin.cases (by simp;positivity) (λ j' ↦ by
      rw [Fin.cons_zero,Fin.cons_succ,dist_comm,Subtype.dist_eq];exact hball _ (hsub (hcvx' j'))) j)
      (λ i' ↦ Fin.cases (by
        rw [Fin.cons_succ,Fin.cons_zero,Subtype.dist_eq];exact hball _ (hsub (hcvx' i')))
        (λ j' ↦ by
          rw [Fin.cons_succ,Fin.cons_succ];exact (hdiam' i' j').trans (mul_le_mul_of_nonneg_right hratio hM)) j) i
lemma mz0A {m n : ℕ} :
    ∀ (r : ℕ) (v : Fin (n + 1) -> Δ m) (M : ℝ) (_hM : 0 <= M)
      (_hv : ∀ i j,dist (v i) (v j) <= M) (w : Fin (n + 1) -> Δ m),
      w ∈ ((mzR (m := m) n)^[r] (Finsupp.single v 1)).support →
        ∀ i j,dist (w i) (w j) <= (n / (n + 1 : ℝ)) ^ r * M
  | 0,v,_,_,hv,w,hw => by
    simp only [Function.iterate_zero,id_eq] at hw
    obtain rfl := mzy hw;simpa using hv
  | r + 1,v,M,hM,hv,w,hw => by
    rw [Function.iterate_succ_apply'] at hw;set c := (mzR (m := m) n)^[r] (Finsupp.single v 1)
    have hlin : mzR n c = ∑ u ∈ c.support,(c u) • mzR n (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      simp only [Finsupp.sum,map_sum]
      exact Finset.sum_congr rfl λ u _ ↦ by
        rw [show Finsupp.single u (c u) = (c u) • Finsupp.single u 1 by simp,map_smul]
    rw [hlin] at hw
    obtain ⟨u,hu,huw⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    have hstep := (mzu n u _ (by positivity)
      (mz0A r v M hM hv u hu) w (Finsupp.support_smul huw)).2
    intro i j
    calc dist (w i) (w j) <= (n / (n + 1 : ℝ)) * ((n / (n + 1 : ℝ)) ^ r * M) := hstep i j
      _ = (n / (n + 1 : ℝ)) ^ (r + 1) * M := by rw [pow_succ'];ring
end AffineSubdivision
section MayerVietoris
def mz2 {m n : ℕ} (v : Fin (n + 1) -> Δ m) : C(Δ n,Δ m) where
  toFun t := ⟨∑ i : Fin (n + 1),(t i) • (v i : Fin (m + 1) -> ℝ),by
    refine ⟨λ j ↦ ?_,?_⟩
    . simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul];exact Finset.sum_nonneg λ i _ ↦ mul_nonneg (t.2.1 i) ((v i).2.1 j)
    . simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul];rw [Finset.sum_comm]
      have h : ∀ i : Fin (n + 1),∑ j : Fin (m + 1),t i * (v i) j = t i := λ i ↦ by
        rw [← Finset.mul_sum,stdSimplex.sum_eq_one,mul_one]
      simp [h,stdSimplex.sum_eq_one]⟩
  continuous_toFun := by refine Continuous.subtype_mk ?_ _;refine continuous_finsetSum _ λ i _ ↦ ?_;exact Continuous.smul ((continuous_apply i).comp continuous_subtype_val) continuous_const
@[simp]
lemma mzH {m n : ℕ} (v : Fin (n + 1) -> Δ m) (t : Δ n) (j : Fin (m + 1)) :
    (mz2 v t) j = ∑ i : Fin (n + 1),t i * (v i) j := by
  change (∑ i : Fin (n + 1),(t i) • (v i : Fin (m + 1) -> ℝ)) j = _;simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
lemma mz0R {m n : ℕ} (v : Fin (n + 1) -> Δ m) (k : Fin (n + 1)) :
    mz2 v (stdSimplex.vertex k) = v k := by
  ext j;rw [mzH,Finset.sum_eq_single k]
  . simp [stdSimplex.vertex_coe]
  . intro i _ hik;simp [stdSimplex.vertex_coe,Pi.single_eq_of_ne hik]
  . intro hk;exact (hk (Finset.mem_univ k)).elim
lemma mz06 {n : ℕ} :
    mz2 (stdSimplex.vertex : Fin (n + 1) -> Δ n) = ContinuousMap.id (Δ n) := by
  ext t j;rw [mzH,ContinuousMap.id_apply,Finset.sum_eq_single j]
  . simp [stdSimplex.vertex_coe]
  . intro i _ hij;simp [stdSimplex.vertex_coe,Pi.single_eq_of_ne hij.symm]
  . intro hj;exact (hj (Finset.mem_univ j)).elim
lemma mz0l {k m n : ℕ}
    (u : Fin (m + 1) -> Δ k) (v : Fin (n + 1) -> Δ m) :
    (mz2 u).comp (mz2 v) = mz2 (mz2 u ∘ v) := by
  ext t j
  simp only [ContinuousMap.comp_apply,Function.comp_apply,mzH,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm];refine Finset.sum_congr rfl λ i _ ↦ Finset.sum_congr rfl λ l _ ↦ ?_;ring
lemma mz0n {m n r : ℕ} (v : Fin (n + 1) -> Δ m) (u : Fin (r + 1) -> Δ n) :
    mz2 v (mzs u) = mzs (mz2 v ∘ u) := by
  ext j;simp only [Function.comp_apply,mzH,mz19,Finset.mul_sum,Finset.sum_mul];rw [Finset.sum_comm];refine Finset.sum_congr rfl λ l _ ↦ Finset.sum_congr rfl λ i _ ↦ ?_;ring
lemma mz0k {m n : ℕ} (v : Fin (n + 2) -> Δ m) (i : Fin (n + 2)) :
    (mz2 v).comp ⟨stdSimplex.map (Fin.succAbove i),stdSimplex.continuous_map _⟩ =
      mz2 (mzo i v) := by
  ext t j
  simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,mzH,mzo,
    Function.comp_apply]
  have hmap : ∀ l : Fin (n + 2),
      (stdSimplex.map (Fin.succAbove i) t) l =
        ∑ k ∈ Finset.univ.filter (λ k : Fin (n + 1) ↦ Fin.succAbove i k = l),t k := by
    intro l;change FunOnFinite.linearMap ℝ ℝ (Fin.succAbove i) t l = _;simp [FunOnFinite.linearMap_apply_apply]
  simp_rw [hmap,Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.succAbove i) (λ _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl λ l _ ↦ Finset.sum_congr rfl λ k hk ↦ ?_;rw [(Finset.mem_filter.mp hk).2]
lemma mz0N {m n : ℕ} (v : Fin (n + 1) -> Δ m) {M : ℝ}
    (hv : ∀ i j,dist (v i) (v j) <= M) (t₁ t₂ : Δ n) :
    dist (mz2 v t₁) (mz2 v t₂) <= M := by
  rw [Subtype.dist_eq,dist_eq_norm]
  have hdiff : (mz2 v t₁).1 - (mz2 v t₂).1 =
      ∑ i : Fin (n + 1),∑ j : Fin (n + 1),(t₁ i * t₂ j) • ((v i).1 - (v j).1) := by
    ext l
    simp only [mz2,ContinuousMap.coe_mk,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    change ∑ i,t₁ i * (v i) l - ∑ j,t₂ j * (v j) l =
      ∑ i,∑ j,t₁ i * t₂ j * (v i) l - ∑ i,∑ j,t₁ i * t₂ j * (v j) l
    have h1 : ∑ i,∑ j,t₁ i * t₂ j * (v i) l = ∑ i,t₁ i * (v i) l :=
      Finset.sum_congr rfl λ i _ ↦ by
        simp_rw [show ∀ j,t₁ i * t₂ j * (v i) l = (t₁ i * (v i) l) * t₂ j by intro;ring,
          ← Finset.mul_sum,stdSimplex.sum_eq_one,mul_one]
    have h2 : ∑ i,∑ j,t₁ i * t₂ j * (v j) l = ∑ j,t₂ j * (v j) l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl λ j _ ↦ by
        simp_rw [show ∀ i,t₁ i * t₂ j * (v j) l = t₁ i * (t₂ j * (v j) l) by intro;ring,
          ← Finset.sum_mul,stdSimplex.sum_eq_one,one_mul]
    rw [h1,h2]
  rw [hdiff]
  calc ‖∑ i,∑ j,(t₁ i * t₂ j) • ((v i).1 - (v j).1)‖
      <= ∑ i,‖∑ j,(t₁ i * t₂ j) • ((v i).1 - (v j).1)‖ := norm_sum_le _ _
    _ <= ∑ i,∑ j,‖(t₁ i * t₂ j) • ((v i).1 - (v j).1)‖ := by gcongr with i _;exact norm_sum_le _ _
    _ <= ∑ i,∑ j,(t₁ i * t₂ j) * M := by
        gcongr with i _ j _
        have hnn : 0 <= t₁ i * t₂ j := mul_nonneg (stdSimplex.zero_le t₁ i) (stdSimplex.zero_le t₂ j);rw [norm_smul,Real.norm_of_nonneg hnn];exact mul_le_mul_of_nonneg_left (by simpa [Subtype.dist_eq,dist_eq_norm] using hv i j) hnn
    _ = M := by
        have h1 : ∀ i,∑ j,t₁ i * t₂ j * M = t₁ i * M := λ i ↦ by
          simp_rw [show ∀ j,t₁ i * t₂ j * M = (t₁ i * M) * t₂ j by intro;ring,
            ← Finset.mul_sum,stdSimplex.sum_eq_one,mul_one]
        simp_rw [h1,← Finset.sum_mul,stdSimplex.sum_eq_one,one_mul]
abbrev mzj {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(Δ n,X)) : (Sing X).obj (Δop n) :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Δop n)).symm f
abbrev mz0 {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : (Sing X).obj (Δop n)) : C(Δ n,X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (Δop n) σ
lemma mzD {X : Type} [TopologicalSpace X] {n : ℕ} (f : C(Δ n,X)) :
    mz0 (mzj f) = f :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Δop n)).apply_symm_apply f
lemma mz0H {X : Type} [TopologicalSpace X] {n : ℕ} (σ : (Sing X).obj (Δop n)) :
    mzj (mz0 σ) = σ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Δop n)).symm_apply_apply σ
lemma ofSimplex_δ {X : Type} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : (Sing X).obj (Δop (n + 1))) :
    mz0 ((Sing X).δ i σ) =
      (mz0 σ).comp ⟨stdSimplex.map (Fin.succAbove i),stdSimplex.continuous_map _⟩ := by
  ext t;rfl
lemma mz0I {X : Type} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (f : C(Δ (n + 1),X)) :
    (Sing X).δ i (mzj f) =
      mzj (f.comp ⟨stdSimplex.map (Fin.succAbove i),stdSimplex.continuous_map _⟩) := by
  rw [← mz0H ((Sing X).δ i (mzj f)),ofSimplex_δ,mzD]
def mzF {X : Type} [TopologicalSpace X] (U V : Set X) : SSet.{0} where
  obj m := { σ : (Sing X).obj m //
    Set.range (TopCat.toSSetObjEquiv (TopCat.of X) m σ) ⊆ U ∨
    Set.range (TopCat.toSSetObjEquiv (TopCat.of X) m σ) ⊆ V }
  map f := TypeCat.ofHom λ σ ↦ ⟨(Sing X).map f σ.1,by
    have hsub : Set.range (TopCat.toSSetObjEquiv (TopCat.of X) _ ((Sing X).map f σ.1)) ⊆
        Set.range (TopCat.toSSetObjEquiv (TopCat.of X) _ σ.1) := by
      rintro _ ⟨t,rfl⟩
      exact ⟨stdSimplex.map f.unop.toOrderHom t,rfl⟩
    exact σ.2.imp (hsub.trans ·) (hsub.trans ·)⟩
  map_id _ := by ext ⟨σ,hσ⟩;simp
  map_comp _ _ := by ext ⟨σ,hσ⟩;simp
def mz1a {X : Type} [TopologicalSpace X] (U V : Set X) :
    mzF U V ⟶ Sing X where
  app _ := TypeCat.ofHom Subtype.val
abbrev mzx {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (σ : (mzF U V).obj (Δop n)) : (Sing X).obj (Δop n) :=
  (mz1a U V).app (Δop n) σ
def mz0Z {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (σ : (Sing X).obj (Δop n))
    (h : Set.range (mz0 σ) ⊆ U \/ Set.range (mz0 σ) ⊆ V) :
    (mzF U V).obj (Δop n) :=
  ⟨σ,h⟩
lemma mz0r {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (σ : (mzF U V).obj (Δop n)) :
    Set.range (mz0 (mzx σ)) ⊆ U \/ Set.range (mz0 (mzx σ)) ⊆ V :=
  σ.2
@[simp]
lemma mz1e {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (σ : (Sing X).obj (Δop n))
    (h : Set.range (mz0 σ) ⊆ U \/ Set.range (mz0 σ) ⊆ V) :
    mzx (mz0Z σ h) = σ := rfl
@[simp]
lemma mz0W {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (σ : (mzF U V).obj (Δop n)) :
    mz0Z (mzx σ) (mz0r σ) = σ := rfl
abbrev mzO {X : Type} [TopologicalSpace X] (U V : Set X) :
    mz0C :=
  (mzF U V).chainComplex R2
abbrev mz1 {X : Type} [TopologicalSpace X] (U V : Set X) :
    mzO U V ⟶ mzb X :=
  SSet.chainComplexMap (mz1a U V) R2
def mz8 {X : Type} [TopologicalSpace X] {m k : ℕ}
    (f : C(Δ m,X)) (c : Aff k (Δ m)) : R2 ⟶ (mzb X).X k :=
  ∑ v ∈ c.support,(c v) • (Sing X).ιChainComplex (mzj (f.comp (mz2 v)))
lemma mz01 {X : Type} [TopologicalSpace X] {m k : ℕ} (f : C(Δ m,X)) :
    mz8 f (0 : Aff k (Δ m)) = 0 := by simp [mz8]
lemma mzp {X : Type} [TopologicalSpace X] {m k : ℕ}
    (f : C(Δ m,X)) (v : Fin (k + 1) -> Δ m) :
    mz8 f (Finsupp.single v 1) =
      (Sing X).ιChainComplex (mzj (f.comp (mz2 v))) := by
  simp [mz8]
lemma mz0a {X : Type} [TopologicalSpace X] {m k : ℕ}
    (f : C(Δ m,X)) (c₁ c₂ : Aff k (Δ m)) :
    mz8 f (c₁ + c₂) = mz8 f c₁ + mz8 f c₂ := by
  let S := c₁.support ∪ c₂.support
  have hsum : ∀ (c : Aff k (Δ m)),c.support ⊆ S →
      mz8 f c = ∑ v ∈ S,(c v) • (Sing X).ιChainComplex
        (mzj (f.comp (mz2 v))) := λ c hc ↦ by
    rw [mz8];exact Finset.sum_subset hc λ v _ hv ↦ by rw [Finsupp.notMem_support_iff.mp hv,zero_smul]
  rw [hsum (c₁ + c₂) Finsupp.support_add,hsum c₁ Finset.subset_union_left,
    hsum c₂ Finset.subset_union_right,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl λ v _ ↦ by rw [Finsupp.add_apply,add_smul]
lemma mz02 {X : Type} [TopologicalSpace X] {m k : ℕ}
    (f : C(Δ m,X)) (r : ZMod 2) (c : Aff k (Δ m)) :
    mz8 f (r • c) = r • mz8 f c := by
  fin_cases r
  . change mz8 f ((0 : ZMod 2) • c) = (0 : ZMod 2) • mz8 f c;simp [mz01]
  . change mz8 f ((1 : ZMod 2) • c) = (1 : ZMod 2) • mz8 f c;simp
lemma mz0K {X : Type} [TopologicalSpace X] {m k : ℕ} {ι : Type*} (s : Finset ι)
    (f : C(Δ m,X)) (g : ι -> Aff k (Δ m)) :
    mz8 f (∑ i ∈ s,g i) = ∑ i ∈ s,mz8 f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mz01]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,mz0a,ih]
lemma mz1b {X : Type} [TopologicalSpace X] {m k : ℕ}
    (f : C(Δ m,X)) (c : Aff (k + 1) (Δ m)) :
    mz8 f c ≫ (mzb X).d (k + 1) k = mz8 f (mzz c) := by
  refine Finsupp.induction_linear c (by simp [mz01])
    (λ a b ha hb ↦ by simp [mz0a,Preadditive.add_comp,ha,hb]) λ v r ↦ ?_
  have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
  rw [h1,mz02,map_smul,mz02,Linear.smul_comp]
  congr 1
  rw [mzp,SSet.ιChainComplex_d,mzB,mz0K];refine Finset.sum_congr rfl λ i _ ↦ ?_;rw [mzK,mzp,mz0I]
  congr 2
  rw [ContinuousMap.comp_assoc,mz0k]
lemma mzY {X : Type} [TopologicalSpace X] {m l k : ℕ}
    (f : C(Δ m,X)) (u : Fin (l + 1) -> Δ m) (c : Aff k (Δ l)) :
    mz8 (f.comp (mz2 u)) c = mz8 f (mz03 (mz2 u) c) := by
  refine Finsupp.induction_linear c (by simp [mz01])
    (λ a b ha hb ↦ by simp [mz0a,ha,hb]) λ v r ↦ ?_
  have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
  rw [h1,mz02,map_smul,mz02]
  congr 1
  rw [mzp,mzE,mzp,ContinuousMap.comp_assoc,
    mz0l]
lemma mz0j {X : Type} [TopologicalSpace X] {m k : ℕ}
    (f : C(Δ (m + 1),X)) (i : Fin (m + 2)) (c : Aff k (Δ m)) :
    mz8 (f.comp ⟨stdSimplex.map (Fin.succAbove i),stdSimplex.continuous_map _⟩) c =
      mz8 f (mz03 (stdSimplex.map (Fin.succAbove i)) c) := by
  have hface : (⟨stdSimplex.map (Fin.succAbove i),stdSimplex.continuous_map _⟩ :
      C(Δ m,Δ (m + 1))) = mz2 (mzo i stdSimplex.vertex) := by
    rw [← mz0k,mz06];rfl
  have hfun : (stdSimplex.map (Fin.succAbove i) : Δ m -> Δ (m + 1)) =
      mz2 (mzo i stdSimplex.vertex) := congr_arg DFunLike.coe hface
  rw [hface,mzY,hfun]
lemma mz0U {j r : ℕ} (k : Fin (j + 2)) (u : Fin (r + 1) -> Δ j) :
    stdSimplex.map (Fin.succAbove k) (mzs u) =
      mzs (stdSimplex.map (Fin.succAbove k) ∘ u) := by
  have h1 : (stdSimplex.map (Fin.succAbove k) : Δ j -> Δ (j + 1)) =
      mz2 (mzo k stdSimplex.vertex) := by
    ext t l
    have := congr_arg (λ g : C(Δ j,Δ (j + 1)) ↦ (g t) l)
      (mz0k (stdSimplex.vertex : Fin (j + 2) -> Δ (j + 1)) k)
    simpa [mz06] using this
  rw [h1];exact mz0n _ _
def mz05 {S : SSet.{0}} {n : ℕ} {T : Mod2}
    (f : S.obj (Δop n) -> (R2 ⟶ T)) : (S.chainComplex R2).X n ⟶ T :=
  (S.isColimitChainComplexXCofan R2 n).desc (Cofan.mk T f)
@[simp]
lemma ιChainComplex_descChain {S : SSet.{0}} {n : ℕ} {T : Mod2}
    (f : S.obj (Δop n) -> (R2 ⟶ T)) (σ : S.obj (Δop n)) :
    S.ιChainComplex σ ≫ mz05 f = f σ :=
  (S.isColimitChainComplexXCofan R2 n).fac (Cofan.mk T f) ⟨σ⟩
def mz0c {X : Type} [TopologicalSpace X] {U V : Set X} {m k : ℕ}
    (f : C(Δ m,X)) (hf : Set.range f ⊆ U \/ Set.range f ⊆ V)
    (c : Aff k (Δ m)) : R2 ⟶ (mzO U V).X k :=
  ∑ v ∈ c.support,(c v) • (mzF U V).ιChainComplex
    (mz0Z (mzj (f.comp (mz2 v))) (by
      have hsub : Set.range (mz0 (mzj (f.comp (mz2 v)))) ⊆ Set.range f := by rw [mzD];rintro _ ⟨t,rfl⟩;exact ⟨mz2 v t,rfl⟩
      exact hf.imp (hsub.trans ·) (hsub.trans ·)))
lemma mzM {X : Type} [TopologicalSpace X] {U V : Set X} {m k : ℕ}
    (f : C(Δ m,X)) (hf : Set.range f ⊆ U \/ Set.range f ⊆ V) (c : Aff k (Δ m)) :
    mz0c f hf c ≫ (mz1 U V).f k = mz8 f c := by
  simp only [mz0c,mz8,Preadditive.sum_comp,Linear.smul_comp,mz1];refine Finset.sum_congr rfl λ v _ ↦ ?_;rw [SSet.ι_chainComplexMap_f];rfl
lemma mz0i {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Mono ((mz1 U V).f n) := by
  classical
  let ret : (mzb X).X n ⟶ (mzO U V).X n :=
    mz05 λ σ : (Sing X).obj (Δop n) ↦
      if h : Set.range (mz0 σ) ⊆ U \/ Set.range (mz0 σ) ⊆ V then
        (mzF U V).ιChainComplex (mz0Z σ h)
      else 0
  have hret : (mz1 U V).f n ≫ ret = 𝟙 ((mzO U V).X n) := by
    refine SSet.chainComplex_hom_ext λ σ ↦ ?_
    rw [← Category.assoc,SSet.ι_chainComplexMap_f,ιChainComplex_descChain,dif_pos (mz0r σ),
      mz0W,Category.comp_id]
  exact SplitMono.mono ⟨ret,hret⟩
def mzq (X : Type) [TopologicalSpace X] : mzb X ⟶ mzb X where
  f n := mz05 λ σ : (Sing X).obj (Δop n) ↦
    mz8 (mz0 σ) (mzR n (Finsupp.single stdSimplex.vertex 1))
  comm' i j hij := by
    have hi : j + 1 = i := hij;subst hi;refine SSet.chainComplex_hom_ext λ σ ↦ ?_
    rw [← Category.assoc,← Category.assoc,ιChainComplex_descChain,mz1b,mz0x,
      mzB,map_sum,mz0K,SSet.ιChainComplex_d,Preadditive.sum_comp]
    refine Finset.sum_congr rfl λ k _ ↦ ?_
    rw [mzK,ιChainComplex_descChain,ofSimplex_δ,mz0j,
      mz0o _ (λ r u ↦ mz0U k u),mzE]
    congr 3;ext l;simp [mzo]
def mz0S (X : Type) [TopologicalSpace X] (i : ℕ) :
    (mzb X).X i ⟶ (mzb X).X (i + 1) :=
  mz05 λ σ : (Sing X).obj (Δop i) ↦
    mz8 (mz0 σ) (hAff i (Finsupp.single stdSimplex.vertex 1))
def mz11 (X : Type) [TopologicalSpace X] (i j : ℕ) :
    (mzb X).X i ⟶ (mzb X).X j :=
  if h : j = i + 1 then mz0S X i ≫ ((mzb X).XIsoOfEq h.symm).hom else 0
def mz0s (X : Type) [TopologicalSpace X] :
    Homotopy (mzq X) (𝟙 (mzb X)) where
  hom := mz11 X
  zero i j hij := by have hne : j ≠ i + 1 := λ h ↦ hij h.symm;simp [mz11,hne]
  comm i := by
    cases i with
    | zero =>
      refine SSet.chainComplex_hom_ext λ σ ↦ ?_
      have h1 : (Sing X).ιChainComplex σ ≫ (mzq X).f 0 = (Sing X).ιChainComplex σ := by dsimp only [mzq];rw [ιChainComplex_descChain];simp [mzp,mz06]
      have h2 : dNext 0 (mz11 X) = 0 := by rw [dNext_eq_zero];intro hj;exact Nat.succ_ne_zero _ hj
      have h3 : prevD 0 (mz11 X) = 0 := by
        rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
        simp only [mz11,↓reduceDIte,HomologicalComplex.XIsoOfEq_rfl,Iso.refl_hom,
          Category.comp_id]
        have hzero : mz0S X 0 = 0 := SSet.chainComplex_hom_ext λ τ ↦ by
          dsimp only [mz0S];rw [ιChainComplex_descChain];simp [mz01]
        rw [hzero,zero_comp]
      simp [h1,h2,h3]
    | succ n =>
      refine SSet.chainComplex_hom_ext λ σ ↦ ?_
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)]
      simp only [mz11,↓reduceDIte,HomologicalComplex.XIsoOfEq_rfl,Iso.refl_hom,
        Category.comp_id,HomologicalComplex.id_f,Preadditive.comp_add]
      have hsd : (Sing X).ιChainComplex σ ≫ (mzq X).f (n + 1) =
          mz8 (mz0 σ) (mzR (n + 1) (Finsupp.single stdSimplex.vertex 1)) :=
        ιChainComplex_descChain _ _
      have hprev : (Sing X).ιChainComplex σ ≫ mz0S X (n + 1) ≫ (mzb X).d (n + 2) (n + 1) =
          mz8 (mz0 σ) (mzz (hAff (n + 1) (Finsupp.single stdSimplex.vertex 1))) := by
        rw [← Category.assoc,mz0S,ιChainComplex_descChain,mz1b]
      have hdnext : (Sing X).ιChainComplex σ ≫ (mzb X).d (n + 1) n ≫ mz0S X n =
          mz8 (mz0 σ) (hAff n (mzz (Finsupp.single stdSimplex.vertex 1))) := by
        rw [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp,mzB,map_sum,
          mz0K]
        refine Finset.sum_congr rfl λ k _ ↦ ?_
        rw [mzK,mz0S,ιChainComplex_descChain,ofSimplex_δ,
          mz0j,mz13 _ (λ _ u ↦ mz0U k u),mzE]
        congr 3;ext l;simp [mzo]
      have hid : (Sing X).ιChainComplex σ =
          mz8 (mz0 σ) (Finsupp.single stdSimplex.vertex 1) := by
        simp [mzp,mz06]
      rw [hsd,hprev,hdnext,add_comm (mz8 (mz0 σ) (hAff n _)),← mz0a,
        mz0B,mz0a,← hid,
        add_assoc (mz8 (mz0 σ) (mzR (n + 1) (Finsupp.single stdSimplex.vertex 1))),
        mz0e,add_zero]
def mzA {X : Type} [TopologicalSpace X] (U V : Set X) :
    mzO U V ⟶ mzO U V where
  f n := mz05 λ σ ↦ mz0c (mz0 (mzx σ)) (mz0r σ)
    (mzR n (Finsupp.single stdSimplex.vertex 1))
  comm' i j hij := by
    subst hij;have := mz0i U V j;rw [← cancel_mono ((mz1 U V).f j)];simp only [Category.assoc]
    have hcomm : ∀ k,
        mz05 (λ σ : (mzF U V).obj (Δop k) ↦
          mz0c (mz0 (mzx σ)) (mz0r σ)
            (mzR k (Finsupp.single stdSimplex.vertex 1))) ≫ (mz1 U V).f k =
        (mz1 U V).f k ≫ (mzq X).f k := λ k ↦ SSet.chainComplex_hom_ext λ σ ↦ by
      rw [← Category.assoc,ιChainComplex_descChain,mzM,← Category.assoc,
        SSet.ι_chainComplexMap_f];dsimp only [mzq];rw [ιChainComplex_descChain]
    rw [hcomm j,← (mz1 U V).comm (j + 1) j,← Category.assoc,hcomm (j + 1),
      Category.assoc,(mzq X).comm (j + 1) j,← Category.assoc,
      (mz1 U V).comm (j + 1) j,Category.assoc]
lemma mzJ {X : Type} [TopologicalSpace X] (U V : Set X) :
    mzA U V ≫ mz1 U V = mz1 U V ≫ mzq X :=
  HomologicalComplex.hom_ext _ _ λ _ ↦ SSet.chainComplex_hom_ext λ _ ↦ by
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f];dsimp only [mzA,mzq]
    rw [← Category.assoc,ιChainComplex_descChain,mzM,← Category.assoc,
      SSet.ι_chainComplexMap_f,ιChainComplex_descChain]
def mz0g {X : Type} [TopologicalSpace X] (U V : Set X) (i j : ℕ) :
    (mzO U V).X i ⟶ (mzO U V).X j :=
  if h : j = i + 1 then
    mz05 (λ σ ↦ mz0c (mz0 (mzx σ)) (mz0r σ)
      (hAff i (Finsupp.single stdSimplex.vertex 1))) ≫ ((mzO U V).XIsoOfEq h.symm).hom
  else 0
def mz10 {X : Type} [TopologicalSpace X] (U V : Set X) :
    Homotopy (mzA U V) (𝟙 (mzO U V)) where
  hom := mz0g U V
  zero i j hij := by have hne : j ≠ i + 1 := λ h ↦ hij h.symm;simp [mz0g,hne]
  comm i := by
    have := mz0i U V i;rw [← cancel_mono ((mz1 U V).f i)]
    have hcomm_hom : ∀ a b,mz0g U V a b ≫ (mz1 U V).f b =
        (mz1 U V).f a ≫ (mz0s X).hom a b := λ a b ↦ by
      dsimp only [mz0g,mz0s,mz11,mz0S]
      split_ifs with h
      . subst h;simp only [HomologicalComplex.XIsoOfEq_rfl,Iso.refl_hom,Category.comp_id]
        exact SSet.chainComplex_hom_ext λ _ ↦ by
          rw [← Category.assoc,ιChainComplex_descChain,mzM,← Category.assoc,
            SSet.ι_chainComplexMap_f,ιChainComplex_descChain]
      . simp
    have h1 : (mzA U V).f i ≫ (mz1 U V).f i =
        (mz1 U V).f i ≫ (mzq X).f i :=
      HomologicalComplex.congr_hom (mzJ U V) i
    rw [h1,(mz0s X).comm i]
    simp only [Preadditive.comp_add,Preadditive.add_comp,HomologicalComplex.id_f,
      Category.id_comp,Category.comp_id]
    congr 1;congr 1
    . cases i with
      | zero =>
        have hd1 : dNext 0 (mz0s X).hom = 0 := by rw [dNext_eq_zero];intro hj;exact Nat.succ_ne_zero _ hj
        have hd2 : dNext 0 (mz0g U V) = 0 := by rw [dNext_eq_zero];intro hj;exact Nat.succ_ne_zero _ hj
        rw [hd1,hd2,comp_zero,zero_comp]
      | succ n =>
        rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
          dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
          Category.assoc,hcomm_hom n (n + 1),← Category.assoc,
          (mz1 U V).comm (n + 1) n,Category.assoc]
    . rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
        Category.assoc,← (mz1 U V).comm (i + 1) i,← Category.assoc,
        ← Category.assoc,hcomm_hom i (i + 1),Category.assoc]
def mz9 {K : mz0C}
    (f : K ⟶ K) : ℕ -> (K ⟶ K)
  | 0 => 𝟙 K
  | m + 1 => mz9 f m ≫ f
lemma mz0w {K L : mz0C}
    {f : K ⟶ K} {g : L ⟶ L} {ι : K ⟶ L} (h : f ≫ ι = ι ≫ g) :
    ∀ m,mz9 f m ≫ ι = ι ≫ mz9 g m
  | 0 => by simp [mz9]
  | m + 1 => by
    simp only [mz9,Category.assoc,h,← Category.assoc (mz9 f m),mz0w h m]
lemma mzr {K : mz0C}
    {f : K ⟶ K} (H : Homotopy f (𝟙 K)) (n : ℕ) :
    ∀ m,HomologicalComplex.homologyMap (mz9 f m) n = 𝟙 (K.homology n)
  | 0 => by simp [mz9]
  | m + 1 => by
    rw [mz9,HomologicalComplex.homologyMap_comp,mzr H n m,
      H.homologyMap_eq n,HomologicalComplex.homologyMap_id,Category.id_comp]
lemma mz1c {K : mz0C}
    (f : K ⟶ K) (a b : ℕ) :
    mz9 f (a + b) = mz9 f a ≫ mz9 f b := by
  induction b with
  | zero => simp [mz9]
  | succ b ih => simp [mz9,ih,Category.assoc]
lemma mz0Q {X : Type} [TopologicalSpace X] {m n : ℕ}
    (f : C(Δ m,X)) (c : Aff n (Δ m)) :
    mz8 f c ≫ (mzq X).f n = mz8 f (mzR n c) := by
  refine Finsupp.induction_linear c (by simp [mz01])
    (λ a b ha hb ↦ by simp [mz0a,Preadditive.add_comp,ha,hb]) λ v r ↦ ?_
  have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
  rw [h1,mz02,map_smul,mz02,Linear.smul_comp]
  congr 1
  rw [mzp];dsimp only [mzq]
  rw [ιChainComplex_descChain,mzD,mzY,
    mz0o _ (λ _ u ↦ mz0n v u),mzE]
  congr 3;funext i;exact mz0R v i
lemma sdChain_pow_apply_ι {X : Type} [TopologicalSpace X] (n : ℕ) (σ : (Sing X).obj (Δop n)) :
    ∀ m,(Sing X).ιChainComplex σ ≫ (mz9 (mzq X) m).f n =
      mz8 (mz0 σ) ((mzR n)^[m] (Finsupp.single stdSimplex.vertex 1))
  | 0 => by simp [mz9,mzp,mz06]
  | m + 1 => by
    rw [mz9,HomologicalComplex.comp_f,← Category.assoc,sdChain_pow_apply_ι n σ m,
      mz0Q,Function.iterate_succ_apply']
lemma mzk {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (x : (mzb X).X n) :
    ∃ m : ℕ,((mz9 (mzq X) m).f n) x ∈ LinearMap.range ((mz1 U V).f n).hom := by
  let S : Submodule (ZMod 2) ((mzb X).X n) :=
    { carrier := { x | ∃ m,((mz9 (mzq X) m).f n) x ∈
        LinearMap.range ((mz1 U V).f n).hom }
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro x y ⟨m₁,a₁,ha₁⟩ ⟨m₂,a₂,ha₂⟩
        have hstep : ∀ k z m a,((mz1 U V).f n) a = ((mz9 (mzq X) m).f n) z →
            ((mz9 (mzq X) (m + k)).f n) z ∈
              LinearMap.range ((mz1 U V).f n).hom := λ k z m a ha ↦ by
          refine ⟨((mz9 (mzA U V) k).f n) a,?_⟩
          have hc' := ConcreteCategory.congr_hom
            (HomologicalComplex.congr_hom (mz0w (mzJ U V) k) n) a
          simp only [HomologicalComplex.comp_f,ConcreteCategory.comp_apply] at hc';rw [hc',ha]
          exact (ConcreteCategory.congr_hom
            (HomologicalComplex.congr_hom (mz1c (mzq X) m k) n) z).symm
        refine ⟨max m₁ m₂,?_⟩;rw [map_add];refine Submodule.add_mem _ ?_ ?_
        . rw [← Nat.add_sub_of_le (le_max_left m₁ m₂)];exact hstep _ x m₁ a₁ ha₁
        . rw [← Nat.add_sub_of_le (le_max_right m₁ m₂)];exact hstep _ y m₂ a₂ ha₂
      smul_mem' := λ r x ⟨m,hx⟩ ↦ ⟨m,by rw [map_smul];exact Submodule.smul_mem _ r hx⟩ }
  have hq : ModuleCat.ofHom S.mkQ = 0 := SSet.chainComplex_hom_ext λ σ ↦
    ModuleCat.hom_ext (LinearMap.ext λ r ↦ by
      change Submodule.Quotient.mk (((Sing X).ιChainComplex (R := R2) σ) r) = 0
      rw [Submodule.Quotient.mk_eq_zero];let f : C(Δ n,X) := mz0 σ;let cover : Bool -> Set (Δ n) := λ b ↦ if b then f ⁻¹' U else f ⁻¹' V
      have hopen : ∀ b,IsOpen (cover b) := λ b ↦ by
        cases b;exact hV.preimage f.continuous;exact hU.preimage f.continuous
      have hcov : (Set.univ : Set (Δ n)) ⊆ ⋃ b,cover b := λ t _ ↦ by
        rcases (show f t ∈ U ∪ V by rw [hUV];trivial) with h | h
        . exact Set.mem_iUnion.mpr ⟨true,h⟩
        . exact Set.mem_iUnion.mpr ⟨false,h⟩
      obtain ⟨δ,hδ,hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
      have hratio_lt : (n : ℝ) / (n + 1 : ℝ) < 1 := by rw [div_lt_one (by positivity)];linarith
      obtain ⟨m,hm⟩ := ((tendsto_order.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt)).2 δ hδ).exists
      refine ⟨m,?_⟩;have hpow := ConcreteCategory.congr_hom (sdChain_pow_apply_ι n σ m) r;simp only [ConcreteCategory.comp_apply] at hpow;rw [hpow]
      have hvert : ∀ i j : Fin (n + 1),dist (stdSimplex.vertex i : Δ n) (stdSimplex.vertex j) <= 1 :=
        λ i j ↦ by
          rw [Subtype.dist_eq,dist_pi_le_iff zero_le_one];intro l;have hi := mem_Icc_of_mem_stdSimplex (stdSimplex.vertex (S := ℝ) i).2 l;have hj := mem_Icc_of_mem_stdSimplex (stdSimplex.vertex (S := ℝ) j).2 l;rw [Real.dist_eq,abs_le];constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
      set c := (mzR (m := n) n)^[m] (Finsupp.single stdSimplex.vertex 1)
      have hsmall : ∀ w ∈ c.support,
          Set.range (f.comp (mz2 w)) ⊆ U \/ Set.range (f.comp (mz2 w)) ⊆ V := λ w hw ↦ by
        have hwd : ∀ i j,dist (w i) (w j) <= ((n : ℝ) / (n + 1 : ℝ)) ^ m := by simpa using mz0A m stdSimplex.vertex 1 zero_le_one hvert w hw
        obtain ⟨b,hb⟩ := hleb (mz2 w (stdSimplex.vertex 0)) (Set.mem_univ _)
        have hball : Set.range (mz2 w) ⊆ Metric.ball (mz2 w (stdSimplex.vertex 0)) δ := by
          rintro _ ⟨t,rfl⟩;rw [Metric.mem_ball]
          exact (mz0N w hwd t (stdSimplex.vertex 0)).trans_lt hm
        cases b
        . right;rintro _ ⟨t,rfl⟩;exact hb (hball ⟨t,rfl⟩)
        . left;rintro _ ⟨t,rfl⟩;exact hb (hball ⟨t,rfl⟩)
      let pre : R2 ⟶ (mzO U V).X n :=
        ∑ w ∈ c.support.attach,(c w.1) • (mzF U V).ιChainComplex
          (mz0Z (mzj (f.comp (mz2 w.1))) (by rw [mzD];exact hsmall w.1 w.2))
      have hpre : pre ≫ (mz1 U V).f n = mz8 f c := by
        simp only [pre,mz8,Preadditive.sum_comp,Linear.smul_comp,mz1];rw [Finset.sum_congr rfl λ w _ ↦ by rw [SSet.ι_chainComplexMap_f]]
        exact Finset.sum_attach c.support λ w ↦
          (c w) • (Sing X).ιChainComplex (mzj (f.comp (mz2 w)))
      exact ⟨pre r,ConcreteCategory.congr_hom hpre r⟩)
  exact (Submodule.Quotient.mk_eq_zero S).mp (ConcreteCategory.congr_hom hq x)
lemma mze {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (mz1 U V) n) := by
  let φ := HomologicalComplex.homologyMap (mz1 U V) n
  have hinj_f : ∀ k,Function.Injective ((mz1 U V).f k) := λ k ↦ by
    have := mz0i U V k;exact (ModuleCat.mono_iff_injective ((mz1 U V).f k)).mp inferInstance
  have hπ_surj : ∀ (K : mz0C),
      Function.Surjective (K.homologyπ n) := λ K ↦
    (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance
  have hker_π : ∀ (K : mz0C) (z : K.cycles n),
      K.homologyπ n z = 0 ↔ ∃ b : K.X (n + 1),K.iCycles n z = K.d (n + 1) n b := λ K z ↦ by
    have hex := (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (K.toCycles (n + 1) n)
        (K.homologyπ n) (K.toCycles_comp_homologyπ (n + 1) n))
        (K.homologyIsCokernel (n + 1) n ((ComplexShape.down ℕ).prev_eq' rfl)))
    constructor
    . intro hz;obtain ⟨b,hb⟩ := hex z hz
      have hti := ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) b;simp only [ConcreteCategory.comp_apply] at hti;exact ⟨b,hb ▸ hti⟩
    . rintro ⟨b,hb⟩
      have hi_inj : Function.Injective (K.iCycles n) :=
        (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      have hzb : K.toCycles (n + 1) n b = z := hi_inj (by
        have hti := ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) b;simp only [ConcreteCategory.comp_apply] at hti;exact hti.trans hb.symm)
      rw [← hzb];have htc := ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n + 1) n) b;simp only [ConcreteCategory.comp_apply] at htc;exact htc
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro α hα;rw [LinearMap.mem_ker] at hα
    obtain ⟨z,rfl⟩ := hπ_surj (mzO U V) α
    have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (mz1 U V) n) z;simp only [ConcreteCategory.comp_apply] at hnat;dsimp only [φ] at hα;rw [hnat] at hα
    obtain ⟨b,hb⟩ := (hker_π (mzb X) _).mp hα
    obtain ⟨m,b',hb'⟩ := mzk hU hV hUV (n + 1) b
    have hbd_small : ((mzO U V).iCycles n)
        (HomologicalComplex.cyclesMap (mz9 (mzA U V) m) n z) =
        (mzO U V).d (n + 1) n b' := by
      have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (mz9 (mzA U V) m) n) z
      have h1 := ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (mz0w (mzJ U V) m) n)
        ((mzO U V).iCycles n z)
      have h2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (mz1 U V) n) z;have h3 := ConcreteCategory.congr_hom ((mz9 (mzq X) m).comm (n + 1) n) b;have h4 := ConcreteCategory.congr_hom ((mz1 U V).comm (n + 1) n) b';simp only [HomologicalComplex.comp_f,ConcreteCategory.comp_apply] at hi h1 h2 h3 h4;rw [hi];exact hinj_f n (by rw [h1,← h2,hb,← h3,← hb',← h4])
    have hnat_pow := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (mz9 (mzA U V) m) n) z
    rw [mzr (mz10 U V) n m] at hnat_pow;simp only [ConcreteCategory.comp_apply,ConcreteCategory.id_apply] at hnat_pow;exact hnat_pow.trans ((hker_π (mzO U V) _).mpr ⟨b',hbd_small⟩)
  have hφ_surj : Function.Surjective φ := by
    intro α;obtain ⟨z,rfl⟩ := hπ_surj (mzb X) α
    obtain ⟨m,x',hx'⟩ :=
      mzk hU hV hUV n ((mzb X).iCycles n z)
    have hdx' : (mzO U V).d n ((ComplexShape.down ℕ).next n) x' = 0 := by
      let j := (ComplexShape.down ℕ).next n;apply hinj_f j;have h1 := ConcreteCategory.congr_hom ((mz1 U V).comm n j) x';have h2 := ConcreteCategory.congr_hom ((mz9 (mzq X) m).comm n j) ((mzb X).iCycles n z)
      have h3 : (mzb X).d n j ((mzb X).iCycles n z) = 0 :=
        ConcreteCategory.congr_hom ((mzb X).iCycles_d n j) z
      simp only [ConcreteCategory.comp_apply] at h1 h2;rw [← h1,hx',h2,h3,map_zero,map_zero]
    have hex := (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk ((mzO U V).iCycles n)
        ((mzO U V).d n ((ComplexShape.down ℕ).next n)) ((mzO U V).iCycles_d n _))
        ((mzO U V).cyclesIsKernel n _ rfl))
    obtain ⟨z',hz'⟩ := hex x' hdx'
    refine ⟨(mzO U V).homologyπ n z',?_⟩;have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (mz1 U V) n) z';simp only [ConcreteCategory.comp_apply] at hnat;dsimp only [φ];rw [hnat]
    have hci_inj : Function.Injective ((mzb X).iCycles n) :=
      (ModuleCat.mono_iff_injective ((mzb X).iCycles n)).mp inferInstance
    have hcz : HomologicalComplex.cyclesMap (mz1 U V) n z' =
        HomologicalComplex.cyclesMap (mz9 (mzq X) m) n z := hci_inj (by
      have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (mz1 U V) n) z';have h2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (mz9 (mzq X) m) n) z;simp only [ConcreteCategory.comp_apply] at h1 h2;rw [h1,hz',hx',h2])
    have hnat_pow := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (mz9 (mzq X) m) n) z
    rw [mzr (mz0s X) n m] at hnat_pow;simp only [ConcreteCategory.comp_apply,ConcreteCategory.id_apply] at hnat_pow;rw [hcz];exact hnat_pow.symm
  exact (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hφ_inj,hφ_surj⟩
def mz0v {X : Type} [TopologicalSpace X] (U V : Set X) : C((U ∩ V : Set X),U) :=
  ⟨λ x ↦ ⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩
def mz0h {X : Type} [TopologicalSpace X] (U V : Set X) : C((U ∩ V : Set X),V) :=
  ⟨λ x ↦ ⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩
def mz0T {X : Type} [TopologicalSpace X] (U V : Set X) :
    Sing U ⟶ mzF U V where
  app m := TypeCat.ofHom λ σ ↦
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)).app m σ,
      Or.inl (by rintro _ ⟨t,rfl⟩;exact ((TopCat.toSSetObjEquiv (TopCat.of U) m σ) t).2)⟩
def mz0D {X : Type} [TopologicalSpace X] (U V : Set X) :
    Sing V ⟶ mzF U V where
  app m := TypeCat.ofHom λ σ ↦
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)).app m σ,
      Or.inr (by rintro _ ⟨t,rfl⟩;exact ((TopCat.toSSetObjEquiv (TopCat.of V) m σ) t).2)⟩
lemma mz0J {X : Type} [TopologicalSpace X] (U V : Set X) :
    (biprod.lift (mz4 (mz0v U V)) (mz4 (mz0h U V)) :
        mzb (U ∩ V : Set X) ⟶ mzb U ⊞ mzb V) ≫
      biprod.desc (SSet.chainComplexMap (mz0T U V) R2)
        (SSet.chainComplexMap (mz0D U V) R2) = 0 := by
  have hld : (biprod.lift (mz4 (mz0v U V)) (mz4 (mz0h U V)) :
        mzb (U ∩ V : Set X) ⟶ mzb U ⊞ mzb V) ≫
      biprod.desc (SSet.chainComplexMap (mz0T U V) R2)
        (SSet.chainComplexMap (mz0D U V) R2) =
      mz4 (mz0v U V) ≫ SSet.chainComplexMap (mz0T U V) R2 +
      mz4 (mz0h U V) ≫ SSet.chainComplexMap (mz0D U V) R2 :=
    biprod.lift_desc
  rw [hld]
  have heq : mz4 (mz0v U V) ≫ SSet.chainComplexMap (mz0T U V) R2 =
      mz4 (mz0h U V) ≫ SSet.chainComplexMap (mz0D U V) R2 := by
    refine HomologicalComplex.hom_ext _ _ λ n ↦ SSet.chainComplex_hom_ext λ σ ↦ ?_
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,← Category.assoc,← Category.assoc,
      SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f,
      SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f]
    congr 1
  rw [heq];refine HomologicalComplex.hom_ext _ _ λ n ↦ mz0e _
abbrev mzI {X : Type} [TopologicalSpace X] (U V : Set X) :
    ShortComplex (mz0C) :=
  ShortComplex.mk
    (biprod.lift (mz4 (mz0v U V)) (mz4 (mz0h U V)))
    (biprod.desc (SSet.chainComplexMap (mz0T U V) R2) (SSet.chainComplexMap (mz0D U V) R2))
    (mz0J U V)
lemma mzv {X : Type} [TopologicalSpace X] (U V : Set X) :
    (mzI U V).ShortExact := by
  classical
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ λ n ↦ ?_
  dsimp only [ShortComplex.map,mzI,mz1g,HomologicalComplex.eval_obj,
    HomologicalComplex.eval_map]
  let f₀ := (biprod.lift (mz4 (mz0v U V)) (mz4 (mz0h U V))).f n;let g₀ := (biprod.desc (SSet.chainComplexMap (mz0T U V) R2) (SSet.chainComplexMap (mz0D U V) R2)).f n;let inl₀ := (biprod.inl : mzb U ⟶ mzb U ⊞ mzb V).f n;let inr₀ := (biprod.inr : mzb V ⟶ mzb U ⊞ mzb V).f n;let fst₀ := (biprod.fst : mzb U ⊞ mzb V ⟶ mzb U).f n;let snd₀ := (biprod.snd : mzb U ⊞ mzb V ⟶ mzb V).f n
  let rV : (mzb V).X n ⟶ (mzb (U ∩ V : Set X)).X n := mz05 λ σ ↦
    if h : Set.range (Subtype.val ∘ mz0 σ) ⊆ U then
      (Sing (U ∩ V : Set X)).ιChainComplex
        (mzj ⟨λ t ↦ ⟨(mz0 σ t).1,h ⟨t,rfl⟩,(mz0 σ t).2⟩,
          (continuous_subtype_val.comp (mz0 σ).continuous).subtype_mk _⟩)
    else 0
  let r := snd₀ ≫ rV
  let s : (mzO U V).X n ⟶ (mzb U ⊞ mzb V).X n := mz05 λ σ ↦
    if h : Set.range (mz0 (mzx σ)) ⊆ U then
      (Sing U).ιChainComplex (mzj ⟨λ t ↦ ⟨mz0 (mzx σ) t,h ⟨t,rfl⟩⟩,
        (mz0 (mzx σ)).continuous.subtype_mk _⟩) ≫ inl₀
    else
      have hV' := (mz0r σ).resolve_left h
      (Sing V).ιChainComplex (mzj ⟨λ t ↦ ⟨mz0 (mzx σ) t,hV' ⟨t,rfl⟩⟩,
        (mz0 (mzx σ)).continuous.subtype_mk _⟩) ≫ inr₀
  have hfr : f₀ ≫ r = 𝟙 _ := SSet.chainComplex_hom_ext λ σ ↦ by
    have hcomp : f₀ ≫ r = (mz4 (mz0h U V)).f n ≫ rV := by dsimp only [f₀,r,snd₀];rw [← Category.assoc,← HomologicalComplex.comp_f,biprod.lift_snd]
    have hU' : Set.range (Subtype.val ∘ mz0
        ((TopCat.toSSet.map (TopCat.ofHom (mz0h U V))).app _ σ)) ⊆ U := by
      rintro _ ⟨t,rfl⟩;exact ((mz0 σ) t).2.1
    rw [hcomp,← Category.assoc,SSet.ι_chainComplexMap_f,ιChainComplex_descChain,dif_pos hU',
      Category.comp_id];congr 1
  have hgU : inl₀ ≫ g₀ = (SSet.chainComplexMap (mz0T U V) R2).f n := by dsimp only [inl₀,g₀];rw [← HomologicalComplex.comp_f,biprod.inl_desc]
  have hgV : inr₀ ≫ g₀ = (SSet.chainComplexMap (mz0D U V) R2).f n := by dsimp only [inr₀,g₀];rw [← HomologicalComplex.comp_f,biprod.inr_desc]
  have hsg : s ≫ g₀ = 𝟙 _ := SSet.chainComplex_hom_ext λ σ ↦ by
    rw [← Category.assoc,ιChainComplex_descChain,Category.comp_id]
    by_cases h : Set.range (mz0 (mzx σ)) ⊆ U
    . rw [dif_pos h,Category.assoc,hgU,SSet.ι_chainComplexMap_f];congr 1
    . rw [dif_neg h,Category.assoc,hgV,SSet.ι_chainComplexMap_f];congr 1
  have hsplit : r ≫ f₀ + g₀ ≫ s = 𝟙 _ := by
    have htot : fst₀ ≫ inl₀ + snd₀ ≫ inr₀ = 𝟙 _ :=
      HomologicalComplex.congr_hom (biprod.total (X := mzb U) (Y := mzb V)) n
    suffices hlr : inl₀ ≫ (r ≫ f₀ + g₀ ≫ s) = inl₀ /\ inr₀ ≫ (r ≫ f₀ + g₀ ≫ s) = inr₀ by
      calc r ≫ f₀ + g₀ ≫ s = (fst₀ ≫ inl₀ + snd₀ ≫ inr₀) ≫ (r ≫ f₀ + g₀ ≫ s) := by
              rw [htot,Category.id_comp]
        _ = fst₀ ≫ inl₀ ≫ (r ≫ f₀ + g₀ ≫ s) + snd₀ ≫ inr₀ ≫ (r ≫ f₀ + g₀ ≫ s) := by simp only [Preadditive.add_comp,Category.assoc]
        _ = 𝟙 _ := by rw [hlr.1,hlr.2,htot]
    constructor
    . rw [Preadditive.comp_add]
      have h1 : inl₀ ≫ r ≫ f₀ = 0 := by
        dsimp only [inl₀,r,snd₀]
        rw [← Category.assoc,← Category.assoc,← HomologicalComplex.comp_f,biprod.inl_snd,
          HomologicalComplex.zero_f,zero_comp,zero_comp]
      rw [h1,zero_add];refine SSet.chainComplex_hom_ext λ σ ↦ ?_
      have hU' : Set.range (mz0 (mzx ((mz0T U V).app (Δop n) σ))) ⊆ U := by rintro _ ⟨t,rfl⟩;exact ((mz0 σ) t).2
      rw [← Category.assoc inl₀ g₀ s,hgU,← Category.assoc,SSet.ι_chainComplexMap_f,
        ιChainComplex_descChain,dif_pos hU'];congr 2
    . rw [Preadditive.comp_add];refine SSet.chainComplex_hom_ext λ σ ↦ ?_
      have hrs : inr₀ ≫ snd₀ = 𝟙 _ := by dsimp only [inr₀,snd₀];rw [← HomologicalComplex.comp_f,biprod.inr_snd,HomologicalComplex.id_f]
      rw [Preadditive.comp_add];dsimp only [r]
      rw [Category.assoc snd₀ rV f₀,← Category.assoc inr₀ snd₀,hrs,Category.id_comp,
        ← Category.assoc inr₀ g₀ s,hgV]
      by_cases hU' : Set.range (Subtype.val ∘ mz0 σ) ⊆ U
      . have hU'' : Set.range (mz0 (mzx ((mz0D U V).app (Δop n) σ))) ⊆ U := hU'
        have hf_eq : f₀ = (mz4 (mz0v U V)).f n ≫ inl₀ + (mz4 (mz0h U V)).f n ≫ inr₀ := by
          have h1 : biprod.lift (mz4 (mz0v U V)) (mz4 (mz0h U V)) =
              mz4 (mz0v U V) ≫ biprod.inl + mz4 (mz0h U V) ≫ biprod.inr := by
            apply biprod.hom_ext <;> simp
          exact HomologicalComplex.congr_hom h1 n
        have hterm1 : ((Sing V).ιChainComplex σ ≫ rV) ≫ f₀ =
            (Sing U).ιChainComplex (mzj ⟨λ t ↦ ⟨(mz0 σ t).1,hU' ⟨t,rfl⟩⟩,
              (continuous_subtype_val.comp (mz0 σ).continuous).subtype_mk _⟩) ≫ inl₀ +
            (Sing V).ιChainComplex σ ≫ inr₀ := by
          rw [ιChainComplex_descChain,dif_pos hU',hf_eq,Preadditive.comp_add,← Category.assoc,
            ← Category.assoc,SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f];congr 1
        have hterm2 : ((Sing V).ιChainComplex σ ≫ (SSet.chainComplexMap (mz0D U V) R2).f n) ≫ s =
            (Sing U).ιChainComplex (mzj ⟨λ t ↦ ⟨(mz0 σ t).1,hU' ⟨t,rfl⟩⟩,
              (continuous_subtype_val.comp (mz0 σ).continuous).subtype_mk _⟩) ≫ inl₀ := by
          rw [SSet.ι_chainComplexMap_f,ιChainComplex_descChain,dif_pos hU''];congr 2
        rw [← Category.assoc,hterm1,← Category.assoc,hterm2,
          add_comm ((Sing U).ιChainComplex _ ≫ _),add_assoc,mz0e,add_zero]
      . have hU'' : ¬ Set.range (mz0 (mzx ((mz0D U V).app (Δop n) σ))) ⊆ U := hU'
        rw [← Category.assoc,ιChainComplex_descChain,dif_neg hU',zero_comp,zero_add,
          ← Category.assoc,SSet.ι_chainComplexMap_f,ιChainComplex_descChain,dif_neg hU''];congr 2
  refine ShortComplex.ShortExact.mk' ?_ (SplitMono.mono ⟨r,hfr⟩) (SplitEpi.epi ⟨s,hsg⟩);rw [ShortComplex.moduleCat_exact_iff];intro x₂ hx₂;refine ⟨r x₂,?_⟩;have h := ConcreteCategory.congr_hom hsplit x₂;change f₀ (r x₂) + s (g₀ x₂) = x₂ at h;change g₀ x₂ = 0 at hx₂;rw [hx₂,map_zero,add_zero] at h;exact h
lemma mzT {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (n : ℕ) (hn : 1 <= n) :
    Nonempty (mzw (n + 1) X ≅ mzw n (U ∩ V : Set X)) := by
  have hS := mzv U V;have := mze hU hV hUV (n + 1)
  have hzero_uv : ∀ k,k ≠ 0 -> IsZero ((mzb U ⊞ mzb V).homology k) := λ k hk ↦
    IsZero.of_iso (mz0M (mz5 U hk)
      (mz5 V hk)) (mzW (mzb U) (mzb V) k)
  have hδ : IsIso (hS.δ (n + 1) n rfl) :=
    mz0f _ _ (hS.homology_exact₃ (n + 1) n rfl)
      (hS.homology_exact₁ (n + 1) n rfl) (hzero_uv (n + 1) (by omega)) (hzero_uv n (by omega))
  exact ⟨(asIso (HomologicalComplex.homologyMap (mz1 U V) (n + 1))).symm ≪≫
    @asIso _ _ _ _ (hS.δ (n + 1) n rfl) hδ⟩
lemma mzl {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V]
    [Module.Finite (ZMod 2) (mzw 0 (U ∩ V : Set X))] [Module.Finite (ZMod 2) (mzw 0 X)] :
    Module.Finite (ZMod 2) (mzw 1 X) ∧
      Module.finrank (ZMod 2) (mzw 1 X) + 2 =
        Module.finrank (ZMod 2) (mzw 0 (U ∩ V : Set X)) + Module.finrank (ZMod 2) (mzw 0 X) := by
  have hS := mzv U V;have := mze hU hV hUV 1;have := mze hU hV hUV 0
  have hUV1 : IsZero ((mzb U ⊞ mzb V).homology 1) :=
    IsZero.of_iso (mz0M (mz5 U one_ne_zero)
      (mz5 V one_ne_zero)) (mzW (mzb U) (mzb V) 1)
  have : Mono (hS.δ 1 0 rfl) :=
    (ShortComplex.exact_iff_mono _ (hUV1.eq_of_src _ _)).mp (hS.homology_exact₃ 1 0 rfl)
  have : Epi (HomologicalComplex.homologyMap (mzI U V).g 0) :=
    have := hS.epi_g
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (λ j hj ↦ Nat.succ_ne_zero j hj)
  have ⟨_,hdimU⟩ := mz6 U;have ⟨_,hdimV⟩ := mz6 V;have ⟨_,hdimBp⟩ := mz0E (mzw 0 U) (mzw 0 V);let leBp := mz7 (mzW (mzb U) (mzb V) 0);have : Module.Finite (ZMod 2) ((mzb U ⊞ mzb V).homology 0) := Module.Finite.equiv leBp.symm;let le0 := mz7 (asIso (HomologicalComplex.homologyMap (mz1 U V) 0));have : Module.Finite (ZMod 2) ((mzO U V).homology 0) := Module.Finite.equiv le0.symm
  obtain ⟨_,hdimSmall1⟩ := mz16 _ _ (hS.homology_exact₁ 1 0 rfl) (hS.homology_exact₂ 0)
  let le1 := mz7 (asIso (HomologicalComplex.homologyMap (mz1 U V) 1)).symm;refine ⟨Module.Finite.equiv le1.symm,?_⟩;rw [le1.finrank_eq];rw [leBp.finrank_eq,hdimBp,hdimU,hdimV,le0.finrank_eq] at hdimSmall1;exact hdimSmall1
lemma mzP {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U ∩ V : Set X)] (n : ℕ) (hn : 1 <= n) :
    ∃ g : (mzw n U ⊞ mzw n V : Mod2) ⟶ mzw n X,Function.Injective g := by
  have hS := mzv U V;have := mze hU hV hUV n;have hzero := mz5 (U ∩ V : Set X) (by omega : n ≠ 0)
  have : Mono (HomologicalComplex.homologyMap (mzI U V).g n) :=
    (ShortComplex.exact_iff_mono _ (hzero.eq_of_src _ _)).mp (hS.homology_exact₂ n)
  let g : (mzw n U ⊞ mzw n V : Mod2) ⟶ mzw n X :=
    (mzW (mzb U) (mzb V) n).inv ≫
      HomologicalComplex.homologyMap (mzI U V).g n ≫
      HomologicalComplex.homologyMap (mz1 U V) n
  have : Mono (HomologicalComplex.homologyMap (mzI U V).g n ≫
      HomologicalComplex.homologyMap (mz1 U V) n) := mono_comp _ _
  have : Mono g := mono_comp _ _;exact ⟨g,(ModuleCat.mono_iff_injective g).mp inferInstance⟩
end MayerVietoris
section Spheres
abbrev mzf (d : ℕ) := EuclideanSpace ℝ (Fin d)
lemma mzG {X : Type} [TopologicalSpace X] (x₀ : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    ContractibleSpace X :=
  ⟨⟨{
    toFun := ContinuousMap.const X ()
    invFun := ContinuousMap.const Unit x₀
    left_inv := ⟨H.symm⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  }⟩⟩
def mz3 {d : ℕ} (a : mzf d)
    (t : unitInterval) (u : mzf d) : mzf d :=
  ‖(1 - (t : ℝ)) • u + (t : ℝ) • a‖⁻¹ • ((1 - (t : ℝ)) • u + (t : ℝ) • a)
lemma mzQ {d : ℕ} {u a : mzf d}
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hne : u ≠ -a) (t : unitInterval) :
    (1 - (t : ℝ)) • u + (t : ℝ) • a ≠ 0 := by
  intro h;have h1 : (1 - (t : ℝ)) • u = (t : ℝ) • (-a) := by rw [smul_neg,eq_neg_iff_add_eq_zero];exact h
  have hn : ‖(1 - (t : ℝ)) • u‖ = ‖(t : ℝ) • (-a)‖ := congr_arg norm h1
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1,hu,norm_neg,ha,mul_one,mul_one] at hn
  exact hne (smul_right_injective _ (show (1 - (t : ℝ)) ≠ 0 by linarith) (by dsimp only;rw [h1,hn]))
lemma mzt {d : ℕ} {u a : mzf d}
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hne : u ≠ -a) (t : unitInterval) :
    mz3 a t u ≠ -a := by
  intro h;set w := (1 - (t : ℝ)) • u + (t : ℝ) • a;have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (mzQ hu ha hne t)
  have hw : w = ‖w‖ • (-a) := by
    have := congr_arg (‖w‖ • ·) h
    rw [mz3,smul_smul,mul_inv_cancel₀ (ne_of_gt hwn),one_smul] at this;exact this
  have h1 : (1 - (t : ℝ)) • u = (‖w‖ + (t : ℝ)) • (-a) := by rw [eq_sub_of_add_eq hw];module
  have hn : ‖(1 - (t : ℝ)) • u‖ = ‖(‖w‖ + (t : ℝ)) • (-a)‖ := congr_arg norm h1
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg (by linarith [t.2.1]),hu,norm_neg,ha,mul_one,mul_one] at hn
  exact hne (smul_right_injective _ (show (1 - (t : ℝ)) ≠ 0 by linarith [t.2.1]) (by dsimp only;rw [h1,hn]))
lemma mzi {d : ℕ} {u a : mzf d}
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hne : u ≠ -a) (t : unitInterval) :
    ‖mz3 a t u‖ = 1 := by
  rw [mz3,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (mzQ hu ha hne t))]
lemma mzC {d : ℕ} {u a : mzf d} (hu : ‖u‖ = 1) :
    mz3 a 0 u = u := by simp [mz3,hu]
lemma mzN {d : ℕ} {u a : mzf d} (ha : ‖a‖ = 1) :
    mz3 a 1 u = a := by simp [mz3,ha]
lemma mz00 {d : ℕ} {a : mzf d} (ha : ‖a‖ = 1) (t : unitInterval) :
    mz3 a t a = a := by
  have hlin : (1 - (t : ℝ)) • a + (t : ℝ) • a = a := by rw [← add_smul];simp
  simp [mz3,hlin,ha]
lemma mzg {X : Type} [TopologicalSpace X] {d : ℕ}
    {a : mzf d} (ha : ‖a‖ = 1)
    {u : X -> mzf d} (hu_cont : Continuous u) {S : Set X}
    (hu_norm : ∀ x ∈ S,‖u x‖ = 1) (hu_ne : ∀ x ∈ S,u x ≠ -a) :
    ContinuousOn (λ p : unitInterval × X ↦ mz3 a p.1 (u p.2)) (Set.univ ×ˢ S) := by
  have hw : Continuous λ p : unitInterval × X ↦ (1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • a :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hu_cont.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  exact (hw.continuousOn.norm.inv₀ λ p hp ↦ norm_ne_zero_iff.mpr
    (mzQ (hu_norm p.2 hp.2) ha (hu_ne p.2 hp.2) p.1)).smul hw.continuousOn
lemma mzc {d : ℕ} (a : mzf d) (ha : ‖a‖ = 1) :
    ContractibleSpace ({x : SphereIn d | x.1 ≠ -a} : Set (SphereIn d)) := by
  let a' : {x : SphereIn d | x.1 ≠ -a} :=
    ⟨⟨a,mem_sphere_zero_iff_norm.mpr ha⟩,λ h ↦ by
      have h2 : (2 : ℝ) • a = 0 := by rw [two_smul];exact add_eq_zero_iff_eq_neg.mpr h
      have : a = 0 := smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) (by simpa using h2);rw [this,norm_zero] at ha;norm_num at ha⟩
  exact mzG a' {
    toFun := λ p ↦
      ⟨⟨mz3 a p.1 p.2.1.1,mem_sphere_zero_iff_norm.mpr
          (mzi (mem_sphere_zero_iff_norm.mp p.2.1.2) ha p.2.2 p.1)⟩,
        mzt (mem_sphere_zero_iff_norm.mp p.2.1.2) ha p.2.2 p.1⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _;rw [← continuousOn_univ,← Set.univ_prod_univ]
      exact mzg ha (continuous_subtype_val.comp continuous_subtype_val)
        (λ x _ ↦ mem_sphere_zero_iff_norm.mp x.1.2) (λ x _ ↦ x.2)
    map_zero_left := λ x ↦ by
      ext : 2;exact mzC (mem_sphere_zero_iff_norm.mp x.1.2)
    map_one_left := λ x ↦ by ext : 2;exact mzN ha
  }
def mzX (d : ℕ) :
    let N : mzf (d + 1) := EuclideanSpace.single (Fin.last d) 1
    ContinuousMap.HomotopyEquiv
      (({x : SphereIn (d + 1) | x.1 ≠ N} ∩ {x : SphereIn (d + 1) | x.1 ≠ -N} :
          Set (SphereIn (d + 1))))
      (SphereIn d) := by
  intro N
  let UV := ({x : SphereIn (d + 1) | x.1 ≠ N} ∩ {x : SphereIn (d + 1) | x.1 ≠ -N} :
    Set (SphereIn (d + 1)))
  let proj : mzf (d + 1) -> mzf d :=
    λ x ↦ WithLp.toLp 2 (λ i : Fin d ↦ x i.castSucc)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi λ i ↦ (EuclideanSpace.proj i.castSucc).continuous)
  have hproj_ne : ∀ x : UV,proj x.1.1 ≠ 0 := λ x h0 ↦ by
    have hcoord : ∀ i : Fin d,x.1.1 i.castSucc = 0 := λ i ↦ by
      simpa [proj] using congr_fun (congr_arg WithLp.ofLp h0) i
    have hnorm : ‖x.1.1‖ ^ 2 = (x.1.1 (Fin.last d)) ^ 2 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc];simp [hcoord]
    rw [mem_sphere_zero_iff_norm.mp x.1.2,one_pow] at hnorm;rcases sq_eq_one_iff.mp hnorm.symm with h1 | h1
    . exact x.2.1 (by ext j;refine Fin.lastCases (by simp [N,h1]) (λ i ↦ by simp [N,hcoord i,Fin.castSucc_ne_last]) j)
    . exact x.2.2 (by ext j;refine Fin.lastCases (by simp [N,h1]) (λ i ↦ by simp [N,hcoord i,Fin.castSucc_ne_last]) j)
  let snocE : mzf d -> ℝ -> mzf (d + 1) :=
    λ y r ↦ WithLp.toLp 2 (Fin.snoc (λ i ↦ y i) r)
  have hsnoc_cont : Continuous (λ p : mzf d × ℝ ↦ snocE p.1 p.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi λ j ↦
      Fin.lastCases (by simpa using continuous_snd) (λ i ↦ by
        have : (λ p : mzf d × ℝ ↦
            Fin.snoc (α := λ _ ↦ ℝ) (λ k ↦ p.1 k) p.2 i.castSucc) = λ p ↦ p.1 i := by
          ext p;simp
        rw [this];exact (EuclideanSpace.proj i).continuous.comp continuous_fst) j)
  have hsnoc_norm_sq : ∀ y r,‖snocE y r‖ ^ 2 = ‖y‖ ^ 2 + r ^ 2 := λ y r ↦ by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc];simp [snocE,Real.norm_eq_abs,sq_abs]
  have hsnoc_ne_zero : ∀ y r,y ≠ 0 -> snocE y r ≠ 0 := λ y r hy h0 ↦ by
    have hsq := hsnoc_norm_sq y r;rw [h0,norm_zero,zero_pow two_ne_zero] at hsq;exact hy (norm_eq_zero.mp (by nlinarith [norm_nonneg y]))
  have hsnoc_normalize_ne : ∀ y r (hy : y ≠ 0),
      let w := snocE y r;‖w‖⁻¹ • w ≠ N /\ ‖w‖⁻¹ • w ≠ -N := by
    intro y r hy w;have hw0 := hsnoc_ne_zero y r hy
    obtain ⟨i,hi⟩ : ∃ i : Fin d,y i ≠ 0 := by by_contra hall;push Not at hall;exact hy (by ext i;exact hall i)
    constructor <;> intro h <;>
    . have hc := congr_arg (λ v : mzf (d + 1) ↦ v i.castSucc) h
      simp only [w,snocE,N,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,Fin.snoc_castSucc,
        PiLp.single_apply,Fin.castSucc_ne_last,↓reduceIte,neg_zero] at hc
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw0)) hi hc
  let toF : C(UV,SphereIn d) :=
    { toFun := λ x ↦ ⟨‖proj x.1.1‖⁻¹ • proj x.1.1,by
        rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hproj_ne x))]⟩
      continuous_toFun := by
        have hp : Continuous λ x : UV ↦ proj x.1.1 :=
          hproj_cont.comp (continuous_subtype_val.comp continuous_subtype_val)
        exact (Continuous.smul (hp.norm.inv₀ λ x ↦ norm_ne_zero_iff.mpr (hproj_ne x)) hp).subtype_mk _ }
  let invF : C(SphereIn d,UV) :=
    { toFun := λ y ↦ ⟨⟨snocE y.1 0,by
        rw [mem_sphere_zero_iff_norm];have hsq := hsnoc_norm_sq y.1 0;rw [mem_sphere_zero_iff_norm.mp y.2] at hsq;nlinarith [norm_nonneg (snocE y.1 0)]⟩,by
        constructor <;> intro h <;>
        . have hc := congr_arg (λ v : mzf (d + 1) ↦ v (Fin.last d)) h;simp [snocE,N] at hc⟩
      continuous_toFun := by refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _;exact hsnoc_cont.comp (continuous_subtype_val.prodMk continuous_const) }
  have hright : toF.comp invF = ContinuousMap.id (SphereIn d) := by
    ext y i;have hp : proj (snocE y.1 0) = y.1 := by ext j;simp [proj,snocE]
    simp [toF,invF,hp,mem_sphere_zero_iff_norm.mp y.2]
  have hleftH : ContinuousMap.Homotopy (ContinuousMap.id UV) (invF.comp toF) :=
    { toFun := λ p ↦
        let w := snocE (proj p.2.1.1) ((1 - (p.1 : ℝ)) * p.2.1.1 (Fin.last d))
        ⟨⟨‖w‖⁻¹ • w,by
          rw [mem_sphere_zero_iff_norm,norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hsnoc_ne_zero _ _ (hproj_ne p.2)))]⟩,
          hsnoc_normalize_ne _ _ (hproj_ne p.2)⟩
      continuous_toFun := by
        have hv : Continuous λ p : unitInterval × UV ↦ p.2.1.1 :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
        have hw : Continuous λ p : unitInterval × UV ↦
            snocE (proj p.2.1.1) ((1 - (p.1 : ℝ)) * p.2.1.1 (Fin.last d)) :=
          hsnoc_cont.comp ((hproj_cont.comp hv).prodMk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              ((EuclideanSpace.proj (Fin.last d)).continuous.comp hv)))
        exact ((Continuous.smul (hw.norm.inv₀ λ p ↦ norm_ne_zero_iff.mpr
          (hsnoc_ne_zero _ _ (hproj_ne p.2))) hw).subtype_mk _).subtype_mk _
      map_zero_left := λ x ↦ by
        ext : 2
        have hsn : snocE (proj x.1.1) ((1 - (0 : ℝ)) * x.1.1 (Fin.last d)) = x.1.1 := by ext j;exact Fin.lastCases (by simp [snocE]) (λ i ↦ by simp [snocE,proj]) j
        dsimp only [ContinuousMap.id_apply,ContinuousMap.coe_mk]
        change ‖snocE (proj x.1.1) ((1 - (0 : ℝ)) * x.1.1 (Fin.last d))‖⁻¹ •
          snocE (proj x.1.1) ((1 - (0 : ℝ)) * x.1.1 (Fin.last d)) = x.1.1
        rw [hsn,mem_sphere_zero_iff_norm.mp x.1.2,inv_one,one_smul]
      map_one_left := λ x ↦ by
        ext j
        have hnorm : ‖snocE (proj x.1.1) 0‖ = ‖proj x.1.1‖ := by have hsq := hsnoc_norm_sq (proj x.1.1) 0;nlinarith [norm_nonneg (snocE (proj x.1.1) 0),norm_nonneg (proj x.1.1)]
        dsimp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,toF,invF]
        change (‖snocE (proj x.1.1) ((1 - (1 : ℝ)) * x.1.1 (Fin.last d))‖⁻¹ •
          snocE (proj x.1.1) ((1 - (1 : ℝ)) * x.1.1 (Fin.last d))) j =
          snocE (‖proj x.1.1‖⁻¹ • proj x.1.1) 0 j
        rw [sub_self,zero_mul,hnorm];exact Fin.lastCases (by simp [snocE]) (λ i ↦ by simp [snocE]) j }
  exact { toFun := toF,invFun := invF,left_inv := ⟨hleftH.symm⟩,
          right_inv := hright ▸ ⟨ContinuousMap.Homotopy.refl _⟩ }
lemma mzh {d : ℕ} (a : mzf d) (ha : ‖a‖ = 1) :
    ContractibleSpace ({x : SphereIn d | x.1 ≠ a} : Set (SphereIn d)) := by
  have heq : ({x : SphereIn d | x.1 ≠ -(-a)} : Set (SphereIn d)) = {x | x.1 ≠ a} := by ext x;simp
  exact heq ▸ mzc (-a) (by simp [ha])
lemma mzS (d : ℕ) (hd : 1 <= d) :
    PathConnectedSpace (SphereIn (d + 1)) := by
  let N : mzf (d + 1) := EuclideanSpace.single (Fin.last d) 1;let U : Set (SphereIn (d + 1)) := {x | x.1 ≠ N};let V : Set (SphereIn (d + 1)) := {x | x.1 ≠ -N};have hN : ‖N‖ = 1 := by simp [N]
  have : ContractibleSpace U := mzh N hN;have : ContractibleSpace V := mzc N hN
  let p₀ : SphereIn (d + 1) :=
    ⟨EuclideanSpace.single (0 : Fin (d + 1)) 1,by rw [mem_sphere_zero_iff_norm];simp⟩
  have h0ne : (0 : Fin (d + 1)) ≠ Fin.last d := λ h ↦ by
    have := congr_arg Fin.val h;simp at this;omega
  have hpU : p₀ ∈ U := λ h ↦ by
    have hc := congr_arg (λ v : mzf (d + 1) ↦ v (Fin.last d)) h;simp [p₀,N,h0ne] at hc
  have hpV : p₀ ∈ V := λ h ↦ by
    have hc := congr_arg (λ v : mzf (d + 1) ↦ v (Fin.last d)) h;simp [p₀,N,h0ne] at hc
  have hjoin : ∀ x : SphereIn (d + 1),Joined x p₀ := λ x ↦ by
    by_cases hxU : x ∈ U
    . obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x,hxU⟩ : U) ⟨p₀,hpU⟩
      exact ⟨γ.map continuous_subtype_val⟩
    . have hxV : x ∈ V := by
        simp only [U,Set.mem_ofPred_eq,not_not] at hxU;intro h;rw [hxU] at h;have hc := congr_arg (λ v : mzf (d + 1) ↦ v (Fin.last d)) h;simp [N] at hc;linarith
      obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x,hxV⟩ : V) ⟨p₀,hpV⟩
      exact ⟨γ.map continuous_subtype_val⟩
  exact ⟨⟨p₀⟩,λ x y ↦ (hjoin x).trans (hjoin y).symm⟩
def sphereInOneEquivBool : SphereIn 1 ≃ Bool where
  toFun x := decide (0 < x.1 0)
  invFun b :=
    ⟨EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else -1),by
      rw [mem_sphere_zero_iff_norm,PiLp.norm_single];split_ifs <;> norm_num⟩
  left_inv x := by
    ext i;fin_cases i
    have hsq : (x.1 0) ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.mp x.2;rw [EuclideanSpace.norm_eq] at this;simp only [Fin.sum_univ_one,Real.norm_eq_abs,sq_abs] at this
      have := congr_arg (· ^ 2) this
      rwa [Real.sq_sqrt (sq_nonneg _),one_pow] at this
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  right_inv b := by cases b <;> simp
lemma mz09 :
    Module.Finite (ZMod 2) (mzw 0 (SphereIn 1)) ∧
      Module.finrank (ZMod 2) (mzw 0 (SphereIn 1)) = 2 := by
  let ft : Fintype (SphereIn 1) := Fintype.ofEquiv Bool sphereInOneEquivBool.symm;have : Finite (SphereIn 1) := Finite.of_fintype _;have : DiscreteTopology (SphereIn 1) := Finite.instDiscreteTopology;have ⟨hfin,hdim⟩ := @mzL (SphereIn 1) _ _ ft;exact ⟨hfin,by rw [hdim,@Fintype.card_congr _ _ ft _ sphereInOneEquivBool,Fintype.card_bool]⟩
lemma mz08 (d : ℕ) :
    let N : mzf (d + 2) := EuclideanSpace.single (Fin.last (d + 1)) 1
    ({x : SphereIn (d + 2) | x.1 ≠ N} ∪ {x : SphereIn (d + 2) | x.1 ≠ -N} : Set (SphereIn (d + 2))) =
      Set.univ := by
  intro N;ext x;simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_univ,iff_true];by_contra h;push Not at h;have hc := congr_arg (λ v : mzf (d + 2) ↦ v (Fin.last (d + 1))) (h.1.symm.trans h.2);simp [N] at hc;linarith
lemma mz0p : ∀ (d n : ℕ),1 <= n →
    Module.Finite (ZMod 2) (mzw n (SphereIn d)) ∧
      Module.finrank (ZMod 2) (mzw n (SphereIn d)) = if d = n + 1 then 1 else 0
  | 0,n,hn => by
    have : IsEmpty (SphereIn 0) := ⟨λ x ↦ by
      have h := mem_sphere_zero_iff_norm.mp x.2;rw [Subsingleton.elim x.1 0,norm_zero] at h;norm_num at h⟩
    rw [if_neg (by omega)]
    exact mzn (mzd (SphereIn 0) (n := n) (by omega))
  | 1,n,hn => by
    have : Finite (SphereIn 1) := Finite.of_equiv Bool sphereInOneEquivBool.symm;have : DiscreteTopology (SphereIn 1) := Finite.instDiscreteTopology;rw [if_neg (by omega)]
    exact mzn (mzd (SphereIn 1) (n := n) (by omega))
  | d + 2,0,hn => by omega
  | d + 2,1,_ => by
    let N : mzf (d + 2) := EuclideanSpace.single (Fin.last (d + 1)) 1;let U : Set (SphereIn (d + 2)) := {x | x.1 ≠ N};let V : Set (SphereIn (d + 2)) := {x | x.1 ≠ -N};have hN : ‖N‖ = 1 := by simp [N]
    have : ContractibleSpace U := mzh N hN;have : ContractibleSpace V := mzc N hN;have : PathConnectedSpace (SphereIn (d + 2)) := mzS (d + 1) (by omega);have ⟨_,hdimX⟩ := mz6 (SphereIn (d + 2));let le0 := mz7 (mza (mzX (d + 1)) 0);have hUo : IsOpen U := isOpen_ne.preimage continuous_subtype_val;have hVo : IsOpen V := isOpen_ne.preimage continuous_subtype_val
    cases d with
    | zero =>
      have ⟨_,hdim1⟩ := mz09;have : Module.Finite (ZMod 2) (mzw 0 (U ∩ V : Set (SphereIn 2))) := Module.Finite.equiv le0.symm;have ⟨hfinH1,hdimH1⟩ := mzl hUo hVo (mz08 0);refine ⟨hfinH1,?_⟩;rw [le0.finrank_eq,hdim1,hdimX] at hdimH1;rw [if_pos rfl];omega
    | succ d' =>
      have : PathConnectedSpace (SphereIn (d' + 2)) := mzS (d' + 1) (by omega);have ⟨_,hdimS⟩ := mz6 (SphereIn (d' + 2))
      have : Module.Finite (ZMod 2) (mzw 0 (U ∩ V : Set (SphereIn (d' + 3)))) :=
        Module.Finite.equiv le0.symm
      have ⟨hfinH1,hdimH1⟩ := mzl hUo hVo (mz08 (d' + 1));refine ⟨hfinH1,?_⟩;rw [le0.finrank_eq,hdimS,hdimX] at hdimH1;rw [if_neg (by omega)];omega
  | d + 2,m + 2,_ => by
    let N : mzf (d + 2) := EuclideanSpace.single (Fin.last (d + 1)) 1;let U : Set (SphereIn (d + 2)) := {x | x.1 ≠ N};let V : Set (SphereIn (d + 2)) := {x | x.1 ≠ -N};have hN : ‖N‖ = 1 := by simp [N]
    have hUo : IsOpen U := isOpen_ne.preimage continuous_subtype_val;have hVo : IsOpen V := isOpen_ne.preimage continuous_subtype_val;have : ContractibleSpace U := mzh N hN;have : ContractibleSpace V := mzc N hN
    obtain ⟨isoMV⟩ := mzT hUo hVo (mz08 d) (m + 1) (by omega)
    let le := mz7 (isoMV ≪≫ mza (mzX (d + 1)) (m + 1))
    obtain ⟨_,hdimIH⟩ := mz0p (d + 1) (m + 1) (by omega)
    exact ⟨Module.Finite.equiv le.symm,by rw [le.finrank_eq,hdimIH];simp⟩
end Spheres
section WedgeSpheresProof
lemma mzZ {k : ℕ} [NeZero k] {x : mzf k}
    (h1 : dist x (EuclideanSpace.single (0 : Fin k) 1) = 1)
    (h2 : dist x (-(EuclideanSpace.single (0 : Fin k) 1)) = 1) : x = 0 := by
  let e0 : mzf k := EuclideanSpace.single (0 : Fin k) 1;have he0 : ‖e0‖ = 1 := by simp [e0]
  rw [dist_eq_norm] at h1 h2;have h1' : ‖x - e0‖ ^ 2 = 1 := by rw [h1,one_pow]
  have h2' : ‖x + e0‖ ^ 2 = 1 := by rw [sub_neg_eq_add] at h2;rw [h2,one_pow]
  rw [norm_sub_sq_real,he0,one_pow] at h1';rw [norm_add_sq_real,he0,one_pow] at h2';exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
def mz0u (k : ℕ) [NeZero k] :
    let e0 : mzf k := EuclideanSpace.single (0 : Fin k) 1
    ContinuousMap.HomotopyEquiv
      ({x : WedgeSpheres k | x.1 ≠ (-2 : ℝ) • e0} : Set (WedgeSpheres k))
      (SphereIn k) := by
  intro e0;let U : Set (WedgeSpheres k) := {x | x.1 ≠ (-2 : ℝ) • e0};have he0 : ‖e0‖ = 1 := by simp [e0]
  have hvalU : Continuous λ x : U ↦ x.1.1 := continuous_subtype_val.comp continuous_subtype_val;let S1 : Set U := {x | dist x.1.1 e0 = 1};let S2 : Set U := {x | dist x.1.1 (-e0) = 1};have hS1_cl : IsClosed S1 := isClosed_eq (hvalU.dist continuous_const) continuous_const;have hS2_cl : IsClosed S2 := isClosed_eq (hvalU.dist continuous_const) continuous_const;have hS12 : S1 ∪ S2 = Set.univ := by ext x;exact iff_true_intro x.1.2
  have hS2_norm : ∀ x ∈ S2,‖x.1.1 + e0‖ = 1 := λ x hx ↦ by
    simpa [S2,dist_eq_norm,sub_neg_eq_add] using hx
  have hS2_ne : ∀ x ∈ S2,x.1.1 + e0 ≠ -e0 := λ x _ heq ↦ x.2 (by
    rw [eq_sub_of_add_eq heq];module)
  let f₀ : U -> mzf k := λ x ↦ if x ∈ S1 then x.1.1 - e0 else -e0
  have hf₀_cont : Continuous f₀ := by
    rw [← continuousOn_univ,← hS12];refine ContinuousOn.union_of_isClosed ?_ ?_ hS1_cl hS2_cl
    . exact (hvalU.sub (continuous_const (y := e0))).continuousOn.congr λ x hx ↦ by simp [f₀,hx]
    . exact (continuousOn_const (c := -e0)).congr λ x hx ↦ by
        dsimp only [f₀]
        split_ifs with h1
        . rw [mzZ h1 hx,zero_sub]
        . rfl
  have hf₀_mem : ∀ x : U,f₀ x ∈ Metric.sphere (0 : mzf k) 1 := λ x ↦ by
    rw [mem_sphere_zero_iff_norm];dsimp only [f₀]
    split_ifs with h1
    . rw [← dist_eq_norm];exact h1
    . rw [norm_neg];exact he0
  let g₀ : SphereIn k -> mzf k := λ y ↦ y.1 + e0
  have hg₀_mem : ∀ y : SphereIn k,dist (g₀ y) e0 = 1 \/ dist (g₀ y) (-e0) = 1 := λ y ↦
    Or.inl (by simp [g₀,dist_eq_norm,mem_sphere_zero_iff_norm.mp y.2])
  have hg₀_ne : ∀ y : SphereIn k,g₀ y ≠ (-2 : ℝ) • e0 := λ y h ↦ by
    have hy : y.1 = (-3 : ℝ) • e0 := by rw [eq_sub_of_add_eq h];module
    have hn := mem_sphere_zero_iff_norm.mp y.2;rw [hy,norm_smul,Real.norm_eq_abs,he0,mul_one] at hn;norm_num at hn
  let H₀ : unitInterval × U -> mzf k := λ p ↦
    if p.2 ∈ S1 then p.2.1.1 else mz3 e0 p.1 (p.2.1.1 + e0) - e0
  have hH₀_cont : Continuous H₀ := by
    rw [← continuousOn_univ,← Set.univ_prod_univ,← hS12,Set.prod_union];refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hS1_cl) (isClosed_univ.prod hS2_cl)
    . exact (hvalU.comp continuous_snd).continuousOn.congr λ p hp ↦ by simp [H₀,hp.2]
    . exact ((mzg he0 (hvalU.add (continuous_const (y := e0))) hS2_norm hS2_ne).sub
        (continuousOn_const (c := e0))).congr λ p hp ↦ by
          dsimp only [H₀,Pi.sub_apply,Pi.add_apply];split_ifs with h1
          . rw [mzZ h1 hp.2,zero_add,mz00 he0,sub_self]
          . rfl
  have hH₀_mem : ∀ p : unitInterval × U,dist (H₀ p) e0 = 1 \/ dist (H₀ p) (-e0) = 1 := λ p ↦ by
    dsimp only [H₀];split_ifs with h1
    . exact Or.inl h1
    . have h2 : p.2 ∈ S2 := p.2.1.2.resolve_left h1;refine Or.inr ?_;rw [dist_eq_norm,sub_neg_eq_add,sub_add_cancel];exact mzi (hS2_norm p.2 h2) he0 (hS2_ne p.2 h2) p.1
  have hH₀_ne : ∀ p : unitInterval × U,H₀ p ≠ (-2 : ℝ) • e0 := λ p ↦ by
    dsimp only [H₀];split_ifs with h1
    . exact p.2.2
    . have h2 : p.2 ∈ S2 := p.2.1.2.resolve_left h1;intro heq
      exact mzt (hS2_norm p.2 h2) he0 (hS2_ne p.2 h2) p.1
        (by rw [eq_add_of_sub_eq heq];module)
  let toF : C(U,SphereIn k) := ⟨λ x ↦ ⟨f₀ x,hf₀_mem x⟩,hf₀_cont.subtype_mk _⟩
  let invF : C(SphereIn k,U) :=
    ⟨λ y ↦ ⟨⟨g₀ y,hg₀_mem y⟩,hg₀_ne y⟩,
      ((continuous_subtype_val.add continuous_const).subtype_mk _).subtype_mk _⟩
  have hright : toF.comp invF = ContinuousMap.id (SphereIn k) := by
    ext y i
    have hmem : (⟨⟨g₀ y,hg₀_mem y⟩,hg₀_ne y⟩ : U) ∈ S1 := by simp [S1,g₀,dist_eq_norm,mem_sphere_zero_iff_norm.mp y.2]
    simp [toF,invF,f₀,hmem,g₀]
  have hleftH : ContinuousMap.Homotopy (ContinuousMap.id U) (invF.comp toF) :=
    { toFun := λ p ↦ ⟨⟨H₀ p,hH₀_mem p⟩,hH₀_ne p⟩
      continuous_toFun := (hH₀_cont.subtype_mk _).subtype_mk _
      map_zero_left := λ x ↦ Subtype.ext (Subtype.ext (by
        dsimp only [H₀,ContinuousMap.id_apply]
        split_ifs with h1
        . rfl
        . rw [mzC (hS2_norm x (x.1.2.resolve_left h1)),add_sub_cancel_right]))
      map_one_left := λ x ↦ Subtype.ext (Subtype.ext (by
        dsimp only [H₀,ContinuousMap.comp_apply,ContinuousMap.coe_mk,toF,invF,g₀,f₀]
        split_ifs with h1
        . simp
        . rw [mzN he0,sub_self,neg_add_cancel])) }
  exact { toFun := toF,invFun := invF,left_inv := ⟨hleftH.symm⟩,
          right_inv := hright ▸ ⟨ContinuousMap.Homotopy.refl _⟩ }
def mz0G (k : ℕ) [NeZero k] :
    let e0 : mzf k := EuclideanSpace.single (0 : Fin k) 1
    ({x : WedgeSpheres k | x.1 ≠ (2 : ℝ) • e0} : Set (WedgeSpheres k)) ≃ₜ
      ({x : WedgeSpheres k | x.1 ≠ (-2 : ℝ) • e0} : Set (WedgeSpheres k)) := by
  intro e0
  have hmem : ∀ (x : WedgeSpheres k),dist (-x.1) e0 = 1 \/ dist (-x.1) (-e0) = 1 := λ x ↦ by
    rcases x.2 with h | h
    . right;rwa [dist_neg_neg]
    . left;rwa [← dist_neg_neg,neg_neg]
  refine {
    toFun := λ x ↦ ⟨⟨-x.1.1,hmem x.1⟩,λ h ↦ x.2 (by simpa using congr_arg Neg.neg h)⟩
    invFun := λ x ↦ ⟨⟨-x.1.1,hmem x.1⟩,λ h ↦ x.2 (by simpa using congr_arg Neg.neg h)⟩
    left_inv := λ x ↦ by ext : 2;simp
    right_inv := λ x ↦ by ext : 2;simp
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk _).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk _).subtype_mk _
  }
lemma mz0t (k : ℕ) [NeZero k] :
    let e0 : mzf k := EuclideanSpace.single (0 : Fin k) 1
    ContractibleSpace
      (({x : WedgeSpheres k | x.1 ≠ (-2 : ℝ) • e0} ∩
        {x : WedgeSpheres k | x.1 ≠ (2 : ℝ) • e0} : Set (WedgeSpheres k))) := by
  intro e0
  let UV := ({x : WedgeSpheres k | x.1 ≠ (-2 : ℝ) • e0} ∩
    {x : WedgeSpheres k | x.1 ≠ (2 : ℝ) • e0} : Set (WedgeSpheres k))
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hneg_e0 : ‖-e0‖ = 1 := by simp [he0]
  have hval : Continuous λ x : UV ↦ x.1.1 := continuous_subtype_val.comp continuous_subtype_val;let S1 : Set UV := {x | dist x.1.1 e0 = 1};let S2 : Set UV := {x | dist x.1.1 (-e0) = 1};have hS1_cl : IsClosed S1 := isClosed_eq (hval.dist continuous_const) continuous_const;have hS2_cl : IsClosed S2 := isClosed_eq (hval.dist continuous_const) continuous_const;have hS12 : S1 ∪ S2 = Set.univ := by ext x;exact iff_true_intro x.1.2
  have hS1_norm : ∀ x ∈ S1,‖x.1.1 - e0‖ = 1 := λ x hx ↦ by simpa [S1,dist_eq_norm] using hx
  have hS1_ne : ∀ x ∈ S1,x.1.1 - e0 ≠ -(-e0) := λ x _ heq ↦ x.2.2 (by
    rw [neg_neg] at heq;rw [eq_add_of_sub_eq heq];module)
  have hS2_norm : ∀ x ∈ S2,‖x.1.1 + e0‖ = 1 := λ x hx ↦ by
    simpa [S2,dist_eq_norm,sub_neg_eq_add] using hx
  have hS2_ne : ∀ x ∈ S2,x.1.1 + e0 ≠ -e0 := λ x _ heq ↦ x.2.1 (by
    rw [eq_sub_of_add_eq heq];module)
  let H₀ : unitInterval × UV -> mzf k := λ p ↦
    if p.2 ∈ S1 then mz3 (-e0) p.1 (p.2.1.1 - e0) + e0
    else mz3 e0 p.1 (p.2.1.1 + e0) - e0
  have hH₀_cont : Continuous H₀ := by
    rw [← continuousOn_univ,← Set.univ_prod_univ,← hS12,Set.prod_union];refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hS1_cl) (isClosed_univ.prod hS2_cl)
    . exact ((mzg hneg_e0 (hval.sub (continuous_const (y := e0))) hS1_norm hS1_ne).add
        (continuousOn_const (c := e0))).congr λ p hp ↦ by simp [H₀,hp.2]
    . exact ((mzg he0 (hval.add (continuous_const (y := e0))) hS2_norm hS2_ne).sub
        (continuousOn_const (c := e0))).congr λ p hp ↦ by
          dsimp only [H₀,Pi.sub_apply,Pi.add_apply];split_ifs with h1
          . rw [mzZ h1 hp.2,zero_sub,zero_add,
              mz00 hneg_e0,mz00 he0,neg_add_cancel,sub_self]
          . rfl
  have hH₀_mem : ∀ p : unitInterval × UV,dist (H₀ p) e0 = 1 \/ dist (H₀ p) (-e0) = 1 := λ p ↦ by
    dsimp only [H₀];split_ifs with h1
    . refine Or.inl ?_;rw [dist_eq_norm,add_sub_cancel_right];exact mzi (hS1_norm p.2 h1) hneg_e0 (hS1_ne p.2 h1) p.1
    . have h2 : p.2 ∈ S2 := p.2.1.2.resolve_left h1;refine Or.inr ?_;rw [dist_eq_norm,sub_neg_eq_add,sub_add_cancel];exact mzi (hS2_norm p.2 h2) he0 (hS2_ne p.2 h2) p.1
  have hH₀_uv : ∀ p : unitInterval × UV,H₀ p ≠ (-2 : ℝ) • e0 /\ H₀ p ≠ (2 : ℝ) • e0 := λ p ↦ by
    dsimp only [H₀];split_ifs with h1
    . have hnorm := mzi (hS1_norm p.2 h1) hneg_e0 (hS1_ne p.2 h1) p.1;have hne := mzt (hS1_norm p.2 h1) hneg_e0 (hS1_ne p.2 h1) p.1;rw [neg_neg] at hne;refine ⟨λ heq ↦ ?_,λ heq ↦ hne (by rw [eq_sub_of_add_eq heq];module)⟩
      have h3 : mz3 (-e0) p.1 (p.2.1.1 - e0) = (-3 : ℝ) • e0 := by rw [eq_sub_of_add_eq heq];module
      rw [h3,norm_smul,Real.norm_eq_abs,he0,mul_one] at hnorm;norm_num at hnorm
    . have h2 : p.2 ∈ S2 := p.2.1.2.resolve_left h1;have hnorm := mzi (hS2_norm p.2 h2) he0 (hS2_ne p.2 h2) p.1;have hne := mzt (hS2_norm p.2 h2) he0 (hS2_ne p.2 h2) p.1;refine ⟨λ heq ↦ hne (by rw [eq_add_of_sub_eq heq];module),λ heq ↦ ?_⟩
      have h3 : mz3 e0 p.1 (p.2.1.1 + e0) = (3 : ℝ) • e0 := by rw [eq_add_of_sub_eq heq];module
      rw [h3,norm_smul,Real.norm_eq_abs,he0,mul_one] at hnorm;norm_num at hnorm
  let zeroPt : UV := ⟨⟨0,Or.inl (by simp)⟩,
    ⟨λ h ↦ by have := congr_arg norm h;rw [norm_zero,norm_smul,Real.norm_eq_abs,he0] at this;norm_num at this,
     λ h ↦ by have := congr_arg norm h;rw [norm_zero,norm_smul,Real.norm_eq_abs,he0] at this;norm_num at this⟩⟩
  exact mzG zeroPt {
    toFun := λ p ↦ ⟨⟨H₀ p,hH₀_mem p⟩,hH₀_uv p⟩
    continuous_toFun := (hH₀_cont.subtype_mk _).subtype_mk _
    map_zero_left := λ x ↦ Subtype.ext (Subtype.ext (by
      dsimp only [H₀,ContinuousMap.id_apply]
      split_ifs with h1
      . rw [mzC (hS1_norm x h1),sub_add_cancel]
      . rw [mzC (hS2_norm x (x.1.2.resolve_left h1)),add_sub_cancel_right]))
    map_one_left := λ x ↦ Subtype.ext (Subtype.ext (by
      dsimp only [H₀,ContinuousMap.const_apply,zeroPt]
      split_ifs with h1
      . rw [mzN hneg_e0,neg_add_cancel]
      . rw [mzN he0,sub_self]))
  }
theorem wedgeSpheres_not_contractible_or_sphere (k : ℕ) [NeZero k] (hk : 2 <= k) :
    ¬ ContractibleSpace (WedgeSpheres k) ∧
    ∀ d : ℕ,IsEmpty (ContinuousMap.HomotopyEquiv (WedgeSpheres k) (SphereIn d)) := by
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single (0 : Fin k) 1;have he0 : ‖e0‖ = 1 := by simp [e0]
  let U : Set (WedgeSpheres k) := {x | x.1 ≠ (-2 : ℝ) • e0};let V : Set (WedgeSpheres k) := {x | x.1 ≠ (2 : ℝ) • e0};have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val;have hV_open : IsOpen V := isOpen_ne.preimage continuous_subtype_val
  have hUV : U ∪ V = Set.univ := by
    ext x;simp only [U,V,Set.mem_union,Set.mem_ofPred_eq,Set.mem_univ,iff_true];by_contra h;push Not at h;have heq : (-2 : ℝ) • e0 = (2 : ℝ) • e0 := h.1.symm.trans h.2
    have h4 : (4 : ℝ) • e0 = 0 := by have : (2 : ℝ) • e0 - (-2 : ℝ) • e0 = 0 := sub_eq_zero.mpr heq.symm;rw [← this];module
    have := congr_arg norm h4;rw [norm_smul,Real.norm_eq_abs,he0,norm_zero] at this;norm_num at this
  have : ContractibleSpace (U ∩ V : Set (WedgeSpheres k)) := mz0t k;let n : ℕ := k - 1;have hn : 1 <= n := by omega
  have hnk : k = n + 1 := by omega
  obtain ⟨g,hg_inj⟩ := mzP hU_open hV_open hUV n hn
  let heU := mz0u k;let heV := (mz0G k).toHomotopyEquiv.trans heU;have ⟨hfinS,hdimS⟩ := mz0p k n hn;rw [if_pos hnk] at hdimS;let leU := mz7 (mza heU n);let leV := mz7 (mza heV n);have hfinU : Module.Finite (ZMod 2) (mzw n U) := Module.Finite.equiv leU.symm;have hfinV : Module.Finite (ZMod 2) (mzw n V) := Module.Finite.equiv leV.symm;have hdimU : Module.finrank (ZMod 2) (mzw n U) = 1 := by rw [leU.finrank_eq,hdimS]
  have hdimV : Module.finrank (ZMod 2) (mzw n V) = 1 := by rw [leV.finrank_eq,hdimS]
  have ⟨hfinBp,hdimBp⟩ := mz0E (mzw n U) (mzw n V);rw [hdimU,hdimV] at hdimBp;constructor
  . intro hcontr
    have ⟨hfinW,hdimW⟩ := mzn
      (mz5 (WedgeSpheres k) (by omega : n ≠ 0))
    have hle := LinearMap.finrank_le_finrank_of_injective (f := g.hom) hg_inj;omega
  . intro d;refine ⟨λ he ↦ ?_⟩;have ⟨hfinD,hdimD⟩ := mz0p d n hn;let leW := mz7 (mza he n);have hfinW : Module.Finite (ZMod 2) (mzw n (WedgeSpheres k)) := Module.Finite.equiv leW.symm
    have hdimW : Module.finrank (ZMod 2) (mzw n (WedgeSpheres k)) <= 1 := by rw [leW.finrank_eq,hdimD];split_ifs <;> omega
    have hle := LinearMap.finrank_le_finrank_of_injective (f := g.hom) hg_inj;omega
end WedgeSpheresProof
end OMA.Arxiv2009.MV

namespace OMA.Arxiv2009.Top
open OMA.S_arxiv_2009_11077
open scoped BigOperators unitInterval Classical ContinuousMap
open Finset
abbrev cSV := @continuous_subtype_val
abbrev cC := @continuous_const
abbrev cA := @continuous_apply
abbrev cF := @continuous_fst
abbrev cS := @continuous_snd
abbrev cDR := @continuousOn_iff_continuous_domRestrict
abbrev mSZ := @mem_sphere_zero_iff_norm
abbrev SG (n : ℕ) := SimpleGraph (Fin n)
abbrev FS (n : ℕ) := Finset (Fin n)
abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sp := SphereIn
abbrev tzu := ContractibleSpace
abbrev cSM := @Continuous.subtype_mk
abbrev cPi := @continuous_pi
abbrev cId := @continuous_id
abbrev iCL := @isClosed_le
abbrev iCE := @isClosed_eq
abbrev tz8 := @Subtype.ext
abbrev tNd := @tendsto_of_tendsto_of_tendsto_of_le_of_le
abbrev WedgeSpheres (k : ℕ) [NeZero k] : Type :=
  let e0 : ES k := EuclideanSpace.single (0 : Fin k) 1
  {x : ES k // dist x e0 = 1 \/ dist x (-e0) = 1}
abbrev IR {n : ℕ} (G : SG n) (U : FS n) : Type :=
  IndependenceRealization G (U : Set (Fin n))
def tz2 {n : ℕ} (G : SG n) (U : FS n) (v : Fin n) (hv : v ∈ U) :
    IR G U :=
  ⟨λ i => if i = v then 1 else 0,by
    refine ⟨λ i => by dsimp only;split_ifs <;> norm_num,by simp,λ i hi => ?_,λ i j hadj => ?_⟩
    . dsimp only;rw [if_neg (λ h => hi (by simpa [h] using hv))]
    . dsimp only
      by_cases hi : i = v
      . subst hi;exact Or.inr (if_neg (G.ne_of_adj hadj).symm)
      . exact Or.inl (if_neg hi)⟩
lemma tzx {n : ℕ} (G : SG n) : IsEmpty (IR G ∅) := by refine ⟨λ p => ?_⟩;have h0 : ∑ i : Fin n,p.1 i = 0 := sum_eq_zero λ i _ => p.2.2.2.1 i (by simp);linarith [p.2.2.1]
lemma sphereIn_zero_isEmpty : IsEmpty (Sp 0) := by refine ⟨λ x => ?_⟩;have h0 : x.1 = 0 := Subsingleton.elim _ _;have h1 : dist x.1 0 = 1 := x.2;rw [h0,dist_self] at h1;norm_num at h1
def ir_empty_homotopyEquiv {n : ℕ} (G : SG n) :
    ContinuousMap.HomotopyEquiv (IR G ∅) (Sp 0) :=
  letI := tzx G
  letI := sphereIn_zero_isEmpty
  { toFun := ⟨isEmptyElim,continuous_of_discreteTopology⟩
    invFun := ⟨isEmptyElim,continuous_of_discreteTopology⟩
    left_inv := ⟨{ toFun := λ p => isEmptyElim p.2
                   continuous_toFun := continuous_of_discreteTopology
                   map_zero_left := λ x => isEmptyElim x
                   map_one_left := λ x => isEmptyElim x }⟩
    right_inv := ⟨{ toFun := λ p => isEmptyElim p.2
                    continuous_toFun := continuous_of_discreteTopology
                    map_zero_left := λ x => isEmptyElim x
                    map_one_left := λ x => isEmptyElim x }⟩ }
lemma tz7 {n : ℕ} (G : SG n) (U : FS n)
    (v : Fin n) (hv : v ∈ U) (hiso : ∀ u ∈ U,¬ G.Adj v u) :
    tzu (IR G U) := by
  let x₀ : IR G U := tz2 G U v hv
  let H : ContinuousMap.Homotopy (ContinuousMap.id (IR G U)) (ContinuousMap.const (IR G U) x₀) :=
    { toFun := λ ⟨t,p⟩ =>
        ⟨λ i => (1 - (t : ℝ)) * p.1 i + (t : ℝ) * x₀.1 i,by
          have ht0 : 0 <= (t : ℝ) := t.2.1;have ht1 : (t : ℝ) <= 1 := t.2.2
          refine ⟨λ i => by
            have := p.2.1 i;have := x₀.2.1 i;nlinarith,?_,λ i hi => ?_,λ i j hadj => ?_⟩
          . rw [Finset.sum_add_distrib,← mul_sum,← mul_sum,p.2.2.1,x₀.2.2.1];ring
          . dsimp only;rw [p.2.2.2.1 i hi,x₀.2.2.2.1 i hi];ring
          . dsimp only;have hpi := p.2.2.2.2 i j hadj
            by_cases hiv : i = v
            . subst hiv;have hjnot : j ∉ (U : Set (Fin n)) := λ hj => hiso j (by simpa using hj) hadj;exact Or.inr (by rw [p.2.2.2.1 j hjnot,x₀.2.2.2.1 j hjnot];ring)
            . by_cases hjv : j = v
              . subst hjv;have hinot : i ∉ (U : Set (Fin n)) := λ hi => hiso i (by simpa using hi) hadj.symm;exact Or.inl (by rw [p.2.2.2.1 i hinot,x₀.2.2.2.1 i hinot];ring)
              . rcases hpi with hi0 | hj0
                . exact Or.inl (by simp [x₀,tz2,hiv,hi0])
                . exact Or.inr (by simp [x₀,tz2,hjv,hj0])⟩
      continuous_toFun := by
        refine cSM (cPi λ i => ?_) _
        have ht : Continuous (λ q : I × IR G U => (q.1 : ℝ)) :=
          cSV.comp cF
        have hp : Continuous (λ q : I × IR G U => q.2.1 i) :=
          (cA i).comp (cSV.comp cS)
        fun_prop
      map_zero_left := λ p => tz8 (funext λ i => by simp)
      map_one_left := λ p => tz8 (funext λ i => by simp) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x₀,⟨H⟩⟩
lemma ir_contractible_of_indep {n : ℕ} (G : SG n) (U : FS n)
    (hU : U.Nonempty) (hind : G.IsIndepSet (U : Set (Fin n))) :
    tzu (IR G U) := by
  obtain ⟨v,hv⟩ := hU
  exact tz7 G U v hv λ u hu hadj =>
    hind hv hu (G.ne_of_adj hadj) hadj
def tzc {n : ℕ} (G : SG n) (U W : FS n)
    (q : IR G U × I) : IR G U × I :=
  let p := q.1;let t : ℝ := q.2;let w : ℝ := ∑ i ∈ W,p.1 i;let lam : ℝ := min (2 / (2 - t)) (1 / max w (1 / 2));let t' : ℝ := max 0 (2 - (2 - t) / max w (1 / 2));have hw0 : 0 <= w := sum_nonneg λ i _ => p.2.1 i
  have hw1 : w <= 1 := by
    calc w = ∑ i ∈ W,p.1 i := rfl
      _ <= ∑ i : Fin n,p.1 i := Finset.sum_le_univ_sum_of_nonneg p.2.1
      _ = 1 := p.2.2.1
  have ht0 : 0 <= t := q.2.2.1;have ht1 : t <= 1 := q.2.2.2;have h2t : 1 <= 2 - t := by linarith
  have hmw : 1 / 2 <= max w (1 / 2) := le_max_right _ _;have hmw_pos : 0 < max w (1 / 2) := by linarith
  have hlam0 : 0 <= lam := le_min (by positivity) (by positivity);have ht'0 : 0 <= t' := le_max_left _ _
  have ht'1 : t' <= 1 := max_le (by norm_num) (by
    have hmw1 : max w (1 / 2) <= 1 := max_le hw1 (by norm_num);have hdiv : 1 <= (2 - t) / max w (1 / 2) := (one_le_div hmw_pos).mpr (by linarith)
    linarith)
  let p' : Fin n -> ℝ := λ i =>
    if i ∈ W then lam * p.1 i
    else if 2 * w <= 2 - t then ((2 - t - 2 * w) / ((2 - t) * (1 - w))) * p.1 i else 0
  have hp' : (∀ i,0 <= p' i) /\ (∑ i,p' i) = 1 ∧
      (∀ i,i ∉ (U : Set (Fin n)) -> p' i = 0) ∧
      (∀ i j,G.Adj i j -> p' i = 0 \/ p' j = 0) := by
    refine ⟨λ i => ?_,?_,λ i hi => ?_,λ i j hadj => ?_⟩
    . dsimp only [p']
      split_ifs with hW hle
      . exact mul_nonneg hlam0 (p.2.1 i)
      . exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) (p.2.1 i)
      . exact le_rfl
    . rw [← Finset.sum_add_sum_compl W]
      have h1 : ∑ i ∈ W,p' i = lam * w := by
        calc ∑ i ∈ W,p' i = ∑ i ∈ W,lam * p.1 i := sum_congr rfl λ i hi => by simp [p',hi]
          _ = lam * ∑ i ∈ W,p.1 i := (mul_sum _ _ _).symm
      have hcomp_sum : ∑ i ∈ Wᶜ,p.1 i = 1 - w := by have h := Finset.sum_add_sum_compl W p.1;rw [p.2.2.1] at h;linarith
      rw [h1]
      by_cases hle : 2 * w <= 2 - t
      . have hlam_eq : lam = 2 / (2 - t) := by
          apply min_eq_left;rw [div_le_div_iff₀ (by linarith) hmw_pos];have : max w (1 / 2) <= (2 - t) / 2 := max_le (by linarith) (by linarith);linarith
        rw [hlam_eq]
        have h2 : ∑ i ∈ Wᶜ,p' i =
            ((2 - t - 2 * w) / ((2 - t) * (1 - w))) * (1 - w) := by
          calc ∑ i ∈ Wᶜ,p' i
              = ∑ i ∈ Wᶜ,((2 - t - 2 * w) / ((2 - t) * (1 - w))) * p.1 i :=
                sum_congr rfl λ i hi => by
                  simp [p',Finset.mem_compl.mp hi,hle]
            _ = ((2 - t - 2 * w) / ((2 - t) * (1 - w))) * ∑ i ∈ Wᶜ,p.1 i :=
                (mul_sum _ _ _).symm
            _ = _ := by rw [hcomp_sum]
        rw [h2]
        by_cases hw_eq : w = 1
        . have ht_eq : t = 0 := by linarith
          rw [hw_eq,ht_eq];norm_num
        . have h1w : 1 - w ≠ 0 := by intro h;exact hw_eq (by linarith)
          have h2t0 : 2 - t ≠ 0 := by linarith
          field_simp [h1w,h2t0]
          ring
      . push Not at hle
        have hw_gt : 1 / 2 < w := by linarith
        have hmw_eq : max w (1 / 2) = w := max_eq_left (by linarith)
        have hlam_eq : lam = 1 / w := by rw [show lam = min (2 / (2 - t)) (1 / max w (1 / 2)) from rfl,hmw_eq];apply min_eq_right;rw [div_le_div_iff₀ (by linarith) (by linarith)];linarith
        have h2 : ∑ i ∈ Wᶜ,p' i = 0 :=
          sum_eq_zero λ i hi => by simp [p',Finset.mem_compl.mp hi,not_le.mpr hle]
        rw [hlam_eq,h2,add_zero,one_div_mul_cancel (by linarith)]
    . dsimp only [p'];rw [p.2.2.2.1 i hi];split_ifs <;> ring
    . rcases p.2.2.2.2 i j hadj with hi0 | hj0
      . exact Or.inl (by dsimp only [p'];rw [hi0];split_ifs <;> ring)
      . exact Or.inr (by dsimp only [p'];rw [hj0];split_ifs <;> ring)
  (⟨p',hp'⟩,⟨t',⟨ht'0,ht'1⟩⟩)
lemma tzB {n : ℕ} (G : SG n) (U W : FS n) :
    Continuous (tzc G U W) := by
  have hw_cont : Continuous (λ q : IR G U × I => ∑ i ∈ W,q.1.1 i) :=
    continuous_finsetSum W λ i _ => (cA i).comp (cSV.comp cF)
  have ht_cont : Continuous (λ q : IR G U × I => (q.2 : ℝ)) :=
    cSV.comp cS
  have h2t_ne : ∀ q : IR G U × I,2 - (q.2 : ℝ) ≠ 0 := λ q => by have := q.2.2.2;linarith
  have hmw_ne : ∀ q : IR G U × I,max (∑ i ∈ W,q.1.1 i) (1 / 2) ≠ 0 := λ q => by
    have : (1 / 2 : ℝ) <= max (∑ i ∈ W,q.1.1 i) (1 / 2) := le_max_right _ _;linarith
  refine Continuous.prodMk ?_ ?_
  . refine cSM (cPi λ i => ?_) _
    by_cases hiW : i ∈ W
    . simp only [if_pos hiW];refine Continuous.mul ?_ ((cA i).comp (cSV.comp cF));refine Continuous.min ?_ ?_
      . exact cC.div (cC.sub ht_cont) h2t_ne
      . exact cC.div (hw_cont.max cC) hmw_ne
    . simp only [if_neg hiW];rw [continuous_iff_continuousAt];intro q₀;let w : IR G U × I -> ℝ := λ q => ∑ j ∈ W,q.1.1 j;let t : IR G U × I -> ℝ := λ q => (q.2 : ℝ)
      let f : IR G U × I -> ℝ := λ q =>
        if 2 * w q <= 2 - t q then ((2 - t q - 2 * w q) / ((2 - t q) * (1 - w q))) * q.1.1 i else 0
      change ContinuousAt f q₀
      by_cases hw0 : w q₀ < 1
      ·
        have hev : f =ᶠ[nhds q₀] λ q =>
            max 0 ((2 - t q - 2 * w q) / ((2 - t q) * (1 - w q))) * q.1.1 i := by
          filter_upwards [hw_cont.continuousAt.eventually (gt_mem_nhds hw0)] with q hq
          dsimp only [f];have hden : 0 < (2 - t q) * (1 - w q) := mul_pos (by have := q.2.2.2;linarith) (by linarith)
          by_cases hle : 2 * w q <= 2 - t q
          . rw [if_pos hle,max_eq_right (div_nonneg (by linarith) hden.le)]
          . push Not at hle
            rw [if_neg (not_le.mpr hle),max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le),
                zero_mul]
        refine ContinuousAt.congr ?_ hev.symm
        have hden_ne : (2 - t q₀) * (1 - w q₀) ≠ 0 :=
          mul_ne_zero (h2t_ne q₀) (by linarith)
        have hnum : ContinuousAt (λ q => 2 - t q - 2 * w q) q₀ :=
          ((cC.sub ht_cont).sub (cC.mul hw_cont)).continuousAt
        have hden : ContinuousAt (λ q => (2 - t q) * (1 - w q)) q₀ :=
          ((cC.sub ht_cont).mul (cC.sub hw_cont)).continuousAt
        have hpi : ContinuousAt (λ q : IR G U × I => q.1.1 i) q₀ :=
          ((cA i).comp (cSV.comp cF)).continuousAt
        exact ((continuousAt_const.max (hnum.div hden hden_ne)).mul hpi)
      ·
        have hw1 : w q₀ = 1 := le_antisymm
          (by calc w q₀ <= ∑ j : Fin n,q₀.1.1 j := Finset.sum_le_univ_sum_of_nonneg q₀.1.2.1
                _ = 1 := q₀.1.2.2.1)
          (not_lt.mp hw0)
        have hpi0 : q₀.1.1 i = 0 := by
          have hcomp : ∑ j ∈ Wᶜ,q₀.1.1 j = 0 := by have h := Finset.sum_add_sum_compl W q₀.1.1;rw [q₀.1.2.2.1] at h;change w q₀ + _ = 1 at h;linarith
          exact sum_eq_zero_iff_of_nonneg (λ j _ => q₀.1.2.1 j) |>.mp hcomp i
            (Finset.mem_compl.mpr hiW)
        have hf0 : f q₀ = 0 := by dsimp only [f];rw [hpi0];split_ifs <;> ring
        have hbound : ∀ q : IR G U × I,0 <= f q /\ f q <= 2 * q.1.1 i := by
          intro q;dsimp only [f];have hpi_nn : 0 <= q.1.1 i := q.1.2.1 i;have h2t_ge : 1 <= 2 - t q := by have := q.2.2.2;linarith
          have ht_nn : 0 <= t q := q.2.2.1
          have hw_le : w q <= 1 := by
            calc w q <= ∑ j : Fin n,q.1.1 j := Finset.sum_le_univ_sum_of_nonneg q.1.2.1
              _ = 1 := q.1.2.2.1
          split_ifs with hle
          . constructor
            . exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) hpi_nn
            . by_cases hwq1 : w q = 1
              . have : q.1.1 i = 0 := by
                  have hcomp : ∑ j ∈ Wᶜ,q.1.1 j = 0 := by have h := Finset.sum_add_sum_compl W q.1.1;rw [q.1.2.2.1] at h;change w q + _ = 1 at h;linarith
                  exact sum_eq_zero_iff_of_nonneg (λ j _ => q.1.2.1 j) |>.mp hcomp i
                    (Finset.mem_compl.mpr hiW)
                rw [this];norm_num
              . have h1w_pos : 0 < 1 - w q := sub_pos.mpr (lt_of_le_of_ne hw_le hwq1)
                have hfrac : (2 - t q - 2 * w q) / ((2 - t q) * (1 - w q)) <= 2 := by rw [div_le_iff₀ (mul_pos (by linarith) h1w_pos)];nlinarith
                nlinarith
          . exact ⟨le_rfl,by linarith⟩
        rw [ContinuousAt,hf0]
        have h2p : Filter.Tendsto (λ q : IR G U × I => 2 * q.1.1 i) (nhds q₀) (nhds 0) := by
          have hpi : ContinuousAt (λ q : IR G U × I => q.1.1 i) q₀ :=
            ((cA i).comp (cSV.comp cF)).continuousAt
          have hm : ContinuousAt (λ q : IR G U × I => (2 : ℝ) * q.1.1 i) q₀ :=
            continuousAt_const.mul hpi
          simpa [hpi0] using hm.tendsto
        exact tNd tendsto_const_nhds h2p
          (λ q => (hbound q).1) (λ q => (hbound q).2)
  . refine cSM ?_ _
    exact cC.max (cC.sub ((cC.sub ht_cont).div
      (hw_cont.max cC) hmw_ne))
lemma tzp {n : ℕ} (G : SG n) (U W : FS n)
    (q : IR G U × I) :
    (tzc G U W q).2 = 0 \/ ∀ i,i ∉ W -> (tzc G U W q).1.1 i = 0 := by
  by_cases hle : 2 * (∑ i ∈ W,q.1.1 i) <= 2 - (q.2 : ℝ)
  . left;apply tz8;change max 0 (2 - (2 - (q.2 : ℝ)) / max (∑ i ∈ W,q.1.1 i) (1 / 2)) = 0;apply max_eq_left;have hmw : 0 < max (∑ i ∈ W,q.1.1 i) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h2 : 2 * max (∑ i ∈ W,q.1.1 i) (1 / 2) <= 2 - (q.2 : ℝ) := by
      have := q.2.2.2
      have : max (∑ i ∈ W,q.1.1 i) (1 / 2) <= (2 - (q.2 : ℝ)) / 2 :=
        max_le (by linarith) (by linarith)
      linarith
    have hdiv : 2 <= (2 - (q.2 : ℝ)) / max (∑ i ∈ W,q.1.1 i) (1 / 2) :=
      (le_div_iff₀ hmw).mpr (by linarith)
    linarith
  . right;intro i hi;simp [tzc,hi,hle]
lemma tzo {n : ℕ} (G : SG n) (U W : FS n)
    (p : IR G U) :
    tzc G U W (p,0) = (p,0) := by
  have hw1 : ∑ i ∈ W,p.1 i <= 1 := by
    calc ∑ i ∈ W,p.1 i <= ∑ i : Fin n,p.1 i := Finset.sum_le_univ_sum_of_nonneg p.2.1
      _ = 1 := p.2.2.1
  have hle : 2 * ∑ i ∈ W,p.1 i <= 2 - (0 : ℝ) := by linarith
  have hmw : max (∑ i ∈ W,p.1 i) (1 / 2) <= 1 := max_le hw1 (by norm_num);have hmw_pos : 0 < max (∑ i ∈ W,p.1 i) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _);ext i
  . dsimp only [tzc]
    change (if i ∈ W then min (2 / (2 - (0 : ℝ))) (1 / max (∑ j ∈ W,p.1 j) (1 / 2)) * p.1 i
      else if 2 * ∑ j ∈ W,p.1 j <= 2 - (0 : ℝ) then
        (2 - (0 : ℝ) - 2 * ∑ j ∈ W,p.1 j) / ((2 - (0 : ℝ)) * (1 - ∑ j ∈ W,p.1 j)) * p.1 i
      else 0) = p.1 i
    split_ifs with hiW
    . have hmin : min (2 / (2 - (0 : ℝ))) (1 / max (∑ j ∈ W,p.1 j) (1 / 2)) = 1 := by
        rw [sub_zero,div_self (by norm_num)];exact min_eq_left ((one_le_div hmw_pos).mpr hmw)
      rw [hmin,one_mul]
    . by_cases hw_eq : ∑ j ∈ W,p.1 j = 1
      . have hpi0 : p.1 i = 0 := by
          have hcomp : ∑ j ∈ Wᶜ,p.1 j = 0 := by have h := Finset.sum_add_sum_compl W p.1;rw [p.2.2.1,hw_eq] at h;linarith
          exact sum_eq_zero_iff_of_nonneg (λ j _ => p.2.1 j) |>.mp hcomp i
            (Finset.mem_compl.mpr hiW)
        rw [hpi0,mul_zero]
      . have h1w : 1 - ∑ j ∈ W,p.1 j ≠ 0 := by intro h;exact hw_eq (by linarith)
        have hfrac : (2 - (0 : ℝ) - 2 * ∑ j ∈ W,p.1 j) /
            ((2 - (0 : ℝ)) * (1 - ∑ j ∈ W,p.1 j)) = 1 := by
          field_simp [h1w];ring
        rw [hfrac,one_mul]
  . change max 0 (2 - (2 - (0 : ℝ)) / max (∑ j ∈ W,p.1 j) (1 / 2)) = 0;apply max_eq_left
    have : 2 <= (2 - (0 : ℝ)) / max (∑ j ∈ W,p.1 j) (1 / 2) :=
      (le_div_iff₀ hmw_pos).mpr (by linarith)
    linarith
lemma tzk {n : ℕ} (G : SG n) (U W : FS n)
    (p : IR G U) (hp : ∀ i,i ∉ W -> p.1 i = 0) (t : I) :
    tzc G U W (p,t) = (p,t) := by
  have hw1 : ∑ i ∈ W,p.1 i = 1 := by have h := Finset.sum_add_sum_compl W p.1;have h0 : ∑ i ∈ Wᶜ,p.1 i = 0 := sum_eq_zero λ i hi => hp i (Finset.mem_compl.mp hi);rw [h0,add_zero,p.2.2.1] at h;exact h
  have ht0 : 0 <= (t : ℝ) := t.2.1;have ht1 : (t : ℝ) <= 1 := t.2.2;have hmw : max (∑ i ∈ W,p.1 i) (1 / 2) = 1 := by rw [hw1];norm_num
  ext i
  . dsimp only [tzc]
    split_ifs with hiW
    . rw [hmw,div_one];have hmin : min (2 / (2 - (t : ℝ))) 1 = 1 := min_eq_right ((one_le_div (by linarith)).mpr (by linarith));rw [hmin,one_mul]
    . rw [hp i hiW,mul_zero]
    . exact (hp i hiW).symm
  . change max 0 (2 - (2 - (t : ℝ)) / max (∑ j ∈ W,p.1 j) (1 / 2)) = (t : ℝ);rw [hmw,div_one];have : 2 - (2 - (t : ℝ)) = (t : ℝ) := by ring
    rw [this,max_eq_right ht0]
lemma tzf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X -> Y} {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) (hcov : s ∪ t = Set.univ)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : Continuous f := by
  rw [← continuousOn_univ,← hcov];exact hfs.union_of_isClosed hft hs ht
lemma tzC {n : ℕ} (G : SG n) (U : FS n) :
    IsCompact (Set.univ : Set (IR G U)) := by
  have hsub : IsCompact {p : Fin n -> ℝ | (∀ i,0 <= p i) /\ (∑ i,p i) = 1 ∧
      (∀ i,i ∉ (U : Set (Fin n)) -> p i = 0) /\ ∀ i j,G.Adj i j -> p i = 0 \/ p j = 0} := by
    have hbox : IsCompact (Set.pi Set.univ λ _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi λ _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    . have h1 : IsClosed {p : Fin n -> ℝ | ∀ i,0 <= p i} := by
        rw [show {p : Fin n -> ℝ | ∀ i,0 <= p i} = ⋂ i,{p : Fin n -> ℝ | 0 <= p i} by ext;simp]
        exact isClosed_iInter λ i => iCL cC (cA i)
      have h2 : IsClosed {p : Fin n -> ℝ | ∑ i,p i = 1} :=
        iCE (continuous_finsetSum univ λ i _ => cA i) cC
      have h3 : IsClosed {p : Fin n -> ℝ | ∀ i,i ∉ (U : Set (Fin n)) -> p i = 0} := by
        rw [show {p : Fin n -> ℝ | ∀ i,i ∉ (U : Set (Fin n)) -> p i = 0} =
          ⋂ i,⋂ (_ : i ∉ (U : Set (Fin n))),{p : Fin n -> ℝ | p i = 0} by ext;simp]
        exact isClosed_iInter λ i => isClosed_iInter λ _ => iCE (cA i) cC
      have h4 : IsClosed {p : Fin n -> ℝ | ∀ i j,G.Adj i j -> p i = 0 \/ p j = 0} := by
        rw [show {p : Fin n -> ℝ | ∀ i j,G.Adj i j -> p i = 0 \/ p j = 0} =
          ⋂ i,⋂ j,⋂ (_ : G.Adj i j),({p : Fin n -> ℝ | p i = 0} ∪ {p : Fin n -> ℝ | p j = 0}) by ext;simp]
        exact isClosed_iInter λ i => isClosed_iInter λ j => isClosed_iInter λ _ =>
          (iCE (cA i) cC).union
            (iCE (cA j) cC)
      exact h1.inter (h2.inter (h3.inter h4))
    . intro p hp i _;refine ⟨hp.1 i,?_⟩
      calc p i <= ∑ j : Fin n,p j := single_le_sum (λ j _ => hp.1 j) (mem_univ i)
        _ = 1 := hp.2.1
  have : CompactSpace (IR G U) := isCompact_iff_compactSpace.mp hsub;exact isCompact_univ
def tz1 {n : ℕ} (G : SG n) {W U : FS n} (hWU : W ⊆ U) :
    C(IR G W,IR G U) :=
  ⟨λ p => ⟨p.1,p.2.1,p.2.2.1,λ i hi => p.2.2.2.1 i λ hiW => hi (hWU hiW),p.2.2.2.2⟩,
   cSV.subtype_mk _⟩
def pTL {n : ℕ} (G : SG n) (U : FS n) (v : Fin n)
    (p : IR G U) (hcone : ∀ u,G.Adj v u -> p.1 u = 0) (hlt : p.1 v < 1) :
    IR G (U.filter λ u => u ≠ v /\ ¬ G.Adj v u) :=
  let s := p.1 v;have h1s : 0 < 1 - s := by linarith
  ⟨λ i => if i = v then 0 else p.1 i / (1 - s),by
    refine ⟨λ i => by dsimp only;split_ifs;exact le_rfl;exact div_nonneg (p.2.1 i) h1s.le,
      ?_,λ i hi => ?_,λ i j hadj => ?_⟩
    . have hsum : ∑ i : Fin n,(if i = v then (0 : ℝ) else p.1 i) = 1 - s := by
        have h := add_sum_erase univ p.1 (mem_univ v);rw [p.2.2.1] at h
        have h2 : ∑ i : Fin n,(if i = v then (0 : ℝ) else p.1 i) =
            ∑ i ∈ univ.erase v,p.1 i := by
          rw [← add_sum_erase _ _ (mem_univ v),if_pos rfl,zero_add];exact sum_congr rfl λ i hi => if_neg (mem_erase.mp hi).1
        rw [h2];linarith
      calc ∑ i : Fin n,(if i = v then 0 else p.1 i / (1 - s))
          = (∑ i : Fin n,(if i = v then 0 else p.1 i)) / (1 - s) := by rw [sum_div];refine sum_congr rfl λ i _ => ?_;split_ifs <;> simp
        _ = (1 - s) / (1 - s) := by rw [hsum]
        _ = 1 := div_self h1s.ne'
    . dsimp only
      by_cases hiv : i = v
      . rw [if_pos hiv]
      . rw [if_neg hiv]
        have : i ∉ (U : Set (Fin n)) \/ G.Adj v i := by
          by_contra h
          push Not at h
          exact hi (by simpa [hiv,h.2] using h.1)
        rcases this with hiU | hadj
        . rw [p.2.2.2.1 i hiU,zero_div]
        . rw [hcone i hadj,zero_div]
    . dsimp only;rcases p.2.2.2.2 i j hadj with hi0 | hj0
      . left;split_ifs;rfl;rw [hi0,zero_div]
      . right;split_ifs;rfl;rw [hj0,zero_div]⟩
def cCb {n : ℕ} (G : SG n) (U : FS n) (v : Fin n) (hv : v ∈ U)
    (s : ℝ) (hs0 : 0 <= s) (hs1 : s <= 1)
    (q : IR G (U.filter λ u => u ≠ v /\ ¬ G.Adj v u)) : IR G U :=
  ⟨λ i => if i = v then s else (1 - s) * q.1 i,by
    have hqv : q.1 v = 0 := q.2.2.2.1 v (by simp)
    refine ⟨λ i => by dsimp only;split_ifs;exact hs0;exact mul_nonneg (by linarith) (q.2.1 i),
      ?_,λ i hi => ?_,λ i j hadj => ?_⟩
    . have hqsum : ∑ i ∈ univ.erase v,q.1 i = 1 := by
        have h := add_sum_erase univ q.1 (mem_univ v);rw [hqv,zero_add,q.2.2.1] at h;exact h
      rw [← add_sum_erase _ _ (mem_univ v),if_pos rfl]
      have hrest : ∑ i ∈ univ.erase v,(if i = v then s else (1 - s) * q.1 i) =
          (1 - s) * ∑ i ∈ univ.erase v,q.1 i := by
        rw [mul_sum];refine sum_congr rfl λ i hi => ?_;rw [if_neg (mem_erase.mp hi).1]
      rw [hrest,hqsum];ring
    . dsimp only;have hiv : i ≠ v := λ h => hi (by simpa [h] using hv);rw [if_neg hiv,q.2.2.2.1 i (λ h => hi (by simpa using (mem_filter.mp h).1)),mul_zero]
    . dsimp only
      by_cases hiv : i = v
      . subst hiv
        right;rw [if_neg (G.ne_of_adj hadj).symm]
        rw [q.2.2.2.1 j (by simp [hadj]),mul_zero]
      . by_cases hjv : j = v
        . subst hjv
          left;rw [if_neg hiv]
          rw [q.2.2.2.1 i (by simp [hadj.symm]),mul_zero]
        . rcases q.2.2.2.2 i j hadj with hi0 | hj0
          . left;rw [if_neg hiv,hi0,mul_zero]
          . right;rw [if_neg hjv,hj0,mul_zero]⟩
theorem homotopyEquiv_delV_of_contractible_linkV {n : ℕ} (G : SG n)
    (U : FS n) (v : Fin n) (hv : v ∈ U)
    (hL : tzu (IR G (U.filter λ u => u ≠ v /\ ¬ G.Adj v u))) :
    Nonempty (IR G U ≃ₕ IR G (U.erase v)) := by
  classical
  let A := U.erase v;let L := U.filter λ u => u ≠ v /\ ¬ G.Adj v u
  have hLA : L ⊆ A := λ u hu => by
    obtain ⟨huU,huv,_⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨huv,huU⟩
  have hAU : A ⊆ U := erase_subset v U
  obtain ⟨q₀,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic (IR G L)).mp hL
  let Φfun : IR G A × I -> IR G A := λ q =>
    let r := tzc G A L q
    if h : ∀ i,i ∉ L -> r.1.1 i = 0 then
      tz1 G hLA (H (r.2,⟨r.1.1,r.1.2.1,r.1.2.2.1,λ i hi => h i (by simpa using hi),r.1.2.2.2.2⟩))
    else r.1
  have hΦ_cont : Continuous Φfun := by
    let S₁ : Set (IR G A × I) := {q | (tzc G A L q).2 = 0};let S₂ : Set (IR G A × I) := {q | ∀ i,i ∉ L -> (tzc G A L q).1.1 i = 0};have hS₁ : IsClosed S₁ := iCE (cS.comp (tzB G A L)) cC
    have hS₂ : IsClosed S₂ := by
      rw [show S₂ = ⋂ i,⋂ (_ : i ∉ L),{q : IR G A × I | (tzc G A L q).1.1 i = 0} by ext;simp [S₂]]
      exact isClosed_iInter λ i => isClosed_iInter λ _ =>
        iCE ((cA i).comp (cSV.comp (cF.comp (tzB G A L)))) cC
    have hcov : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall λ q => tzp G A L q;refine tzf hS₁ hS₂ hcov ?_ ?_
    ·
      have heq : Set.EqOn Φfun (λ q => (tzc G A L q).1) S₁ := by
        intro q hq;dsimp only [Φfun]
        split_ifs with h
        . have ht0 : (tzc G A L q).2 = 0 := hq;rw [ht0,H.apply_zero];rfl
        . rfl
      exact ((cF.comp (tzB G A L)).continuousOn).congr heq
    ·
      let g₂ : S₂ -> IR G A := λ q =>
        tz1 G hLA (H ((tzc G A L q.1).2,
          ⟨(tzc G A L q.1).1.1,(tzc G A L q.1).1.2.1,
           (tzc G A L q.1).1.2.2.1,λ i hi => q.2 i (by simpa using hi),
           (tzc G A L q.1).1.2.2.2.2⟩))
      have hg₂ : Continuous g₂ := by
        refine (tz1 G hLA).continuous.comp (H.continuous.comp (Continuous.prodMk ?_ ?_))
        . exact cS.comp ((tzB G A L).comp cSV)
        . exact cSM
            (cSV.comp (cF.comp ((tzB G A L).comp cSV))) _
      rw [cDR]
      exact hg₂.congr λ q => by
        change g₂ q = Φfun q.1;dsimp only [Φfun,g₂];have hq2 : ∀ i,i ∉ L -> (tzc G A L q.1).1.1 i = 0 := q.2;rw [dif_pos hq2]
  have hΦ_zero : ∀ a : IR G A,Φfun (a,0) = a := by
    intro a;dsimp only [Φfun];rw [tzo]
    split_ifs with h
    . change tz1 G hLA (H (0,_)) = a;rw [H.apply_zero];rfl
    . rfl
  have hΦ_link : ∀ (l : IR G L) (t : I),Φfun (tz1 G hLA l,t) = tz1 G hLA (H (t,l)) := by intro l t;have hl : ∀ i,i ∉ L -> (tz1 G hLA l).1 i = 0 := λ i hi => l.2.2.2.1 i (by simpa using hi);dsimp only [Φfun];rw [tzk G A L _ hl t,dif_pos hl];rfl
  let C₁ : Set (IR G U) := {p | p.1 v = 0};let C₂ : Set (IR G U) := {p | ∀ u,G.Adj v u -> p.1 u = 0};have hC₁ : IsClosed C₁ := iCE ((cA v).comp cSV) cC
  have hC₂ : IsClosed C₂ := by
    rw [show C₂ = ⋂ u,⋂ (_ : G.Adj v u),{p : IR G U | p.1 u = 0} by ext;simp [C₂]]
    exact isClosed_iInter λ u => isClosed_iInter λ _ =>
      iCE ((cA u).comp cSV) cC
  have hCcov : C₁ ∪ C₂ = Set.univ := Set.eq_univ_of_forall λ p => by
    by_cases hpv : p.1 v = 0
    . exact Or.inl hpv
    . exact Or.inr λ u hadj => (p.2.2.2.2 v u hadj).resolve_left hpv
  let fFun : IR G U -> IR G A := λ p =>
    if h : p.1 v = 0 then
      Φfun (⟨p.1,p.2.1,p.2.2.1,λ i hi => by
        by_cases hiv : i = v
        . exact hiv ▸ h
        . exact p.2.2.2.1 i λ hiU => hi (by simp [A,hiv,hiU]),
        p.2.2.2.2⟩,1)
    else tz1 G hLA q₀
  have hf_cont : Continuous fFun := by
    refine tzf hC₁ hC₂ hCcov ?_ ?_
    . rw [cDR]
      let f₁ : C₁ -> IR G A := λ p =>
        Φfun (⟨p.1.1,p.1.2.1,p.1.2.2.1,λ i hi => by
          by_cases hiv : i = v
          . exact hiv ▸ p.2
          . exact p.1.2.2.2.1 i λ hiU => hi (by simp [A,hiv,hiU]),
          p.1.2.2.2.2⟩,1)
      have hf₁ : Continuous f₁ :=
        hΦ_cont.comp (Continuous.prodMk
          (cSM (cSV.comp cSV) _) cC)
      exact hf₁.congr λ p => by
        change f₁ p = fFun p.1;dsimp only [fFun,f₁];have hp2 : p.1.1 v = 0 := p.2;rw [dif_pos hp2]
    . have heq : Set.EqOn fFun (λ _ => tz1 G hLA q₀) C₂ := by
        intro p hp;dsimp only [fFun]
        split_ifs with hpv
        . let l : IR G L := ⟨p.1,p.2.1,p.2.2.1,λ i hi => by
            by_cases hiv : i = v
            . exact hiv ▸ hpv
            . by_cases hadj : G.Adj v i
              . exact hp i hadj
              . exact p.2.2.2.1 i λ hiU => hi (by simpa [L,hiv,hadj] using hiU),
            p.2.2.2.2⟩
          have h1 := hΦ_link l 1;rw [H.apply_one] at h1;exact h1
        . rfl
      exact continuousOn_const.congr heq
  let f : C(IR G U,IR G A) := ⟨fFun,hf_cont⟩;let g : C(IR G A,IR G U) := tz1 G hAU
  have hfg : (f.comp g).Homotopic (ContinuousMap.id (IR G A)) := by
    refine ⟨{
      toFun := λ ⟨t,a⟩ => Φfun (a,⟨1 - (t : ℝ),by have := t.2.1;have := t.2.2;constructor <;> linarith⟩)
      continuous_toFun := hΦ_cont.comp (Continuous.prodMk cS
        (cSM (cC.sub (cSV.comp cF)) _))
      map_zero_left := λ a => by
        have h1 : (⟨1 - ((0 : I) : ℝ),by norm_num⟩ : I) = 1 := tz8 (by simp)
        change Φfun (a,⟨1 - ((0 : I) : ℝ),_⟩) = fFun (tz1 G hAU a);have hav : (tz1 G hAU a).1 v = 0 := a.2.2.2.1 v (by simp [A]);dsimp only [fFun];rw [h1,dif_pos hav];rfl
      map_one_left := λ a => by
        have h0 : (⟨1 - ((1 : I) : ℝ),by norm_num⟩ : I) = 0 := tz8 (by simp)
        change Φfun (a,⟨1 - ((1 : I) : ℝ),_⟩) = a;rw [h0,hΦ_zero] }⟩
  let K : I × IR G U -> IR G U := λ ⟨t,p⟩ =>
    if hpv : p.1 v = 0 then
      let a : IR G A := ⟨p.1,p.2.1,p.2.2.1,λ i hi => by
        by_cases hiv : i = v
        . exact hiv ▸ hpv
        . exact p.2.2.2.1 i λ hiU => hi (by simp [A,hiv,hiU]),
        p.2.2.2.2⟩
      let t2 : I := ⟨min 1 (2 * (t : ℝ)),⟨le_min (by norm_num) (by linarith [t.2.1]),min_le_left _ _⟩⟩
      tz1 G hAU (Φfun (a,t2))
    else
      have hcone : ∀ u,G.Adj v u -> p.1 u = 0 := λ u hadj => (p.2.2.2.2 v u hadj).resolve_left hpv
      if ht : (t : ℝ) <= 1 / 2 then
        let t2 : I := ⟨2 * (t : ℝ),⟨by linarith [t.2.1],by linarith⟩⟩
        if hlt : p.1 v < 1 then
          cCb G U v hv (p.1 v) (p.2.1 v) hlt.le (H (t2,pTL G U v p hcone hlt))
        else tz2 G U v hv
      else
        let s' : ℝ := (2 - 2 * (t : ℝ)) * p.1 v;have hs'0 : 0 <= s' := mul_nonneg (by linarith [t.2.2]) (p.2.1 v)
        have hpv1 : p.1 v <= 1 := by
          calc p.1 v <= ∑ i : Fin n,p.1 i := single_le_sum (λ i _ => p.2.1 i) (mem_univ v)
            _ = 1 := p.2.2.1
        have hs'1 : s' <= 1 := by nlinarith [t.2.2,p.2.1 v]
        cCb G U v hv s' hs'0 hs'1 q₀
  have hK_cont : Continuous K := by
    let D₁ : Set (I × IR G U) := {q | q.2.1 v = 0};let D₂ : Set (I × IR G U) := {q | ∀ u,G.Adj v u -> q.2.1 u = 0};have hD₁ : IsClosed D₁ := hC₁.preimage cS;have hD₂ : IsClosed D₂ := hC₂.preimage cS
    have hDcov : D₁ ∪ D₂ = Set.univ := by ext q;simp only [Set.mem_union,Set.mem_univ,iff_true];exact (Set.eq_univ_iff_forall.mp hCcov) q.2
    refine tzf hD₁ hD₂ hDcov ?_ ?_
    . rw [cDR]
      let K₁ : D₁ -> IR G U := λ q =>
        let a : IR G A := ⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,λ i hi => by
          by_cases hiv : i = v
          . exact hiv ▸ q.2
          . exact q.1.2.2.2.2.1 i λ hiU => hi (by simp [A,hiv,hiU]),
          q.1.2.2.2.2.2⟩
        let t2 : I := ⟨min 1 (2 * (q.1.1 : ℝ)),⟨le_min (by norm_num) (by linarith [q.1.1.2.1]),min_le_left _ _⟩⟩
        tz1 G hAU (Φfun (a,t2))
      have hK₁ : Continuous K₁ := by
        refine (tz1 G hAU).continuous.comp (hΦ_cont.comp (Continuous.prodMk ?_ ?_))
        . exact cSM (cSV.comp (cS.comp cSV)) _
        . exact cSM (cC.min (cC.mul
            (cSV.comp (cF.comp cSV)))) _
      exact hK₁.congr λ q => by
        change K₁ q = K q.1;dsimp only [K,K₁];have hq2 : q.1.2.1 v = 0 := q.2;rw [dif_pos hq2]
    ·
      let D₂a : Set D₂ := {q | (q.1.1 : ℝ) <= 1 / 2};let D₂b : Set D₂ := {q | 1 / 2 <= (q.1.1 : ℝ)};have hD₂a : IsClosed D₂a := iCL (cSV.comp (cF.comp cSV)) cC;have hD₂b : IsClosed D₂b := iCL cC (cSV.comp (cF.comp cSV));have hD₂cov : D₂a ∪ D₂b = Set.univ := Set.eq_univ_of_forall λ q => le_total (q.1.1 : ℝ) (1 / 2);rw [cDR];refine tzf hD₂a hD₂b hD₂cov ?_ ?_
      ·
        rw [cDR];refine cSM (cPi λ i => ?_) _;rw [continuous_iff_continuousAt];intro q₀
        have heq_a : ∀ q : D₂a,(K q.1.1).1 i =
            if i = v then q.1.1.2.1 v
            else if hlt : q.1.1.2.1 v < 1 then
              (1 - q.1.1.2.1 v) * (H (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by have hq2 : (q.1.1.1 : ℝ) <= 1 / 2 := q.2;linarith⟩⟩,
                pTL G U v q.1.1.2 q.1.2 hlt)).1 i
            else 0 := by
          intro q;have hqle : (q.1.1.1 : ℝ) <= 1 / 2 := q.2;dsimp only [K]
          by_cases hpv : q.1.1.2.1 v = 0
          . rw [dif_pos hpv];have hlt : q.1.1.2.1 v < 1 := by linarith
            let l : IR G L := pTL G U v q.1.1.2 q.1.2 hlt
            have hl_eq : l.1 = q.1.1.2.1 := funext λ j => by
              dsimp only [l,pTL];rw [hpv,sub_zero,div_one];split_ifs with h;exact h ▸ hpv.symm;rfl
            have ht2 : (⟨min 1 (2 * (q.1.1.1 : ℝ)),⟨le_min (by norm_num) (by linarith [q.1.1.1.2.1]),min_le_left _ _⟩⟩ : I) =
                ⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by linarith⟩⟩ :=
              tz8 (min_eq_right (by linarith))
            have hΦl : Φfun (⟨q.1.1.2.1,q.1.1.2.2.1,q.1.1.2.2.2.1,λ j hj => by
                by_cases hjv : j = v
                . exact hjv ▸ hpv
                . exact q.1.1.2.2.2.2.1 j λ hjU => hj (by simp [A,hjv,hjU]),
                q.1.1.2.2.2.2.2⟩,⟨min 1 (2 * (q.1.1.1 : ℝ)),⟨le_min (by norm_num) (by linarith [q.1.1.1.2.1]),min_le_left _ _⟩⟩) =
                tz1 G hLA (H (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by linarith⟩⟩,l)) := by
              rw [ht2,← hΦ_link l];exact congrArg Φfun (Prod.ext (tz8 hl_eq.symm) rfl)
            rw [show (tz1 G hAU (Φfun _)).1 i = (H _).1 i from congrFun (congrArg Subtype.val hΦl) i]
            by_cases hiv : i = v
            . simp only [if_pos hiv];subst hiv;rw [hpv];exact (H _).2.2.2.1 i (by simp [L])
            . simp only [if_neg hiv,dif_pos hlt]
              exact (one_mul _).symm.trans (congrArg (· * _) (by linarith))
          . rw [dif_neg hpv,dif_pos hqle]
            by_cases hlt : q.1.1.2.1 v < 1
            . rw [dif_pos hlt];dsimp only [cCb]
              by_cases hiv : i = v
              . simp only [if_pos hiv]
              . simp only [if_neg hiv,dif_pos hlt]
            . rw [dif_neg hlt]
              have hv1 : q.1.1.2.1 v = 1 := le_antisymm
                (by calc q.1.1.2.1 v <= ∑ j : Fin n,q.1.1.2.1 j :=
                          single_le_sum (λ j _ => q.1.1.2.2.1 j) (mem_univ v)
                      _ = 1 := q.1.1.2.2.2.1)
                (not_lt.mp hlt)
              dsimp only [tz2]
              by_cases hiv : i = v
              . simp only [if_pos hiv];exact hv1.symm
              . simp only [if_neg hiv,dif_neg hlt]
        have hcont_i : ContinuousAt (λ q : D₂a => (K q.1.1).1 i) q₀ := by
          simp_rw [heq_a]
          by_cases hiv : i = v
          . simp only [if_pos hiv]
            exact ((cA v).comp (cSV.comp (cS.comp
              (cSV.comp cSV)))).continuousAt
          . simp only [if_neg hiv]
            have hqv_cont : Continuous (λ q : D₂a => q.1.1.2.1 v) :=
              (cA v).comp (cSV.comp (cS.comp
                (cSV.comp cSV)))
            by_cases hlt0 : q₀.1.1.2.1 v < 1
            . let Uopen : Set D₂a := {q | q.1.1.2.1 v < 1};have hUopen : IsOpen Uopen := isOpen_lt hqv_cont cC
              have hcont_U : Continuous (λ q : Uopen =>
                  (1 - q.1.1.1.2.1 v) * (H (⟨2 * (q.1.1.1.1 : ℝ),⟨by linarith [q.1.1.1.1.2.1],by have hq2 : (q.1.1.1.1 : ℝ) <= 1 / 2 := q.1.2;linarith⟩⟩,
                    pTL G U v q.1.1.1.2 q.1.1.2 q.2)).1 i) := by
                have hproj_cont : Continuous (λ q : Uopen => pTL G U v q.1.1.1.2 q.1.1.2 q.2) := by
                  refine cSM (cPi λ j => ?_) _
                  by_cases hjv : j = v
                  . simp only [if_pos hjv];exact cC
                  . simp only [if_neg hjv]
                    exact ((cA j).comp (cSV.comp (cS.comp
                      (cSV.comp (cSV.comp cSV))))).div
                      (cC.sub (hqv_cont.comp cSV))
                      (λ q => by have hqlt : q.1.1.1.2.1 v < 1 := q.2;linarith)
                have ht2_cont : Continuous (λ q : Uopen =>
                    (⟨2 * (q.1.1.1.1 : ℝ),⟨by linarith [q.1.1.1.1.2.1],by have hq2 : (q.1.1.1.1 : ℝ) <= 1 / 2 := q.1.2;linarith⟩⟩ : I)) :=
                  cSM (cC.mul (cSV.comp
                    (cF.comp (cSV.comp (cSV.comp cSV))))) _
                exact (cC.sub (hqv_cont.comp cSV)).mul
                  ((cA i).comp (cSV.comp (H.continuous.comp (ht2_cont.prodMk hproj_cont))))
              have hcon_on : ContinuousOn (λ q : D₂a =>
                  if hlt : q.1.1.2.1 v < 1 then
                    (1 - q.1.1.2.1 v) * (H (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by have hq2 : (q.1.1.1 : ℝ) <= 1 / 2 := q.2;linarith⟩⟩,
                      pTL G U v q.1.1.2 q.1.2 hlt)).1 i
                  else 0) Uopen := by
                rw [cDR]
                exact hcont_U.congr λ q => by
                  simp only [Set.domRestrict_apply];have hq2 : q.1.1.1.2.1 v < 1 := q.2;rw [dif_pos hq2]
              exact hcon_on.continuousAt (hUopen.mem_nhds hlt0)
            . have hv1 : q₀.1.1.2.1 v = 1 := le_antisymm
                (by calc q₀.1.1.2.1 v <= ∑ j : Fin n,q₀.1.1.2.1 j :=
                          single_le_sum (λ j _ => q₀.1.1.2.2.1 j) (mem_univ v)
                      _ = 1 := q₀.1.1.2.2.2.1)
                (not_lt.mp hlt0)
              rw [ContinuousAt,dif_neg hlt0]
              have h0le : ∀ q : D₂a,0 <= if hlt : q.1.1.2.1 v < 1 then
                  (1 - q.1.1.2.1 v) * (H (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by have hq2 : (q.1.1.1 : ℝ) <= 1 / 2 := q.2;linarith⟩⟩,
                    pTL G U v q.1.1.2 q.1.2 hlt)).1 i else 0 := λ q => by
                split_ifs with hlt
                . exact mul_nonneg (by linarith) ((H _).2.1 i)
                . exact le_rfl
              have hle1 : ∀ q : D₂a,(if hlt : q.1.1.2.1 v < 1 then
                  (1 - q.1.1.2.1 v) * (H (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by have hq2 : (q.1.1.1 : ℝ) <= 1 / 2 := q.2;linarith⟩⟩,
                    pTL G U v q.1.1.2 q.1.2 hlt)).1 i else 0) <= 1 - q.1.1.2.1 v := λ q => by
                have hqle1 : q.1.1.2.1 v <= 1 := by
                  calc q.1.1.2.1 v <= ∑ j : Fin n,q.1.1.2.1 j :=
                        single_le_sum (λ j _ => q.1.1.2.2.1 j) (mem_univ v)
                    _ = 1 := q.1.1.2.2.2.1
                split_ifs with hlt
                . have hHi1 : ∀ z : IR G L,z.1 i <= 1 := λ z => by
                    calc z.1 i <= ∑ j : Fin n,z.1 j :=
                          single_le_sum (λ j _ => z.2.1 j) (mem_univ i)
                      _ = 1 := z.2.2.1
                  have hHle := hHi1 (H (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by have hq2 : (q.1.1.1 : ℝ) <= 1 / 2 := q.2;linarith⟩⟩,
                    pTL G U v q.1.1.2 q.1.2 hlt))
                  nlinarith
                . linarith
              have htend : Filter.Tendsto (λ q : D₂a => (1 : ℝ) - q.1.1.2.1 v) (nhds q₀) (nhds 0) := by
                have hc : ContinuousAt (λ q : D₂a => (1 : ℝ) - q.1.1.2.1 v) q₀ :=
                  continuousAt_const.sub hqv_cont.continuousAt
                simpa [hv1] using hc.tendsto
              exact tNd tendsto_const_nhds htend h0le hle1
        exact hcont_i
      ·
        rw [cDR]
        have heq_b : ∀ q : D₂b,K q.1.1 =
            cCb G U v hv ((2 - 2 * (q.1.1.1 : ℝ)) * q.1.1.2.1 v)
              (mul_nonneg (by linarith [q.1.1.1.2.2]) (q.1.1.2.2.1 v))
              (by
                have hq2 : 1 / 2 <= (q.1.1.1 : ℝ) := q.2
                have hpv1 : q.1.1.2.1 v <= 1 := by
                  calc q.1.1.2.1 v <= ∑ j : Fin n,q.1.1.2.1 j :=
                        single_le_sum (λ j _ => q.1.1.2.2.1 j) (mem_univ v)
                    _ = 1 := q.1.1.2.2.2.1
                nlinarith [q.1.1.1.2.2,q.1.1.2.2.1 v])
              q₀ := by
          intro q;have hq2 : 1 / 2 <= (q.1.1.1 : ℝ) := q.2;dsimp only [K]
          by_cases hpv : q.1.1.2.1 v = 0
          . rw [dif_pos hpv]
            have ht2 : (⟨min 1 (2 * (q.1.1.1 : ℝ)),⟨le_min (by norm_num) (by linarith [q.1.1.1.2.1]),min_le_left _ _⟩⟩ : I) = 1 :=
              tz8 (min_eq_left (by linarith))
            let l : IR G L := ⟨q.1.1.2.1,q.1.1.2.2.1,q.1.1.2.2.2.1,λ i hi => by
              by_cases hiv : i = v
              . exact hiv ▸ hpv
              . by_cases hadj : G.Adj v i
                . exact q.1.2 i hadj
                . exact q.1.1.2.2.2.2.1 i λ hiU => hi (by simpa [L,hiv,hadj] using hiU),
              q.1.1.2.2.2.2.2⟩
            have hΦl : Φfun (⟨q.1.1.2.1,q.1.1.2.2.1,q.1.1.2.2.2.1,λ i hi => by
                by_cases hiv : i = v
                . exact hiv ▸ hpv
                . exact q.1.1.2.2.2.2.1 i λ hiU => hi (by simp [A,hiv,hiU]),
                q.1.1.2.2.2.2.2⟩,⟨min 1 (2 * (q.1.1.1 : ℝ)),⟨le_min (by norm_num) (by linarith [q.1.1.1.2.1]),min_le_left _ _⟩⟩) = tz1 G hLA q₀ := by
              rw [ht2]
              have hpair : (⟨q.1.1.2.1,q.1.1.2.2.1,q.1.1.2.2.2.1,λ i hi => by
                  by_cases hiv : i = v
                  . exact hiv ▸ hpv
                  . exact q.1.1.2.2.2.2.1 i λ hiU => hi (by simp [A,hiv,hiU]),
                  q.1.1.2.2.2.2.2⟩ : IR G A) = tz1 G hLA l := rfl
              rw [hpair,hΦ_link l 1,H.apply_one];rfl
            apply tz8;ext i;rw [show (tz1 G hAU (Φfun _)).1 i = q₀.1 i from congrFun (congrArg Subtype.val hΦl) i];dsimp only [cCb];rw [hpv,mul_zero,sub_zero,one_mul]
            split_ifs with hiv
            . subst hiv;exact q₀.2.2.2.1 i (by simp [L])
            . rfl
          . rw [dif_neg hpv]
            by_cases ht : (q.1.1.1 : ℝ) <= 1 / 2
            . rw [dif_pos ht];have hteq : (q.1.1.1 : ℝ) = 1 / 2 := le_antisymm ht hq2
              have ht2 : (⟨2 * (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.1],by linarith⟩⟩ : I) = 1 :=
                tz8 (by change 2 * (q.1.1.1 : ℝ) = 1;linarith)
              apply tz8;ext i
              by_cases hlt : q.1.1.2.1 v < 1
              . rw [dif_pos hlt];dsimp only [cCb];rw [ht2,H.apply_one,ContinuousMap.const_apply,hteq]
                split_ifs <;> ring
              . rw [dif_neg hlt]
                have hv1 : q.1.1.2.1 v = 1 := le_antisymm
                  (by calc q.1.1.2.1 v <= ∑ j : Fin n,q.1.1.2.1 j :=
                            single_le_sum (λ j _ => q.1.1.2.2.1 j) (mem_univ v)
                        _ = 1 := q.1.1.2.2.2.1)
                  (not_lt.mp hlt)
                dsimp only [tz2,cCb];rw [hteq,hv1];split_ifs <;> ring
            . rw [dif_neg ht]
        have hcont_b : Continuous (λ q : D₂b =>
            cCb G U v hv ((2 - 2 * (q.1.1.1 : ℝ)) * q.1.1.2.1 v)
              (mul_nonneg (by linarith [q.1.1.1.2.2]) (q.1.1.2.2.1 v))
              (by
                have hq2 : 1 / 2 <= (q.1.1.1 : ℝ) := q.2
                have hpv1 : q.1.1.2.1 v <= 1 := by
                  calc q.1.1.2.1 v <= ∑ j : Fin n,q.1.1.2.1 j :=
                        single_le_sum (λ j _ => q.1.1.2.2.1 j) (mem_univ v)
                    _ = 1 := q.1.1.2.2.2.1
                nlinarith [q.1.1.1.2.2,q.1.1.2.2.1 v])
              q₀) := by
          refine cSM (cPi λ i => ?_) _
          have hs_cont : Continuous (λ q : D₂b => (2 - 2 * (q.1.1.1 : ℝ)) * q.1.1.2.1 v) :=
            (cC.sub (cC.mul (cSV.comp
              (cF.comp (cSV.comp cSV))))).mul
            ((cA v).comp (cSV.comp (cS.comp
              (cSV.comp cSV))))
          by_cases hiv : i = v
          . simp only [if_pos hiv];exact hs_cont
          . simp only [if_neg hiv];exact (cC.sub hs_cont).mul cC
        exact hcont_b.congr λ q => (heq_b q).symm
  have hgf : (g.comp f).Homotopic (ContinuousMap.id (IR G U)) := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := K
      continuous_toFun := hK_cont
      map_zero_left := λ p => by
        dsimp only [K]
        by_cases hpv : p.1 v = 0
        . rw [dif_pos hpv]
          have h0 : (⟨min 1 (2 * ((0 : I) : ℝ)),⟨le_min (by norm_num) (by norm_num),min_le_left _ _⟩⟩ : I) = 0 :=
            tz8 (by simp)
          rw [h0,hΦ_zero];rfl
        . rw [dif_neg hpv,dif_pos (by simp : ((0 : I) : ℝ) <= 1 / 2)];have h0 : (⟨2 * ((0 : I) : ℝ),⟨by norm_num,by norm_num⟩⟩ : I) = 0 := tz8 (by simp)
          by_cases hlt : p.1 v < 1
          . rw [dif_pos hlt,h0,H.apply_zero];apply tz8;ext i;dsimp only [cCb,pTL]
            split_ifs with hiv
            . exact hiv ▸ rfl
            . simp only [ContinuousMap.id_apply,if_neg hiv];have hne : (1 : ℝ) - p.1 v ≠ 0 := by linarith
              field_simp
          . rw [dif_neg hlt]
            have hv1 : p.1 v = 1 := le_antisymm
              (by calc p.1 v <= ∑ j : Fin n,p.1 j :=
                        single_le_sum (λ j _ => p.2.1 j) (mem_univ v)
                    _ = 1 := p.2.2.1)
              (not_lt.mp hlt)
            apply tz8;ext i;dsimp only [tz2]
            split_ifs with hiv
            . exact hiv ▸ hv1.symm
            . have hsum : ∑ j ∈ univ.erase v,p.1 j = 0 := by
                have h := add_sum_erase univ p.1 (mem_univ v);rw [hv1,p.2.2.1] at h;linarith
              exact (sum_eq_zero_iff_of_nonneg (λ j _ => p.2.1 j) |>.mp hsum i
                (mem_erase.mpr ⟨hiv,mem_univ i⟩)).symm
      map_one_left := λ p => by
        change K (1,p) = tz1 G hAU (fFun p);dsimp only [K,fFun]
        by_cases hpv : p.1 v = 0
        . rw [dif_pos hpv,dif_pos hpv]
          have h1 : (⟨min 1 (2 * ((1 : I) : ℝ)),⟨le_min (by norm_num) (by norm_num),min_le_left _ _⟩⟩ : I) = 1 :=
            tz8 (by simp)
          rw [h1]
        . rw [dif_neg hpv,dif_neg hpv,dif_neg (by norm_num : ¬ ((1 : I) : ℝ) <= 1 / 2)];apply tz8;ext i;dsimp only [cCb,tz1];have h0 : (2 - 2 * ((1 : I) : ℝ)) * p.1 v = 0 := by simp
          rw [h0,sub_zero,one_mul]
          split_ifs with hiv
          . subst hiv;exact (q₀.2.2.2.1 i (by simp [L])).symm
          . rfl }⟩
  exact ⟨⟨f,g,hgf,hfg⟩⟩
lemma tz3 {d : ℕ} (v : ES d) :
    v ∈ Metric.sphere (0 : ES d) 1 ↔ ∑ i : Fin d,(v i) ^ 2 = 1 := by
  rw [mSZ,EuclideanSpace.norm_eq];have hnn : 0 <= ∑ i : Fin d,‖v i‖ ^ 2 := sum_nonneg λ i _ => sq_nonneg _;constructor
  . intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt hnn,one_pow] at hsq
    simpa [Real.norm_eq_abs,sq_abs] using hsq
  . intro h;have h' : ∑ i : Fin d,‖v i‖ ^ 2 = 1 := by simpa [Real.norm_eq_abs,sq_abs] using h
    rw [h',Real.sqrt_one]
lemma tzl {d : ℕ} (x : Sp d) (i : Fin d) : (x.1 i) ^ 2 <= 1 := by
  have h := (tz3 x.1).mp x.2
  calc (x.1 i) ^ 2 <= ∑ j : Fin d,(x.1 j) ^ 2 :=
        single_le_sum (λ j _ => sq_nonneg _) (mem_univ i)
    _ = 1 := h
lemma sAC {d : ℕ} (x : Sp d) (i : Fin d) : |x.1 i| <= 1 := by have h := tzl x i;nlinarith [sq_abs (x.1 i),abs_nonneg (x.1 i)]
lemma sCB {d : ℕ} (x : Sp d) (i : Fin d) : -1 <= x.1 i /\ x.1 i <= 1 :=
  abs_le.mp (sAC x i)
lemma tzE {d : ℕ} (i : Fin d) : Continuous (λ x : Sp d => x.1 i) :=
  (EuclideanSpace.proj i).continuous.comp cSV
lemma tz9 {n : ℕ} (G : SG n) (U : FS n) (v : Fin n) :
    IsClosed {p : IR G U | ∀ u,G.Adj v u -> p.1 u = 0} := by
  have heq : {p : IR G U | ∀ u,G.Adj v u -> p.1 u = 0} =
      ⋂ u : Fin n,⋂ _ : G.Adj v u,{p : IR G U | p.1 u = 0} := by
    ext p;simp
  rw [heq]
  exact isClosed_iInter λ u => isClosed_iInter λ _ =>
    iCE ((cA u).comp cSV) cC
def tz0 {d : ℕ} (f : Fin d -> ℝ) (hf : ∑ i,(f i) ^ 2 = 1) : Sp d :=
  ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm f,(tz3 _).mpr hf⟩
lemma tzF {d : ℕ} (f : Fin d -> ℝ) (hf : ∑ i,(f i) ^ 2 = 1) (i : Fin d) :
    (tz0 f hf).1 i = f i := rfl
lemma tz5 {X : Type*} [TopologicalSpace X] {d : ℕ}
    (f : X -> Fin d -> ℝ) (hf : ∀ x,∑ i,(f x i) ^ 2 = 1)
    (hc : ∀ i,Continuous (λ x => f x i)) :
    Continuous (λ x => tz0 (f x) (hf x)) :=
  cSM
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (cPi hc)) _
def nP (d : ℕ) : Sp (d + 1) :=
  tz0 (λ i => if i = 0 then 1 else 0) (by
    rw [Fin.sum_univ_succ];simp)
def sP (d : ℕ) : Sp (d + 1) :=
  tz0 (λ i => if i = 0 then -1 else 0) (by
    rw [Fin.sum_univ_succ];simp)
def sSp {d : ℕ} (s : ℝ) (hs0 : 0 <= s) (hs1 : s <= 1) (y : Sp d) :
    Sp (d + 1) :=
  tz0 (Fin.cases (2 * s - 1) (λ j => 2 * Real.sqrt (s * (1 - s)) * y.1 j)) (by
    rw [Fin.sum_univ_succ];simp only [Fin.cases_zero,Fin.cases_succ]
    have hmul : ∑ j : Fin d,(2 * Real.sqrt (s * (1 - s)) * y.1 j) ^ 2 =
        (2 * Real.sqrt (s * (1 - s))) ^ 2 * ∑ j : Fin d,(y.1 j) ^ 2 := by
      rw [mul_sum];refine sum_congr rfl λ j _ => by ring
    rw [hmul,(tz3 y.1).mp y.2,mul_one,mul_pow,
      Real.sq_sqrt (mul_nonneg hs0 (by linarith))]
    ring)
def tz4 {d : ℕ} (x : Sp (d + 1)) (h0 : |x.1 0| < 1) : Sp d :=
  tz0 (λ j => x.1 j.succ / Real.sqrt (1 - (x.1 0) ^ 2)) (by
    have hpos : 0 < 1 - (x.1 0) ^ 2 := by have habs := abs_lt.mp h0;nlinarith
    have hsum : ∑ j : Fin d,(x.1 j.succ) ^ 2 = 1 - (x.1 0) ^ 2 := by have h := (tz3 x.1).mp x.2;rw [Fin.sum_univ_succ] at h;linarith
    have hcalc : ∑ j : Fin d,(x.1 j.succ / Real.sqrt (1 - (x.1 0) ^ 2)) ^ 2 =
        (∑ j : Fin d,(x.1 j.succ) ^ 2) / (Real.sqrt (1 - (x.1 0) ^ 2)) ^ 2 := by
      rw [sum_div];refine sum_congr rfl λ j _ => div_pow _ _ 2
    rw [hcalc,hsum,Real.sq_sqrt (le_of_lt hpos),div_self (ne_of_gt hpos)])
lemma tzg {d : ℕ} (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (y : Sp d)
    (h0 : |(sSp s (le_of_lt hs0) (le_of_lt hs1) y).1 0| < 1) :
    tz4 (sSp s (le_of_lt hs0) (le_of_lt hs1) y) h0 = y := by
  apply tz8;ext j;change (2 * Real.sqrt (s * (1 - s)) * y.1 j) / Real.sqrt (1 - (2 * s - 1) ^ 2) = y.1 j;have hprod : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have hsq : Real.sqrt (1 - (2 * s - 1) ^ 2) = 2 * Real.sqrt (s * (1 - s)) := by
    rw [show 1 - (2 * s - 1) ^ 2 = 4 * (s * (1 - s)) by ring,Real.sqrt_mul (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hsq];have hne : 2 * Real.sqrt (s * (1 - s)) ≠ 0 := by positivity
  field_simp
lemma tzr {n : ℕ} (G : SG n) (U : FS n) :
    CompactSpace (IR G U) :=
  ⟨tzC G U⟩
lemma tz6 {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (H : I × X -> Y) (hH : Continuous H) (y₀ : Y) (hH1 : ∀ x,H (1,x) = y₀)
    (τ : Z -> I) (hτ : Continuous τ) (z₀ : Z) (hτ0 : τ z₀ = 1)
    (g : Z -> Y) (hg : ∀ z,g z = y₀ \/ ∃ x,g z = H (τ z,x)) :
    ContinuousAt g z₀ := by
  have hg0 : g z₀ = y₀ := by
    rcases hg z₀ with h | ⟨x,hx⟩
    . exact h
    . rw [hx,hτ0,hH1]
  rw [ContinuousAt,hg0,tendsto_nhds];intro V hV hy0;have hopen : IsOpen (H ⁻¹' V) := hV.preimage hH
  have hsub : ({(1 : I)} : Set I) ×ˢ (Set.univ : Set X) ⊆ H ⁻¹' V := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    rw [Set.mem_singleton_iff] at ht;subst ht
    simpa [hH1] using hy0
  obtain ⟨U₁,W₁,hU₁open,_,h1U₁,hW₁,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  have hmem : τ ⁻¹' U₁ ∈ nhds z₀ :=
    (hU₁open.preimage hτ).mem_nhds (by simpa [hτ0] using h1U₁ (Set.mem_singleton 1))
  filter_upwards [hmem] with z hz
  show g z ∈ V
  rcases hg z with h | ⟨x,hx⟩
  . exact h.symm ▸ hy0
  . rw [hx];exact hprod ⟨hz,hW₁ (Set.mem_univ x)⟩
structure SuspGluing {n : ℕ} (G : SG n) (U : FS n) (v : Fin n)
    (hv : v ∈ U) (d : ℕ)
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀)) where
  toFun : C(IR G U,Sp (d + 1))
  invFun : C(Sp (d + 1),IR G U)
  toFun_del : ∀ p : IR G U,p.1 v = 0 -> toFun p = sP d
  invFun_south : invFun (sP d) = tz1 G (erase_subset v U) a₀
  rightHomotopy : (toFun.comp invFun).Homotopy (ContinuousMap.id (Sp (d + 1)))
  rightHomotopy_south : ∀ t : I,rightHomotopy (t,sP d) = sP d
  midMap : C(IR G U,IR G U)
  leftHomotopy1 : (invFun.comp toFun).Homotopy midMap
  leftHomotopy1_del : ∀ (t : I) (p : IR G U),p.1 v = 0 →
    leftHomotopy1 (t,p) = tz1 G (erase_subset v U) a₀
  leftHomotopy2 : midMap.Homotopy (ContinuousMap.id (IR G U))
  leftHomotopy2_del : ∀ (t : I) (a : IR G (U.erase v)),
    leftHomotopy2 (t,tz1 G (erase_subset v U) a) =
      tz1 G (erase_subset v U) (H_A (⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩,a))
lemma tzD {n : ℕ} {G : SG n} {U : FS n}
    (p : IR G U) (i : Fin n) : p.1 i <= 1 := by
  calc p.1 i <= ∑ j : Fin n,p.1 j :=
        single_le_sum (λ j _ => p.2.1 j) (mem_univ i)
    _ = 1 := p.2.2.1
lemma lSE {n : ℕ} (G : SG n) (U : FS n) (v : Fin n) :
    U.filter (λ u => u ≠ v /\ ¬ G.Adj v u) ⊆ U.erase v := λ u hu => by
  simp only [mem_filter] at hu;exact mem_erase.mpr ⟨hu.2.1,hu.1⟩
section SuspConstructions
variable {n : ℕ} (G : SG n) (U : FS n) (v : Fin n) (hv : v ∈ U) (d : ℕ)
def tzh
    (e : IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) ≃ₕ Sp d)
    (p : IR G U) : Sp (d + 1) :=
  if hp0 : p.1 v = 0 then sP d
  else if hlt : p.1 v < 1 then
    have hcone : ∀ u,G.Adj v u -> p.1 u = 0 := λ u hadj =>
      (p.2.2.2.2 v u hadj).resolve_left hp0
    sSp (p.1 v) (p.2.1 v) (le_of_lt hlt) (e.toFun (pTL G U v p hcone hlt))
  else nP d
lemma tzz
    (e : IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) ≃ₕ Sp d) :
    Continuous (tzh G U v d e) := by
  let C₁ : Set (IR G U) := {p | p.1 v = 0};let C₂ : Set (IR G U) := {p | ∀ u,G.Adj v u -> p.1 u = 0};have hC₁ : IsClosed C₁ := iCE ((cA v).comp cSV) cC;have hC₂ : IsClosed C₂ := tz9 G U v
  have hCcov : C₁ ∪ C₂ = Set.univ := Set.eq_univ_of_forall λ p => by
    by_cases h : p.1 v = 0
    . exact Or.inl h
    . exact Or.inr λ u hadj => (p.2.2.2.2 v u hadj).resolve_left h
  refine tzf hC₁ hC₂ hCcov ?_ ?_
  . rw [cDR]
    exact cC.congr λ p => by
      change sP d = tzh G U v d e p.1;have hp : p.1.1 v = 0 := p.2;simp only [tzh,dif_pos hp]
  . rw [cDR]
    refine cSM
      ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp (cPi λ i => ?_)) _
    cases i using Fin.cases with
    | zero =>
      have h0 : ∀ p : C₂,(tzh G U v d e p.1).1 0 = 2 * p.1.1 v - 1 := λ p => by
        simp only [tzh]
        by_cases hp0 : p.1.1 v = 0
        . rw [dif_pos hp0,hp0];simp [sP,tz0]
        . rw [dif_neg hp0]
          by_cases hlt : p.1.1 v < 1
          . rw [dif_pos hlt];rfl
          . rw [dif_neg hlt];have hv1 : p.1.1 v = 1 := le_antisymm (tzD p.1 v) (not_lt.mp hlt);rw [hv1];simp [nP,tz0];norm_num
      exact ((cC.mul ((cA v).comp
        (cSV.comp cSV))).sub cC).congr
        λ p => (h0 p).symm
    | succ j =>
      rw [continuous_iff_continuousAt];intro p₀
      have hpv_cont : Continuous (λ p : C₂ => p.1.1 v) :=
        (cA v).comp (cSV.comp cSV)
      by_cases hmid : 0 < p₀.1.1 v /\ p₀.1.1 v < 1
      . let Uopen : Set C₂ := {p | 0 < p.1.1 v /\ p.1.1 v < 1};have hUopen : IsOpen Uopen := (isOpen_lt cC hpv_cont).inter (isOpen_lt hpv_cont cC)
        have hproj_cont : Continuous (λ p : Uopen => pTL G U v p.1.1 p.1.2 p.2.2) := by
          refine cSM (cPi λ k => ?_) _
          by_cases hkv : k = v
          . simp only [if_pos hkv];exact cC
          . simp only [if_neg hkv]
            exact ((cA k).comp (cSV.comp
              (cSV.comp cSV))).div
              (cC.sub (hpv_cont.comp cSV))
              (λ p => by have h : p.1.1.1 v < 1 := p.2.2;linarith)
        have hcont_U : Continuous (λ p : Uopen =>
            2 * Real.sqrt (p.1.1.1 v * (1 - p.1.1.1 v)) *
              (e.toFun (pTL G U v p.1.1 p.1.2 p.2.2)).1 j) :=
          (cC.mul (Real.continuous_sqrt.comp
            ((hpv_cont.comp cSV).mul
              (cC.sub (hpv_cont.comp cSV))))).mul
            ((tzE j).comp (e.toFun.continuous.comp hproj_cont))
        have hcon_on : ContinuousOn (λ p : C₂ => (tzh G U v d e p.1).1 j.succ) Uopen := by
          rw [cDR]
          exact hcont_U.congr λ p => by
            change _ = (tzh G U v d e p.1.1).1 j.succ;have h1 : 0 < p.1.1.1 v := p.2.1;have h2 : p.1.1.1 v < 1 := p.2.2;simp only [tzh,dif_neg (ne_of_gt h1),dif_pos h2];rfl
        exact hcon_on.continuousAt (hUopen.mem_nhds hmid)
      . have hbdry : p₀.1.1 v = 0 \/ p₀.1.1 v = 1 := by
          have h0 := p₀.1.2.1 v;have h1 := tzD p₀.1 v
          by_cases h : p₀.1.1 v = 0
          . exact Or.inl h
          . right;have hgt : 0 < p₀.1.1 v := lt_of_le_of_ne h0 (Ne.symm h)
            have hge : 1 <= p₀.1.1 v := not_lt.mp λ hlt => hmid ⟨hgt,hlt⟩;linarith
        have hf0 : (tzh G U v d e p₀.1).1 j.succ = 0 := by
          simp only [tzh];rcases hbdry with h0 | h1
          . rw [dif_pos h0];simp [sP,tz0]
          . rw [dif_neg (by linarith),dif_neg (by linarith)];simp [nP,tz0]
        change Filter.Tendsto (λ p : C₂ => (tzh G U v d e p.1).1 j.succ) (nhds p₀)
          (nhds ((tzh G U v d e p₀.1).1 j.succ))
        rw [hf0]
        have hbound : ∀ p : C₂,|(tzh G U v d e p.1).1 j.succ| <= 2 * Real.sqrt (p.1.1 v * (1 - p.1.1 v)) := λ p => by
          simp only [tzh]
          by_cases hp0 : p.1.1 v = 0
          . rw [dif_pos hp0];simp [sP,tz0]
          . rw [dif_neg hp0]
            by_cases hlt : p.1.1 v < 1
            . rw [dif_pos hlt];change |2 * Real.sqrt (p.1.1 v * (1 - p.1.1 v)) * (e.toFun (pTL G U v p.1 p.2 hlt)).1 j| <= _;rw [abs_mul,abs_of_nonneg (by positivity)]
              nlinarith [sAC (e.toFun (pTL G U v p.1 p.2 hlt)) j,
                Real.sqrt_nonneg (p.1.1 v * (1 - p.1.1 v))]
            . rw [dif_neg hlt];simp [nP,tz0]
        have htend : Filter.Tendsto (λ p : C₂ => 2 * Real.sqrt (p.1.1 v * (1 - p.1.1 v))) (nhds p₀) (nhds 0) := by
          have hc : ContinuousAt (λ p : C₂ => 2 * Real.sqrt (p.1.1 v * (1 - p.1.1 v))) p₀ :=
            (cC.mul (Real.continuous_sqrt.comp (hpv_cont.mul (cC.sub hpv_cont)))).continuousAt
          rcases hbdry with h0 | h1
          . simpa [h0] using hc.tendsto
          . simpa [h1] using hc.tendsto
        exact tNd (by simpa using htend.neg) htend
          (λ p => (abs_le.mp (hbound p)).1) (λ p => (abs_le.mp (hbound p)).2)
def tzj
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀))
    (e : IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) ≃ₕ Sp d)
    (x : Sp (d + 1)) : IR G U :=
  if hx0 : 0 <= x.1 0 then
    if hlt : x.1 0 < 1 then
      cCb G U v hv (x.1 0) hx0 (le_of_lt hlt)
        (e.invFun (tz4 x (abs_lt.mpr ⟨by linarith,hlt⟩)))
    else tz2 G U v hv
  else
    if hgt : -1 < x.1 0 then
      tz1 G (erase_subset v U) (H_A (⟨-x.1 0,⟨by linarith,by linarith [(sCB x 0).1]⟩⟩,
        tz1 G (lSE G U v) (e.invFun (tz4 x (abs_lt.mpr ⟨hgt,by linarith⟩)))))
    else tz1 G (erase_subset v U) a₀
lemma tzy
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀))
    (e : IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) ≃ₕ Sp d) :
    Continuous (tzj G U v hv d a₀ H_A e) := by
  have : CompactSpace (IR G (U.erase v)) := tzr G (U.erase v);let Hpos : Set (Sp (d + 1)) := {x | 0 <= x.1 0};let Hneg : Set (Sp (d + 1)) := {x | x.1 0 <= 0}
  have hx0_cont : Continuous (λ x : Sp (d + 1) => x.1 0) :=
    tzE (0 : Fin (d + 1))
  have hHpos : IsClosed Hpos := iCL cC hx0_cont;have hHneg : IsClosed Hneg := iCL hx0_cont cC;have hHcov : Hpos ∪ Hneg = Set.univ := Set.eq_univ_of_forall λ x => le_total 0 (x.1 0);refine tzf hHpos hHneg hHcov ?_ ?_
  . rw [cDR];refine cSM (cPi λ i => ?_) _
    have heq_pos : ∀ x : Hpos,(tzj G U v hv d a₀ H_A e x.1).1 i =
        if i = v then x.1.1 0
        else if hlt : x.1.1 0 < 1 then
          (1 - x.1.1 0) * (e.invFun (tz4 x.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1 0 := x.2;linarith,hlt⟩))).1 i
        else 0 := λ x => by
      have hx0 : 0 <= x.1.1 0 := x.2;simp only [tzj,dif_pos hx0]
      by_cases hlt : x.1.1 0 < 1
      . rw [dif_pos hlt];dsimp only [cCb]
        by_cases hiv : i = v
        . simp only [if_pos hiv]
        . simp only [if_neg hiv,dif_pos hlt]
      . rw [dif_neg hlt];have hx1 : x.1.1 0 = 1 := le_antisymm (sCB x.1 0).2 (not_lt.mp hlt);dsimp only [tz2]
        by_cases hiv : i = v
        . simp only [if_pos hiv];exact hx1.symm
        . simp only [if_neg hiv,dif_neg hlt]
    refine Continuous.congr ?_ (λ x => (heq_pos x).symm)
    by_cases hiv : i = v
    . simp only [if_pos hiv];exact hx0_cont.comp cSV
    . simp only [if_neg hiv];rw [continuous_iff_continuousAt];intro x₀
      by_cases hlt0 : x₀.1.1 0 < 1
      . let Uopen : Set Hpos := {x | x.1.1 0 < 1};have hUopen : IsOpen Uopen := isOpen_lt (hx0_cont.comp cSV) cC
        have heqProj_cont : Continuous (λ x : Uopen =>
            tz4 x.1.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1.1 0 := x.1.2;linarith,x.2⟩)) :=
          tz5 _ _ λ j =>
            ((tzE j.succ).comp
              (cSV.comp cSV)).div
              (Real.continuous_sqrt.comp (cC.sub
                ((hx0_cont.comp (cSV.comp cSV)).pow 2)))
              (λ x => by
                have h0 : 0 <= x.1.1.1 0 := x.1.2;have h1 : x.1.1.1 0 < 1 := x.2;exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith)))
        have hcont_U : Continuous (λ x : Uopen =>
            (1 - x.1.1.1 0) * (e.invFun (tz4 x.1.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1.1 0 := x.1.2;linarith,x.2⟩))).1 i) :=
          (cC.sub (hx0_cont.comp (cSV.comp cSV))).mul
            ((cA i).comp (cSV.comp (e.invFun.continuous.comp heqProj_cont)))
        have hcon_on : ContinuousOn (λ x : Hpos =>
            if hlt : x.1.1 0 < 1 then
              (1 - x.1.1 0) * (e.invFun (tz4 x.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1 0 := x.2;linarith,hlt⟩))).1 i
            else 0) Uopen := by
          rw [cDR]
          exact hcont_U.congr λ x => by
            have hlt : x.1.1.1 0 < 1 := x.2;simp only [Set.domRestrict_apply,dif_pos hlt]
        exact hcon_on.continuousAt (hUopen.mem_nhds hlt0)
      . have hx1 : x₀.1.1 0 = 1 := le_antisymm (sCB x₀.1 0).2 (not_lt.mp hlt0);rw [ContinuousAt,dif_neg hlt0]
        have h0le : ∀ x : Hpos,0 <= if hlt : x.1.1 0 < 1 then
            (1 - x.1.1 0) * (e.invFun (tz4 x.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1 0 := x.2;linarith,hlt⟩))).1 i
            else 0 := λ x => by
          split_ifs with hlt
          . exact mul_nonneg (by linarith) ((e.invFun _).2.1 i)
          . exact le_rfl
        have hle1 : ∀ x : Hpos,(if hlt : x.1.1 0 < 1 then
            (1 - x.1.1 0) * (e.invFun (tz4 x.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1 0 := x.2;linarith,hlt⟩))).1 i
            else 0) <= 1 - x.1.1 0 := λ x => by
          have hle := (sCB x.1 0).2
          split_ifs with hlt
          . nlinarith [tzD (e.invFun (tz4 x.1 (abs_lt.mpr ⟨by have h : 0 <= x.1.1 0 := x.2;linarith,hlt⟩))) i]
          . linarith
        have htend : Filter.Tendsto (λ x : Hpos => (1 : ℝ) - x.1.1 0) (nhds x₀) (nhds 0) := by
          have hc : ContinuousAt (λ x : Hpos => (1 : ℝ) - x.1.1 0) x₀ :=
            continuousAt_const.sub (hx0_cont.comp cSV).continuousAt
          simpa [hx1] using hc.tendsto
        exact tNd tendsto_const_nhds htend h0le hle1
  . rw [cDR]
    have hneg_eq : ∀ x : Hneg,tzj G U v hv d a₀ H_A e x.1 =
        if hgt : -1 < x.1.1 0 then
          tz1 G (erase_subset v U) (H_A (⟨-x.1.1 0,⟨by have h : x.1.1 0 <= 0 := x.2;linarith,by linarith [(sCB x.1 0).1]⟩⟩,
            tz1 G (lSE G U v) (e.invFun (tz4 x.1 (abs_lt.mpr ⟨hgt,by have h : x.1.1 0 <= 0 := x.2;linarith⟩)))))
        else tz1 G (erase_subset v U) a₀ := λ x => by
      have hxle : x.1.1 0 <= 0 := x.2;simp only [tzj]
      by_cases hx0 : 0 <= x.1.1 0
      . have hx_eq : x.1.1 0 = 0 := le_antisymm hxle hx0;have hgt : -1 < x.1.1 0 := by linarith
        have hlt : x.1.1 0 < 1 := by linarith
        rw [dif_pos hx0,dif_pos hlt,dif_pos hgt]
        have ht0 : (⟨-x.1.1 0,⟨by linarith,by linarith [(sCB x.1 0).1]⟩⟩ : I) = 0 :=
          tz8 (by change -x.1.1 0 = 0;linarith)
        rw [ht0,H_A.apply_zero];apply tz8;ext i;dsimp only [cCb,tz1,ContinuousMap.id_apply]
        by_cases hiv : i = v
        . simp only [if_pos hiv];subst hiv;exact hx_eq.trans ((e.invFun _).2.2.2.1 i (by simp)).symm
        . simp only [if_neg hiv]
          exact (congrArg (· * _) (by linarith : (1 : ℝ) - x.1.1 0 = 1)).trans (one_mul _)
      . rw [dif_neg hx0]
    rw [continuous_iff_continuousAt];intro x₀
    by_cases hgt0 : -1 < x₀.1.1 0
    . let Uopen : Set Hneg := {x | -1 < x.1.1 0};have hUopen : IsOpen Uopen := isOpen_lt cC (hx0_cont.comp cSV)
      have heqProj_cont : Continuous (λ x : Uopen =>
          tz4 x.1.1 (abs_lt.mpr ⟨x.2,by have h : x.1.1.1 0 <= 0 := x.1.2;linarith⟩)) :=
        tz5 _ _ λ j =>
          ((tzE j.succ).comp
            (cSV.comp cSV)).div
            (Real.continuous_sqrt.comp (cC.sub
              ((hx0_cont.comp (cSV.comp cSV)).pow 2)))
            (λ x => by
              have h0 : x.1.1.1 0 <= 0 := x.1.2;have h1 : -1 < x.1.1.1 0 := x.2;exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith)))
      have hτ_cont : Continuous (λ x : Uopen =>
          (⟨-x.1.1.1 0,⟨by have h : x.1.1.1 0 <= 0 := x.1.2;linarith,by linarith [(sCB x.1.1 0).1]⟩⟩ : I)) :=
        cSM (hx0_cont.comp (cSV.comp cSV)).neg _
      have hcont_U : Continuous (λ x : Uopen =>
          tz1 G (erase_subset v U) (H_A (⟨-x.1.1.1 0,⟨by have h : x.1.1.1 0 <= 0 := x.1.2;linarith,by linarith [(sCB x.1.1 0).1]⟩⟩,
            tz1 G (lSE G U v) (e.invFun (tz4 x.1.1 (abs_lt.mpr ⟨x.2,by have h : x.1.1.1 0 <= 0 := x.1.2;linarith⟩)))))) :=
        (tz1 G (erase_subset v U)).continuous.comp (H_A.continuous.comp
          (hτ_cont.prodMk ((tz1 G (lSE G U v)).continuous.comp (e.invFun.continuous.comp heqProj_cont))))
      have hcon_on : ContinuousOn (λ x : Hneg => tzj G U v hv d a₀ H_A e x.1) Uopen := by
        rw [cDR]
        exact hcont_U.congr λ x => by
          change _ = tzj G U v hv d a₀ H_A e x.1.1;have hgt : -1 < x.1.1.1 0 := x.2;rw [hneg_eq,dif_pos hgt]
      exact hcon_on.continuousAt (hUopen.mem_nhds hgt0)
    . have hx1 : x₀.1.1 0 = -1 := le_antisymm (not_lt.mp hgt0) (sCB x₀.1 0).1
      let τ : Hneg -> I := λ x =>
        ⟨-x.1.1 0,⟨by have h : x.1.1 0 <= 0 := x.2;linarith,by linarith [(sCB x.1 0).1]⟩⟩
      have hτ : Continuous τ := cSM (hx0_cont.comp cSV).neg _;have hτ0 : τ x₀ = 1 := tz8 (by change -x₀.1.1 0 = 1;linarith)
      exact tz6
        (λ q : I × IR G (U.erase v) => tz1 G (erase_subset v U) (H_A q))
        ((tz1 G (erase_subset v U)).continuous.comp H_A.continuous)
        (tz1 G (erase_subset v U) a₀) (λ a => by rw [H_A.apply_one];rfl)
        τ hτ x₀ hτ0 (λ x : Hneg => tzj G U v hv d a₀ H_A e x.1) λ x => by
          rw [hneg_eq]
          by_cases hgt : -1 < x.1.1 0
          . right;rw [dif_pos hgt];exact ⟨_,rfl⟩
          . left;rw [dif_neg hgt]
def tza {d : ℕ}
    (R : I × Sp d -> Sp d) (q : I × Sp (d + 1)) : Sp (d + 1) :=
  if hx0 : q.2.1 0 <= 0 then sP d
  else if hlt : q.2.1 0 < 1 then
    sSp (q.2.1 0) (by linarith) (le_of_lt hlt)
      (R (q.1,tz4 q.2 (abs_lt.mpr ⟨by linarith,hlt⟩)))
  else nP d
lemma tzn {d : ℕ} (R : I × Sp d -> Sp d) (hR : Continuous R) :
    Continuous (tza R) := by
  have hx0_cont : Continuous (λ q : I × Sp (d + 1) => q.2.1 0) :=
    (tzE (0 : Fin (d + 1))).comp cS
  refine cSM
    ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp (cPi λ i => ?_)) _
  cases i using Fin.cases with
  | zero =>
    have h0 : ∀ q : I × Sp (d + 1),(tza R q).1 0 = max (-1 : ℝ) (2 * q.2.1 0 - 1) := λ q => by
      simp only [tza]
      by_cases hx0 : q.2.1 0 <= 0
      . rw [dif_pos hx0,max_eq_left (by linarith)];simp [sP,tz0]
      . rw [dif_neg hx0]
        by_cases hlt : q.2.1 0 < 1
        . rw [dif_pos hlt,max_eq_right (by linarith)];rfl
        . rw [dif_neg hlt];have hx1 : q.2.1 0 = 1 := le_antisymm (sCB q.2 0).2 (not_lt.mp hlt);rw [hx1,max_eq_right (by norm_num)];simp [nP,tz0];norm_num
    exact (cC.max ((cC.mul hx0_cont).sub cC)).congr
      λ q => (h0 q).symm
  | succ j =>
    rw [continuous_iff_continuousAt];intro q₀
    by_cases hmid : 0 < q₀.2.1 0 /\ q₀.2.1 0 < 1
    . let Uopen : Set (I × Sp (d + 1)) := {q | 0 < q.2.1 0 /\ q.2.1 0 < 1};have hUopen : IsOpen Uopen := (isOpen_lt cC hx0_cont).inter (isOpen_lt hx0_cont cC)
      have heq_cont : Continuous (λ q : Uopen =>
          tz4 q.1.2 (abs_lt.mpr ⟨by have h : 0 < q.1.2.1 0 := q.2.1;linarith,q.2.2⟩)) :=
        tz5 _ _ λ k =>
          ((tzE k.succ).comp
            (cS.comp cSV)).div
            (Real.continuous_sqrt.comp (cC.sub ((hx0_cont.comp cSV).pow 2)))
            (λ q => by
              have h1 : 0 < q.1.2.1 0 := q.2.1;have h2 : q.1.2.1 0 < 1 := q.2.2;exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith)))
      have hcont_U : Continuous (λ q : Uopen =>
          2 * Real.sqrt (q.1.2.1 0 * (1 - q.1.2.1 0)) *
            (R (q.1.1,tz4 q.1.2 (abs_lt.mpr ⟨by have h : 0 < q.1.2.1 0 := q.2.1;linarith,q.2.2⟩))).1 j) :=
        (cC.mul (Real.continuous_sqrt.comp
          ((hx0_cont.comp cSV).mul
            (cC.sub (hx0_cont.comp cSV))))).mul
          ((tzE j).comp
            (hR.comp ((cF.comp cSV).prodMk heq_cont)))
      have hcon_on : ContinuousOn (λ q => (tza R q).1 j.succ) Uopen := by
        rw [cDR]
        exact hcont_U.congr λ q => by
          change _ = (tza R q.1).1 j.succ;have h1 : 0 < q.1.2.1 0 := q.2.1;have h2 : q.1.2.1 0 < 1 := q.2.2;simp only [tza,dif_neg (not_le.mpr h1),dif_pos h2];rfl
      exact hcon_on.continuousAt (hUopen.mem_nhds hmid)
    . have hbdry : q₀.2.1 0 <= 0 \/ q₀.2.1 0 = 1 := by
        by_cases h : q₀.2.1 0 <= 0
        . exact Or.inl h
        . right;have hge : 1 <= q₀.2.1 0 := not_lt.mp λ hlt => hmid ⟨not_le.mp h,hlt⟩
          exact le_antisymm (sCB q₀.2 0).2 hge
      have hval0 : (tza R q₀).1 j.succ = 0 := by
        simp only [tza];rcases hbdry with hle | h1
        . rw [dif_pos hle];simp [sP,tz0]
        . rw [dif_neg (by linarith),dif_neg (by linarith)];simp [nP,tz0]
      change Filter.Tendsto (λ q => (tza R q).1 j.succ) (nhds q₀) (nhds ((tza R q₀).1 j.succ));rw [hval0]
      let bd : I × Sp (d + 1) -> ℝ := λ q =>
        2 * Real.sqrt (max 0 (q.2.1 0) * (1 - max 0 (q.2.1 0)))
      have hbound : ∀ q,|(tza R q).1 j.succ| <= bd q := λ q => by
        simp only [tza,bd]
        by_cases hx0 : q.2.1 0 <= 0
        . rw [dif_pos hx0];simp [sP,tz0];positivity
        . rw [dif_neg hx0]
          by_cases hlt : q.2.1 0 < 1
          . rw [dif_pos hlt,max_eq_right (le_of_lt (not_le.mp hx0))]
            change |2 * Real.sqrt (q.2.1 0 * (1 - q.2.1 0)) *
              (R (q.1,tz4 q.2 (abs_lt.mpr ⟨by linarith,hlt⟩))).1 j| <= _
            rw [abs_mul,abs_of_nonneg (by positivity)]
            nlinarith [sAC (R (q.1,tz4 q.2 (abs_lt.mpr ⟨by linarith,hlt⟩))) j,
              Real.sqrt_nonneg (q.2.1 0 * (1 - q.2.1 0))]
          . rw [dif_neg hlt];simp [nP,tz0];positivity
      have htend : Filter.Tendsto bd (nhds q₀) (nhds 0) := by
        have hc : ContinuousAt bd q₀ :=
          (cC.mul (Real.continuous_sqrt.comp
            ((cC.max hx0_cont).mul (cC.sub (cC.max hx0_cont))))).continuousAt
        rcases hbdry with hle | h1
        . have : bd q₀ = 0 := by simp [bd,max_eq_left hle]
          simpa [this] using hc.tendsto
        . have : bd q₀ = 0 := by simp [bd,h1]
          simpa [this] using hc.tendsto
      exact tNd (by simpa using htend.neg) htend
        (λ q => (abs_le.mp (hbound q)).1) (λ q => (abs_le.mp (hbound q)).2)
def sAl {d : ℕ} (q : I × Sp (d + 1)) : ℝ :=
  (1 - (q.1 : ℝ)) * max 0 (q.2.1 0) + (q.1 : ℝ) * ((q.2.1 0 + 1) / 2)
lemma tzv {d : ℕ} (q : I × Sp (d + 1)) : 0 <= sAl q := by have ht0 : 0 <= (q.1 : ℝ) := q.1.2.1;have ht1 : (q.1 : ℝ) <= 1 := q.1.2.2;have h1 := (sCB q.2 0).1;have hm : 0 <= max 0 (q.2.1 0) := le_max_left _ _;dsimp only [sAl];nlinarith
lemma tzw {d : ℕ} (q : I × Sp (d + 1)) : sAl q <= 1 := by have ht0 : 0 <= (q.1 : ℝ) := q.1.2.1;have ht1 : (q.1 : ℝ) <= 1 := q.1.2.2;have h2 := (sCB q.2 0).2;have hm : max 0 (q.2.1 0) <= 1 := max_le (by norm_num) h2;dsimp only [sAl];nlinarith
def tze {d : ℕ} (q : I × Sp (d + 1)) : Sp (d + 1) :=
  if habs : |q.2.1 0| < 1 then
    sSp (sAl q) (tzv q) (tzw q) (tz4 q.2 habs)
  else if 0 <= q.2.1 0 then nP d else sP d
lemma tzt (d : ℕ) : Continuous (tze (d := d)) := by
  have hx0_cont : Continuous (λ q : I × Sp (d + 1) => q.2.1 0) :=
    (tzE (0 : Fin (d + 1))).comp cS
  have ht_cont : Continuous (λ q : I × Sp (d + 1) => (q.1 : ℝ)) :=
    cSV.comp cF
  have hα_cont : Continuous (sAl (d := d)) :=
    ((cC.sub ht_cont).mul (cC.max hx0_cont)).add
      (ht_cont.mul ((hx0_cont.add cC).div_const 2))
  refine cSM
    ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp (cPi λ i => ?_)) _
  cases i using Fin.cases with
  | zero =>
    have h0 : ∀ q : I × Sp (d + 1),(tze q).1 0 = 2 * sAl q - 1 := λ q => by
      simp only [tze]
      by_cases habs : |q.2.1 0| < 1
      . rw [dif_pos habs];rfl
      . rw [dif_neg habs];have hbd := sCB q.2 0
        by_cases hpos : 0 <= q.2.1 0
        . rw [if_pos hpos];have hx1 : q.2.1 0 = 1 := by rw [abs_of_nonneg hpos] at habs;linarith
          simp [nP,tz0,sAl,hx1];ring
        . rw [if_neg hpos];have hx1 : q.2.1 0 = -1 := by rw [abs_of_neg (not_le.mp hpos)] at habs;linarith
          simp [sP,tz0,sAl,hx1]
    exact ((cC.mul hα_cont).sub cC).congr λ q => (h0 q).symm
  | succ j =>
    rw [continuous_iff_continuousAt];intro q₀
    by_cases habs0 : |q₀.2.1 0| < 1
    . let Uopen : Set (I × Sp (d + 1)) := {q | |q.2.1 0| < 1};have hUopen : IsOpen Uopen := isOpen_lt (continuous_abs.comp hx0_cont) cC
      have heq_cont : Continuous (λ q : Uopen => tz4 q.1.2 q.2) :=
        tz5 _ _ λ k =>
          ((tzE k.succ).comp
            (cS.comp cSV)).div
            (Real.continuous_sqrt.comp (cC.sub ((hx0_cont.comp cSV).pow 2)))
            (λ q => by
              have hq : |q.1.2.1 0| < 1 := q.2;have hb := abs_lt.mp hq;exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith)))
      have hcont_U : Continuous (λ q : Uopen =>
          2 * Real.sqrt (sAl q.1 * (1 - sAl q.1)) * (tz4 q.1.2 q.2).1 j) :=
        (cC.mul (Real.continuous_sqrt.comp
          ((hα_cont.comp cSV).mul
            (cC.sub (hα_cont.comp cSV))))).mul
          ((tzE j).comp heq_cont)
      have hcon_on : ContinuousOn (λ q => (tze q).1 j.succ) Uopen := by
        rw [cDR]
        exact hcont_U.congr λ q => by
          change _ = (tze q.1).1 j.succ;have h : |q.1.2.1 0| < 1 := q.2;simp only [tze,dif_pos h];rfl
      exact hcon_on.continuousAt (hUopen.mem_nhds habs0)
    . have hval0 : (tze q₀).1 j.succ = 0 := by
        simp only [tze,dif_neg habs0]
        split_ifs <;> simp [nP,sP,tz0]
      change Filter.Tendsto (λ q => (tze q).1 j.succ) (nhds q₀) (nhds ((tze q₀).1 j.succ));rw [hval0]
      have hbound : ∀ q,|(tze q).1 j.succ| <= 2 * Real.sqrt (sAl q * (1 - sAl q)) := λ q => by
        simp only [tze]
        by_cases habs : |q.2.1 0| < 1
        . rw [dif_pos habs];change |2 * Real.sqrt (sAl q * (1 - sAl q)) * (tz4 q.2 habs).1 j| <= _;rw [abs_mul,abs_of_nonneg (by positivity)];nlinarith [sAC (tz4 q.2 habs) j,Real.sqrt_nonneg (sAl q * (1 - sAl q))]
        . rw [dif_neg habs];split_ifs <;> simp [nP,sP,tz0]
      have hαbd : sAl q₀ = 0 \/ sAl q₀ = 1 := by
        have hbd := sCB q₀.2 0
        by_cases hpos : 0 <= q₀.2.1 0
        . right;rw [abs_of_nonneg hpos] at habs0
          have hx1 : q₀.2.1 0 = 1 := by linarith
          simp [sAl,hx1]
        . left;rw [abs_of_neg (not_le.mp hpos)] at habs0
          have hx1 : q₀.2.1 0 = -1 := by linarith
          simp [sAl,hx1]
      have htend : Filter.Tendsto (λ q => 2 * Real.sqrt (sAl q * (1 - sAl q))) (nhds q₀) (nhds 0) := by
        have hc : ContinuousAt (λ q => 2 * Real.sqrt (sAl q * (1 - sAl q))) q₀ :=
          (cC.mul (Real.continuous_sqrt.comp (hα_cont.mul (cC.sub hα_cont)))).continuousAt
        rcases hαbd with h0 | h1
        . simpa [h0] using hc.tendsto
        . simpa [h1] using hc.tendsto
      exact tNd (by simpa using htend.neg) htend
        (λ q => (abs_le.mp (hbound q)).1) (λ q => (abs_le.mp (hbound q)).2)
def tzd
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀))
    (Q : I × IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) -> IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)))
    (q : I × IR G U) : IR G U :=
  if hp0 : q.2.1 v = 0 then tz1 G (erase_subset v U) a₀
  else
    have hcone : ∀ u,G.Adj v u -> q.2.1 u = 0 := λ u hadj =>
      (q.2.2.2.2.2 v u hadj).resolve_left hp0
    if hle : q.2.1 v <= 1 / 2 then
      have hlt : q.2.1 v < 1 := by linarith
      tz1 G (erase_subset v U) (H_A (⟨1 - 2 * q.2.1 v,⟨by linarith,by linarith [q.2.2.1 v]⟩⟩,
        tz1 G (lSE G U v) (Q (q.1,pTL G U v q.2 hcone hlt))))
    else if hlt : q.2.1 v < 1 then
      cCb G U v hv (2 * q.2.1 v - 1) (by linarith) (by linarith)
        (Q (q.1,pTL G U v q.2 hcone hlt))
    else tz2 G U v hv
lemma tzm
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀))
    (Q : I × IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) -> IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)))
    (hQ : Continuous Q) :
    Continuous (tzd G U v hv a₀ H_A Q) := by
  have : CompactSpace (IR G (U.erase v)) := tzr G (U.erase v);let D₁ : Set (I × IR G U) := {q | q.2.1 v = 0};let D₂ : Set (I × IR G U) := {q | ∀ u,G.Adj v u -> q.2.1 u = 0};have hD₁ : IsClosed D₁ := iCE ((cA v).comp (cSV.comp cS)) cC;have hD₂ : IsClosed D₂ := (tz9 G U v).preimage cS
  have hDcov : D₁ ∪ D₂ = Set.univ := Set.eq_univ_of_forall λ q => by
    by_cases h : q.2.1 v = 0
    . exact Or.inl h
    . exact Or.inr λ u hadj => (q.2.2.2.2.2 v u hadj).resolve_left h
  refine tzf hD₁ hD₂ hDcov ?_ ?_
  . rw [cDR]
    exact cC.congr λ q => by
      change tz1 G (erase_subset v U) a₀ = tzd G U v hv a₀ H_A Q q.1;have h : q.1.2.1 v = 0 := q.2;simp only [tzd,dif_pos h]
  . rw [cDR];let D₂a : Set D₂ := {q | q.1.2.1 v <= 1 / 2};let D₂b : Set D₂ := {q | 1 / 2 <= q.1.2.1 v}
    have hqv : Continuous (λ q : D₂ => q.1.2.1 v) :=
      (cA v).comp (cSV.comp (cS.comp cSV))
    have hD₂a : IsClosed D₂a := iCL hqv cC;have hD₂b : IsClosed D₂b := iCL cC hqv;have hD₂cov : D₂a ∪ D₂b = Set.univ := Set.eq_univ_of_forall λ q => le_total (q.1.2.1 v) (1 / 2);refine tzf hD₂a hD₂b hD₂cov ?_ ?_
    . rw [cDR];rw [continuous_iff_continuousAt];intro q₀
      by_cases hpos0 : 0 < q₀.1.1.2.1 v
      . let Uopen : Set D₂a := {q | 0 < q.1.1.2.1 v};have hUopen : IsOpen Uopen := isOpen_lt cC (hqv.comp cSV)
        have hproj_cont : Continuous (λ q : Uopen =>
            pTL G U v q.1.1.1.2 q.1.1.2 (by have h : q.1.1.1.2.1 v <= 1 / 2 := q.1.2;linarith)) := by
          refine cSM (cPi λ j => ?_) _
          by_cases hjv : j = v
          . simp only [if_pos hjv];exact cC
          . simp only [if_neg hjv]
            exact ((cA j).comp (cSV.comp (cS.comp
              (cSV.comp (cSV.comp cSV))))).div
              (cC.sub (hqv.comp (cSV.comp cSV)))
              (λ q => by have h : q.1.1.1.2.1 v <= 1 / 2 := q.1.2;linarith)
        have hτ_cont : Continuous (λ q : Uopen =>
            (⟨1 - 2 * q.1.1.1.2.1 v,⟨by have h : q.1.1.1.2.1 v <= 1 / 2 := q.1.2;linarith,by linarith [q.1.1.1.2.2.1 v]⟩⟩ : I)) :=
          cSM (cC.sub (cC.mul
            (hqv.comp (cSV.comp cSV)))) _
        have hcont_U : Continuous (λ q : Uopen =>
            tz1 G (erase_subset v U) (H_A (⟨1 - 2 * q.1.1.1.2.1 v,⟨by have h : q.1.1.1.2.1 v <= 1 / 2 := q.1.2;linarith,by linarith [q.1.1.1.2.2.1 v]⟩⟩,
              tz1 G (lSE G U v) (Q (q.1.1.1.1,pTL G U v q.1.1.1.2 q.1.1.2 (by have h : q.1.1.1.2.1 v <= 1 / 2 := q.1.2;linarith)))))) :=
          (tz1 G (erase_subset v U)).continuous.comp (H_A.continuous.comp
            (hτ_cont.prodMk ((tz1 G (lSE G U v)).continuous.comp (hQ.comp
              ((cF.comp (cSV.comp (cSV.comp cSV))).prodMk hproj_cont)))))
        have hcon_on : ContinuousOn (λ q : D₂a => tzd G U v hv a₀ H_A Q q.1.1) Uopen := by
          rw [cDR]
          exact hcont_U.congr λ q => by
            change _ = tzd G U v hv a₀ H_A Q q.1.1.1;have h1 : 0 < q.1.1.1.2.1 v := q.2;have h2 : q.1.1.1.2.1 v <= 1 / 2 := q.1.2;simp only [tzd,dif_neg (ne_of_gt h1),dif_pos h2]
        exact hcon_on.continuousAt (hUopen.mem_nhds hpos0)
      . have hp0 : q₀.1.1.2.1 v = 0 := le_antisymm (not_lt.mp hpos0) (q₀.1.1.2.2.1 v)
        let τ : D₂a -> I := λ q =>
          ⟨1 - 2 * q.1.1.2.1 v,⟨by have h : q.1.1.2.1 v <= 1 / 2 := q.2;linarith,by linarith [q.1.1.2.2.1 v]⟩⟩
        have hτ : Continuous τ := cSM
          (cC.sub (cC.mul (hqv.comp cSV))) _
        have hτ0 : τ q₀ = 1 := tz8 (by change 1 - 2 * q₀.1.1.2.1 v = 1;linarith)
        exact tz6
          (λ r : I × IR G (U.erase v) => tz1 G (erase_subset v U) (H_A r))
          ((tz1 G (erase_subset v U)).continuous.comp H_A.continuous)
          (tz1 G (erase_subset v U) a₀) (λ a => by rw [H_A.apply_one];rfl)
          τ hτ q₀ hτ0 (λ q : D₂a => tzd G U v hv a₀ H_A Q q.1.1) λ q => by
            have hle : q.1.1.2.1 v <= 1 / 2 := q.2;simp only [tzd]
            by_cases hq0 : q.1.1.2.1 v = 0
            . left;rw [dif_pos hq0]
            . right;rw [dif_neg hq0,dif_pos hle];exact ⟨_,rfl⟩
    . rw [cDR];refine cSM (cPi λ i => ?_) _
      have heq_b : ∀ q : D₂b,(tzd G U v hv a₀ H_A Q q.1.1).1 i =
          if i = v then 2 * q.1.1.2.1 v - 1
          else if hlt : q.1.1.2.1 v < 1 then
            (2 - 2 * q.1.1.2.1 v) * (Q (q.1.1.1,pTL G U v q.1.1.2 q.1.2 hlt)).1 i
          else 0 := λ q => by
        have hge : 1 / 2 <= q.1.1.2.1 v := q.2;have hne0 : q.1.1.2.1 v ≠ 0 := by linarith
        simp only [tzd,dif_neg hne0]
        by_cases hle : q.1.1.2.1 v <= 1 / 2
        . have heq : q.1.1.2.1 v = 1 / 2 := le_antisymm hle hge;have hlt : q.1.1.2.1 v < 1 := by linarith
          rw [dif_pos hle]
          have ht0 : (⟨1 - 2 * q.1.1.2.1 v,⟨by linarith,by linarith [q.1.1.2.2.1 v]⟩⟩ : I) = 0 :=
            tz8 (by change 1 - 2 * q.1.1.2.1 v = 0;linarith)
          rw [ht0,H_A.apply_zero]
          by_cases hiv : i = v
          . simp only [if_pos hiv];subst hiv;exact ((Q _).2.2.2.1 i (by simp)).trans (by linarith)
          . simp only [if_neg hiv,dif_pos hlt,ContinuousMap.id_apply,tz1]
            exact (one_mul _).symm.trans (congrArg (· * _) (by linarith))
        . rw [dif_neg hle]
          by_cases hlt : q.1.1.2.1 v < 1
          . rw [dif_pos hlt];dsimp only [cCb]
            by_cases hiv : i = v
            . simp only [if_pos hiv]
            . simp only [if_neg hiv,dif_pos hlt];ring
          . rw [dif_neg hlt];have hv1 : q.1.1.2.1 v = 1 := le_antisymm (tzD q.1.1.2 v) (not_lt.mp hlt);dsimp only [tz2]
            by_cases hiv : i = v
            . simp only [if_pos hiv];rw [hv1];norm_num
            . simp only [if_neg hiv,dif_neg hlt]
      refine Continuous.congr ?_ (λ q => (heq_b q).symm)
      by_cases hiv : i = v
      . simp only [if_pos hiv];exact (cC.mul (hqv.comp cSV)).sub cC
      . simp only [if_neg hiv];rw [continuous_iff_continuousAt];intro q₀
        by_cases hlt0 : q₀.1.1.2.1 v < 1
        . let Uopen : Set D₂b := {q | q.1.1.2.1 v < 1};have hUopen : IsOpen Uopen := isOpen_lt (hqv.comp cSV) cC
          have hproj_cont : Continuous (λ q : Uopen => pTL G U v q.1.1.1.2 q.1.1.2 q.2) := by
            refine cSM (cPi λ j => ?_) _
            by_cases hjv : j = v
            . simp only [if_pos hjv];exact cC
            . simp only [if_neg hjv]
              exact ((cA j).comp (cSV.comp (cS.comp
                (cSV.comp (cSV.comp cSV))))).div
                (cC.sub (hqv.comp (cSV.comp cSV)))
                (λ q => by have h : q.1.1.1.2.1 v < 1 := q.2;linarith)
          have hcont_U : Continuous (λ q : Uopen =>
              (2 - 2 * q.1.1.1.2.1 v) * (Q (q.1.1.1.1,pTL G U v q.1.1.1.2 q.1.1.2 q.2)).1 i) :=
            (cC.sub (cC.mul (hqv.comp (cSV.comp cSV)))).mul
              ((cA i).comp (cSV.comp (hQ.comp
                ((cF.comp (cSV.comp (cSV.comp cSV))).prodMk hproj_cont))))
          have hcon_on : ContinuousOn (λ q : D₂b =>
              if hlt : q.1.1.2.1 v < 1 then
                (2 - 2 * q.1.1.2.1 v) * (Q (q.1.1.1,pTL G U v q.1.1.2 q.1.2 hlt)).1 i
              else 0) Uopen := by
            rw [cDR]
            exact hcont_U.congr λ q => by
              have hlt : q.1.1.1.2.1 v < 1 := q.2;simp only [Set.domRestrict_apply,dif_pos hlt]
          exact hcon_on.continuousAt (hUopen.mem_nhds hlt0)
        . have hv1 : q₀.1.1.2.1 v = 1 := le_antisymm (tzD q₀.1.1.2 v) (not_lt.mp hlt0);rw [ContinuousAt,dif_neg hlt0]
          have h0le : ∀ q : D₂b,0 <= if hlt : q.1.1.2.1 v < 1 then
              (2 - 2 * q.1.1.2.1 v) * (Q (q.1.1.1,pTL G U v q.1.1.2 q.1.2 hlt)).1 i else 0 := λ q => by
            split_ifs with hlt
            . exact mul_nonneg (by linarith) ((Q _).2.1 i)
            . exact le_rfl
          have hle2 : ∀ q : D₂b,(if hlt : q.1.1.2.1 v < 1 then
              (2 - 2 * q.1.1.2.1 v) * (Q (q.1.1.1,pTL G U v q.1.1.2 q.1.2 hlt)).1 i else 0) ≤
              2 - 2 * q.1.1.2.1 v := λ q => by
            have hq1 := tzD q.1.1.2 v
            split_ifs with hlt
            . nlinarith [tzD (Q (q.1.1.1,pTL G U v q.1.1.2 q.1.2 hlt)) i]
            . linarith
          have htend : Filter.Tendsto (λ q : D₂b => (2 : ℝ) - 2 * q.1.1.2.1 v) (nhds q₀) (nhds 0) := by
            have hc : ContinuousAt (λ q : D₂b => (2 : ℝ) - 2 * q.1.1.2.1 v) q₀ :=
              continuousAt_const.sub (continuousAt_const.mul (hqv.comp cSV).continuousAt)
            simpa [hv1] using hc.tendsto
          exact tNd tendsto_const_nhds htend h0le hle2
def tzi
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀))
    (q : I × IR G U) : IR G U :=
  if hp0 : q.2.1 v = 0 then
    tz1 G (erase_subset v U) (H_A (⟨1 - (q.1 : ℝ),⟨by linarith [q.1.2.2],by linarith [q.1.2.1]⟩⟩,
      ⟨q.2.1,q.2.2.1,q.2.2.2.1,λ i hi => by
        by_cases hiv : i = v
        . exact hiv ▸ hp0
        . exact q.2.2.2.2.1 i λ hiU => hi (mem_erase.mpr ⟨hiv,hiU⟩),q.2.2.2.2.2⟩))
  else
    have hcone : ∀ u,G.Adj v u -> q.2.1 u = 0 := λ u hadj =>
      (q.2.2.2.2.2 v u hadj).resolve_left hp0
    if hle : 2 * q.2.1 v <= 1 - (q.1 : ℝ) then
      have hlt : q.2.1 v < 1 := by linarith [q.1.2.1]
      tz1 G (erase_subset v U) (H_A (⟨(1 - (q.1 : ℝ)) - 2 * q.2.1 v,⟨by linarith,by linarith [q.1.2.1,q.2.2.1 v]⟩⟩,
        tz1 G (lSE G U v) (pTL G U v q.2 hcone hlt)))
    else
      ⟨λ i => if i = v then (2 * q.2.1 v - (1 - (q.1 : ℝ))) / (1 + (q.1 : ℝ))
                else (2 / (1 + (q.1 : ℝ))) * q.2.1 i,
        λ i => by
          have ht0 : 0 <= (q.1 : ℝ) := q.1.2.1;have hdpos : (0 : ℝ) < 1 + (q.1 : ℝ) := by linarith
          have hgt : 1 - (q.1 : ℝ) < 2 * q.2.1 v := not_le.mp hle;dsimp only
          split_ifs
          . exact div_nonneg (by linarith) (le_of_lt hdpos)
          . exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hdpos)) (q.2.2.1 i),
        by
          have ht0 : 0 <= (q.1 : ℝ) := q.1.2.1;have hdpos : (0 : ℝ) < 1 + (q.1 : ℝ) := by linarith
          have hsum_er : ∑ i ∈ univ.erase v,q.2.1 i = 1 - q.2.1 v := by have h := add_sum_erase univ q.2.1 (mem_univ v);rw [q.2.2.2.1] at h;linarith
          rw [← add_sum_erase _ _ (mem_univ v)]
          have hsum2 : ∑ x ∈ univ.erase v,(if x = v then (2 * q.2.1 v - (1 - (q.1 : ℝ))) / (1 + (q.1 : ℝ))
              else (2 / (1 + (q.1 : ℝ))) * q.2.1 x) = (2 / (1 + (q.1 : ℝ))) * (1 - q.2.1 v) := by
            rw [← hsum_er,mul_sum];refine sum_congr rfl λ x hx => by simp [(mem_erase.mp hx).1]
          rw [hsum2];simp only [↓reduceIte];have hne : (1 : ℝ) + (q.1 : ℝ) ≠ 0 := ne_of_gt hdpos
          field_simp;ring,
        λ i hi => by
          have hiv : i ≠ v := λ h => hi (h ▸ hv);simp only [if_neg hiv,q.2.2.2.2.1 i hi,mul_zero],
        λ i j hadj => by
          by_cases hiv : i = v
          . subst hiv;right;have hjv : j ≠ i := G.ne_of_adj hadj.symm;simp only [if_neg hjv,hcone j hadj,mul_zero]
          . by_cases hjv : j = v
            . subst hjv;left;simp only [if_neg hiv,hcone i hadj.symm,mul_zero]
            . simp only [if_neg hiv,if_neg hjv];rcases q.2.2.2.2.2 i j hadj with h | h
              . exact Or.inl (by rw [h,mul_zero])
              . exact Or.inr (by rw [h,mul_zero])⟩
lemma tzs
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀)) :
    Continuous (tzi G U v hv a₀ H_A) := by
  let D₁ : Set (I × IR G U) := {q | q.2.1 v = 0};let D₂ : Set (I × IR G U) := {q | ∀ u,G.Adj v u -> q.2.1 u = 0};have hD₁ : IsClosed D₁ := iCE ((cA v).comp (cSV.comp cS)) cC;have hD₂ : IsClosed D₂ := (tz9 G U v).preimage cS
  have hDcov : D₁ ∪ D₂ = Set.univ := Set.eq_univ_of_forall λ q => by
    by_cases h : q.2.1 v = 0
    . exact Or.inl h
    . exact Or.inr λ u hadj => (q.2.2.2.2.2 v u hadj).resolve_left h
  refine tzf hD₁ hD₂ hDcov ?_ ?_
  . rw [cDR]
    have hτ : Continuous (λ q : D₁ =>
        (⟨1 - (q.1.1 : ℝ),⟨by linarith [q.1.1.2.2],by linarith [q.1.1.2.1]⟩⟩ : I)) :=
      cSM (cC.sub (cSV.comp (cF.comp cSV))) _
    have ha : Continuous (λ q : D₁ =>
        (⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,λ i hi => by
          by_cases hiv : i = v
          . exact hiv ▸ q.2
          . exact q.1.2.2.2.2.1 i λ hiU => hi (mem_erase.mpr ⟨hiv,hiU⟩),
          q.1.2.2.2.2.2⟩ : IR G (U.erase v))) :=
      cSM (cSV.comp (cS.comp cSV)) _
    exact ((tz1 G (erase_subset v U)).continuous.comp (H_A.continuous.comp (hτ.prodMk ha))).congr λ q => by
      change _ = tzi G U v hv a₀ H_A q.1;have h : q.1.2.1 v = 0 := q.2;simp only [tzi,dif_pos h];rfl
  . rw [cDR];let D₂a : Set D₂ := {q | 2 * q.1.2.1 v <= 1 - (q.1.1 : ℝ)};let D₂b : Set D₂ := {q | 1 - (q.1.1 : ℝ) <= 2 * q.1.2.1 v}
    have hqv : Continuous (λ q : D₂ => q.1.2.1 v) :=
      (cA v).comp (cSV.comp (cS.comp cSV))
    have hqt : Continuous (λ q : D₂ => (q.1.1 : ℝ)) :=
      cSV.comp (cF.comp cSV)
    have hD₂a : IsClosed D₂a := iCL (cC.mul hqv) (cC.sub hqt);have hD₂b : IsClosed D₂b := iCL (cC.sub hqt) (cC.mul hqv);have hD₂cov : D₂a ∪ D₂b = Set.univ := Set.eq_univ_of_forall λ q => le_total (2 * q.1.2.1 v) (1 - (q.1.1 : ℝ));refine tzf hD₂a hD₂b hD₂cov ?_ ?_
    . rw [cDR]
      have hproj_cont : Continuous (λ q : D₂a =>
          pTL G U v q.1.1.2 q.1.2 (by have h : 2 * q.1.1.2.1 v <= 1 - (q.1.1.1 : ℝ) := q.2;linarith [q.1.1.1.2.1])) := by
        refine cSM (cPi λ j => ?_) _
        by_cases hjv : j = v
        . simp only [if_pos hjv];exact cC
        . simp only [if_neg hjv]
          exact ((cA j).comp (cSV.comp (cS.comp
            (cSV.comp cSV)))).div
            (cC.sub (hqv.comp cSV))
            (λ q => by have h : 2 * q.1.1.2.1 v <= 1 - (q.1.1.1 : ℝ) := q.2;linarith [q.1.1.1.2.1])
      have hτ_cont : Continuous (λ q : D₂a =>
          (⟨(1 - (q.1.1.1 : ℝ)) - 2 * q.1.1.2.1 v,
            ⟨by have h : 2 * q.1.1.2.1 v <= 1 - (q.1.1.1 : ℝ) := q.2;linarith,by linarith [q.1.1.1.2.1,q.1.1.2.2.1 v]⟩⟩ : I)) :=
        cSM ((cC.sub (hqt.comp cSV)).sub
          (cC.mul (hqv.comp cSV))) _
      exact ((tz1 G (erase_subset v U)).continuous.comp (H_A.continuous.comp
        (hτ_cont.prodMk ((tz1 G (lSE G U v)).continuous.comp hproj_cont)))).congr λ q => by
          change _ = tzi G U v hv a₀ H_A q.1.1;have hle : 2 * q.1.1.2.1 v <= 1 - (q.1.1.1 : ℝ) := q.2;simp only [tzi]
          by_cases hp0 : q.1.1.2.1 v = 0
          . rw [dif_pos hp0]
            exact congrArg (tz1 G (erase_subset v U))
              (congrArg H_A (Prod.ext (tz8 (by
                change (1 - (q.1.1.1 : ℝ)) - 2 * q.1.1.2.1 v = 1 - (q.1.1.1 : ℝ);linarith))
                (tz8 (funext λ j => by
                  change (if j = v then 0 else q.1.1.2.1 j / (1 - q.1.1.2.1 v)) = q.1.1.2.1 j
                  by_cases hjv : j = v
                  . rw [if_pos hjv];exact hjv ▸ hp0.symm
                  . rw [if_neg hjv,hp0,sub_zero,div_one]))))
          . rw [dif_neg hp0,dif_pos hle];rfl
    . rw [cDR]
      have hrat : Continuous (λ q : D₂b => λ i : Fin n =>
          if i = v then (2 * q.1.1.2.1 v - (1 - (q.1.1.1 : ℝ))) / (1 + (q.1.1.1 : ℝ))
          else (2 / (1 + (q.1.1.1 : ℝ))) * q.1.1.2.1 i) :=
        cPi λ i => by
          by_cases hiv : i = v
          . simp only [if_pos hiv]
            exact ((cC.mul (hqv.comp cSV)).sub
              (cC.sub (hqt.comp cSV))).div
              (cC.add (hqt.comp cSV))
              (λ q => by linarith [q.1.1.1.2.1])
          . simp only [if_neg hiv]
            exact (cC.div (cC.add (hqt.comp cSV))
              (λ q => by show (1 : ℝ) + (q.1.1.1 : ℝ) ≠ 0;have ht0 : 0 <= (q.1.1.1 : ℝ) := q.1.1.1.2.1;linarith)).mul
              ((cA i).comp (cSV.comp (cS.comp
                (cSV.comp cSV))))
      refine cSM (hrat.congr λ q => ?_) _;have hge : 1 - (q.1.1.1 : ℝ) <= 2 * q.1.1.2.1 v := q.2;ext i;change _ = (tzi G U v hv a₀ H_A q.1.1).1 i;simp only [tzi]
      by_cases hp0 : q.1.1.2.1 v = 0
      . rw [dif_pos hp0];have ht1 : (q.1.1.1 : ℝ) = 1 := le_antisymm q.1.1.1.2.2 (by linarith)
        have hτ0 : (⟨1 - (q.1.1.1 : ℝ),⟨by linarith [q.1.1.1.2.2],by linarith [q.1.1.1.2.1]⟩⟩ : I) = 0 :=
          tz8 (by change 1 - (q.1.1.1 : ℝ) = 0;linarith)
        rw [hτ0,H_A.apply_zero];dsimp only [tz1,ContinuousMap.id_apply]
        by_cases hiv : i = v
        . simp only [if_pos hiv];rw [hiv]
          have hnum : (2 * q.1.1.2.1 v - (1 - (q.1.1.1 : ℝ))) / (1 + (q.1.1.1 : ℝ)) = 0 := by rw [hp0,ht1];norm_num
          exact hnum.trans hp0.symm
        . simp only [if_neg hiv];have h2 : (2 : ℝ) / (1 + (q.1.1.1 : ℝ)) = 1 := by rw [ht1];norm_num
          exact (congrArg (· * q.1.1.2.1 i) h2).trans (one_mul _)
      . rw [dif_neg hp0]
        by_cases hle : 2 * q.1.1.2.1 v <= 1 - (q.1.1.1 : ℝ)
        . rw [dif_pos hle];have heq : 2 * q.1.1.2.1 v = 1 - (q.1.1.1 : ℝ) := le_antisymm hle hge
          have hτ0 : (⟨(1 - (q.1.1.1 : ℝ)) - 2 * q.1.1.2.1 v,
              ⟨by linarith,by linarith [q.1.1.1.2.1,q.1.1.2.2.1 v]⟩⟩ : I) = 0 :=
            tz8 (by change (1 - (q.1.1.1 : ℝ)) - 2 * q.1.1.2.1 v = 0;linarith)
          rw [hτ0,H_A.apply_zero]
          change (if i = v then (2 * q.1.1.2.1 v - (1 - (q.1.1.1 : ℝ))) / (1 + (q.1.1.1 : ℝ))
                  else (2 / (1 + (q.1.1.1 : ℝ))) * q.1.1.2.1 i) =
            (if i = v then 0 else q.1.1.2.1 i / (1 - q.1.1.2.1 v))
          by_cases hiv : i = v
          . simp only [if_pos hiv]
            have hnum : (2 * q.1.1.2.1 v - (1 - (q.1.1.1 : ℝ))) / (1 + (q.1.1.1 : ℝ)) = 0 := by rw [heq,sub_self,zero_div]
            exact hnum
          . simp only [if_neg hiv];have hne1 : (1 : ℝ) + (q.1.1.1 : ℝ) ≠ 0 := by have ht0 : 0 <= (q.1.1.1 : ℝ) := q.1.1.1.2.1;linarith
            have hne2 : (1 : ℝ) - q.1.1.2.1 v ≠ 0 := by have ht0 : 0 <= (q.1.1.1 : ℝ) := q.1.1.1.2.1;linarith
            have hfrac : (2 : ℝ) / (1 + (q.1.1.1 : ℝ)) = 1 / (1 - q.1.1.2.1 v) := by field_simp;linarith
            rw [hfrac];ring
        . rw [dif_neg hle]
end SuspConstructions
def tzq {n : ℕ} (G : SG n) (U : FS n) (v : Fin n)
    (hv : v ∈ U) (d : ℕ) (_hd : 1 <= d)
    (a₀ : IR G (U.erase v))
    (H_A : (ContinuousMap.id (IR G (U.erase v))).Homotopy (ContinuousMap.const (IR G (U.erase v)) a₀))
    (e : IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) ≃ₕ Sp d) :
    SuspGluing G U v hv d a₀ H_A := by
  let f : C(IR G U,Sp (d + 1)) := ⟨tzh G U v d e,tzz G U v d e⟩;let g : C(Sp (d + 1),IR G U) := ⟨tzj G U v hv d a₀ H_A e,tzy G U v hv d a₀ H_A e⟩;let R := Classical.choice e.right_inv;let Q := Classical.choice e.left_inv
  let collapseLower : C(Sp (d + 1),Sp (d + 1)) :=
    ⟨λ x => tza R (1,x),(tzn R R.continuous).comp (cC.prodMk cId)⟩
  let hM1 : (f.comp g).Homotopy collapseLower := {
    toFun := tza R
    continuous_toFun := tzn R R.continuous
    map_zero_left := λ x => by
      change tza R (0,x) = tzh G U v d e (tzj G U v hv d a₀ H_A e x)
      by_cases hx0 : x.1 0 <= 0
      . rw [tza,dif_pos hx0]
        by_cases h0 : 0 <= x.1 0
        . have hxeq : x.1 0 = 0 := le_antisymm hx0 h0;rw [tzj,dif_pos h0,dif_pos (by linarith : x.1 0 < 1)]
          have hcv : (cCb G U v hv (x.1 0) h0 (by linarith)
              (e.invFun (tz4 x (abs_lt.mpr ⟨by linarith,by linarith⟩)))).1 v = 0 := by
            simp [cCb,hxeq]
          rw [tzh,dif_pos hcv]
        . rw [tzj,dif_neg h0]
          by_cases hgt : -1 < x.1 0
          . rw [dif_pos hgt]
            have hcv : (tz1 G (erase_subset v U)
                (H_A (⟨-x.1 0,⟨by linarith,by linarith [(sCB x 0).1]⟩⟩,
                  tz1 G (lSE G U v)
                    (e.invFun (tz4 x (abs_lt.mpr ⟨hgt,by linarith⟩)))))).1 v = 0 :=
              (H_A _).2.2.2.1 v (by simp)
            rw [tzh,dif_pos hcv]
          . rw [dif_neg hgt];have hcv : (tz1 G (erase_subset v U) a₀).1 v = 0 := a₀.2.2.2.1 v (by simp);rw [tzh,dif_pos hcv]
      . have hpos : 0 < x.1 0 := not_le.mp hx0;rw [tza,dif_neg hx0,tzj,dif_pos (le_of_lt hpos)]
        by_cases hlt : x.1 0 < 1
        . rw [dif_pos hlt,dif_pos hlt]
          have hcv : (cCb G U v hv (x.1 0) (le_of_lt hpos) (le_of_lt hlt)
              (e.invFun (tz4 x (abs_lt.mpr ⟨by linarith,hlt⟩)))).1 v = x.1 0 := by simp [cCb]
          rw [tzh,dif_neg (by rw [hcv];exact ne_of_gt hpos),dif_pos (by rw [hcv];exact hlt)]
          have hproj_eq : ∀ hc hl,pTL G U v
              (cCb G U v hv (x.1 0) (le_of_lt hpos) (le_of_lt hlt)
                (e.invFun (tz4 x (abs_lt.mpr ⟨by linarith,hlt⟩)))) hc hl =
              e.invFun (tz4 x (abs_lt.mpr ⟨by linarith,hlt⟩)) := λ hc hl => by
            apply tz8;ext i;dsimp only [pTL,cCb]
            by_cases hiv : i = v
            . simp only [if_pos hiv];subst hiv;exact ((e.invFun _).2.2.2.1 i (by simp)).symm
            . simp only [if_neg hiv,↓reduceIte];have hne : (1 : ℝ) - x.1 0 ≠ 0 := by linarith
              field_simp
          dsimp only;rw [hproj_eq,R.apply_zero];apply tz8;ext i
          cases i using Fin.cases with
          | zero => simp [sSp,tz0,cCb]
          | succ j => simp [sSp,tz0,cCb]
        . rw [dif_neg hlt,dif_neg hlt];have hbv : (tz2 G U v hv).1 v = 1 := by simp [tz2]
          rw [tzh,dif_neg (by rw [hbv];norm_num),dif_neg (by rw [hbv];norm_num)]
    map_one_left := λ _ => rfl }
  let hM2 : collapseLower.Homotopy (ContinuousMap.id (Sp (d + 1))) := {
    toFun := tze
    continuous_toFun := tzt d
    map_zero_left := λ x => by
      change tze (0,x) = tza R (1,x);simp only [tze,tza];have hαz : sAl (0,x) = max 0 (x.1 0) := by simp [sAl]
      by_cases habs : |x.1 0| < 1
      . rw [dif_pos habs]
        by_cases hx0 : x.1 0 <= 0
        . rw [dif_pos hx0];apply tz8;ext i
          cases i using Fin.cases with
          | zero => simp [sSp,sP,tz0,hαz,max_eq_left hx0]
          | succ j => simp [sSp,sP,tz0,hαz,max_eq_left hx0]
        . have hpos : 0 < x.1 0 := not_le.mp hx0;have hlt : x.1 0 < 1 := (abs_lt.mp habs).2;rw [dif_neg hx0,dif_pos hlt,R.apply_one];apply tz8;ext i
          cases i using Fin.cases with
          | zero => simp [sSp,tz0,hαz,max_eq_right (le_of_lt hpos)]
          | succ j => simp [sSp,tz0,hαz,max_eq_right (le_of_lt hpos)]
      . rw [dif_neg habs]
        by_cases hx0 : x.1 0 <= 0
        . rw [dif_pos hx0];have hneg : ¬ 0 <= x.1 0 := λ h0 => habs (by rw [le_antisymm hx0 h0];norm_num);rw [if_neg hneg]
        . rw [dif_neg hx0,if_pos (le_of_lt (not_le.mp hx0))];have hge1 : ¬ x.1 0 < 1 := λ hlt => habs (abs_lt.mpr ⟨by linarith [not_le.mp hx0],hlt⟩);rw [dif_neg hge1]
    map_one_left := λ x => by
      change tze (1,x) = x;simp only [tze];have hα1' : sAl (1,x) = (x.1 0 + 1) / 2 := by simp [sAl]
      by_cases habs : |x.1 0| < 1
      . rw [dif_pos habs];apply tz8;ext i
        cases i using Fin.cases with
        | zero => simp [sSp,tz0,hα1'];ring
        | succ j =>
          change 2 * Real.sqrt (sAl (1,x) * (1 - sAl (1,x))) *
            (x.1 j.succ / Real.sqrt (1 - (x.1 0) ^ 2)) = x.1 j.succ
          rw [hα1'];have hpos : 0 < 1 - (x.1 0) ^ 2 := by have hb := abs_lt.mp habs;nlinarith
          have hsq : 2 * Real.sqrt ((x.1 0 + 1) / 2 * (1 - (x.1 0 + 1) / 2)) =
              Real.sqrt (1 - (x.1 0) ^ 2) := by
            rw [show (x.1 0 + 1) / 2 * (1 - (x.1 0 + 1) / 2) = (1 - (x.1 0) ^ 2) / 4 by ring,
                Real.sqrt_div (le_of_lt hpos),show (4 : ℝ) = 2 ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
            ring
          rw [hsq];have hne : Real.sqrt (1 - (x.1 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
          field_simp
      . rw [dif_neg habs];have hbd := sCB x 0
        have hrest : ∀ j : Fin d,x.1 j.succ = 0 := λ j => by
          have hsum := (tz3 x.1).mp x.2;rw [Fin.sum_univ_succ] at hsum
          have hx0sq : (x.1 0) ^ 2 = 1 := by have hge : 1 <= |x.1 0| := not_lt.mp habs;have hle : |x.1 0| <= 1 := sAC x 0;rw [← sq_abs,le_antisymm hle hge,one_pow]
          have hrem0 : ∑ k : Fin d,(x.1 k.succ) ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (λ k _ => sq_nonneg (x.1 k.succ))).mp hrem0 j (mem_univ j))
        by_cases hpos : 0 <= x.1 0
        . rw [if_pos hpos];have hx1 : x.1 0 = 1 := by rw [abs_of_nonneg hpos] at habs;linarith
          apply tz8;ext i
          cases i using Fin.cases with
          | zero => simp [nP,tz0,hx1]
          | succ j => simp [nP,tz0,hrest j]
        . rw [if_neg hpos];have hx1 : x.1 0 = -1 := by rw [abs_of_neg (not_le.mp hpos)] at habs;linarith
          apply tz8;ext i
          cases i using Fin.cases with
          | zero => simp [sP,tz0,hx1]
          | succ j => simp [sP,tz0,hrest j] }
  let midMap : C(IR G U,IR G U) :=
    ⟨λ p => tzd G U v hv a₀ H_A Q (1,p),
     (tzm G U v hv a₀ H_A Q Q.continuous).comp (cC.prodMk cId)⟩
  let hN1 : (g.comp f).Homotopy midMap := {
    toFun := tzd G U v hv a₀ H_A Q
    continuous_toFun := tzm G U v hv a₀ H_A Q Q.continuous
    map_zero_left := λ p => by
      change tzd G U v hv a₀ H_A Q (0,p) = tzj G U v hv d a₀ H_A e (tzh G U v d e p)
      by_cases hp0 : p.1 v = 0
      . rw [tzd,dif_pos hp0,tzh,dif_pos hp0,tzj];have hs0 : (sP d).1 0 = -1 := by simp [sP,tz0]
        rw [dif_neg (by rw [hs0];norm_num : ¬ (0 : ℝ) <= (sP d).1 0),
            dif_neg (by rw [hs0];norm_num : ¬ (-1 : ℝ) < (sP d).1 0)]
      . rw [tzd,dif_neg hp0,tzh,dif_neg hp0]
        by_cases hlt : p.1 v < 1
        . rw [dif_pos hlt]
          have hfx0 : (sSp (p.1 v) (p.2.1 v) (le_of_lt hlt)
              (e.toFun (pTL G U v p (λ u hadj => (p.2.2.2.2 v u hadj).resolve_left hp0) hlt))).1 0 =
              2 * p.1 v - 1 := rfl
          have hposv : 0 < p.1 v := lt_of_le_of_ne (p.2.1 v) (Ne.symm hp0)
          by_cases hle : p.1 v <= 1 / 2
          . rw [dif_pos hle,tzj]
            by_cases heq : p.1 v = 1 / 2
            . rw [dif_pos (by rw [hfx0];linarith),dif_pos (by rw [hfx0];linarith)]
              have ht0 : (⟨1 - 2 * p.1 v,⟨by linarith,by linarith [p.2.1 v]⟩⟩ : I) = 0 :=
                tz8 (by change 1 - 2 * p.1 v = 0;linarith)
              have heqp := tzg (p.1 v) hposv hlt
                (e.toFun (pTL G U v p (λ u hadj => (p.2.2.2.2 v u hadj).resolve_left hp0) hlt))
                (abs_lt.mpr ⟨by rw [hfx0];linarith,by rw [hfx0];linarith⟩)
              dsimp only;rw [ht0,H_A.apply_zero,Q.apply_zero];apply tz8;ext i;dsimp only [cCb,tz1,ContinuousMap.id_apply]
              by_cases hiv : i = v
              . simp only [if_pos hiv];rw [hiv,hfx0,heq];norm_num;exact (e.invFun _).2.2.2.1 v (by simp)
              . simp only [if_neg hiv];rw [show (1 : ℝ) - (sSp (p.1 v) (p.2.1 v) (le_of_lt hlt) _).1 0 = 1 by rw [hfx0,heq];norm_num,one_mul]
                exact congrFun (congrArg Subtype.val (congrArg e.invFun heqp.symm)) i
            . have hlt2 : p.1 v < 1 / 2 := lt_of_le_of_ne hle heq
              have heqp := tzg (p.1 v) hposv hlt
                (e.toFun (pTL G U v p (λ u hadj => (p.2.2.2.2 v u hadj).resolve_left hp0) hlt))
                (abs_lt.mpr ⟨by rw [hfx0];linarith,by rw [hfx0];linarith⟩)
              rw [dif_neg (by rw [hfx0];linarith),dif_pos (by rw [hfx0];linarith)];dsimp only;rw [Q.apply_zero]
              congr 1;exact congrArg H_A (Prod.ext (tz8 (by
                change 1 - 2 * p.1 v = -(sSp (p.1 v) _ _ _).1 0;rw [hfx0];ring))
                (congrArg (tz1 G (lSE G U v)) (congrArg e.invFun heqp.symm)))
          . rw [dif_neg hle,dif_pos hlt,tzj,dif_pos (by rw [hfx0];linarith),dif_pos (by rw [hfx0];linarith)]
            have heqp := tzg (p.1 v) hposv hlt
              (e.toFun (pTL G U v p (λ u hadj => (p.2.2.2.2 v u hadj).resolve_left hp0) hlt))
              (abs_lt.mpr ⟨by rw [hfx0];linarith,by rw [hfx0];linarith⟩)
            dsimp only;rw [Q.apply_zero];apply tz8;ext i;dsimp only [cCb]
            by_cases hiv : i = v
            . simp only [if_pos hiv];exact hfx0.symm
            . simp only [if_neg hiv];rw [show (1 : ℝ) - (sSp (p.1 v) (p.2.1 v) (le_of_lt hlt) _).1 0 = 1 - (2 * p.1 v - 1) by rw [hfx0]]
              exact congrArg ((1 - (2 * p.1 v - 1)) * ·)
                (congrFun (congrArg Subtype.val (congrArg e.invFun heqp.symm)) i)
        . rw [dif_neg hlt,dif_neg (by linarith : ¬ p.1 v <= 1 / 2),dif_neg hlt,tzj];have hn0 : (nP d).1 0 = 1 := by simp [nP,tz0]
          rw [dif_pos (by rw [hn0];norm_num : (0 : ℝ) <= (nP d).1 0),
              dif_neg (by rw [hn0];norm_num : ¬ (nP d).1 0 < 1)]
    map_one_left := λ _ => rfl }
  let hN2 : midMap.Homotopy (ContinuousMap.id (IR G U)) := {
    toFun := tzi G U v hv a₀ H_A
    continuous_toFun := tzs G U v hv a₀ H_A
    map_zero_left := λ p => by
      change tzi G U v hv a₀ H_A (0,p) = tzd G U v hv a₀ H_A Q (1,p);simp only [tzi,tzd]
      by_cases hp0 : p.1 v = 0
      . rw [dif_pos hp0,dif_pos hp0];have h1 : (⟨1 - ((0 : I) : ℝ),⟨by norm_num,by norm_num⟩⟩ : I) = 1 := tz8 (by simp)
        rw [h1,H_A.apply_one];rfl
      . rw [dif_neg hp0,dif_neg hp0]
        by_cases hle : p.1 v <= 1 / 2
        . have hle2 : 2 * p.1 v <= 1 - ((0 : I) : ℝ) := by simp;linarith
          rw [dif_pos hle2,dif_pos hle,Q.apply_one]
          congr 1;apply congrArg H_A
          refine Prod.ext (tz8 ?_) rfl;change (1 - ((0 : I) : ℝ)) - 2 * p.1 v = 1 - 2 * p.1 v;simp
        . have hle2 : ¬ 2 * p.1 v <= 1 - ((0 : I) : ℝ) := by simp;linarith
          rw [dif_neg hle2,dif_neg hle]
          by_cases hlt : p.1 v < 1
          . rw [dif_pos hlt,Q.apply_one];apply tz8;ext i;dsimp only [cCb,pTL,ContinuousMap.id_apply]
            split_ifs with hiv
            . simp
            . have hne : (1 : ℝ) - p.1 v ≠ 0 := by linarith
              simp;field_simp;ring
          . rw [dif_neg hlt];have hv1 : p.1 v = 1 := le_antisymm (tzD p v) (not_lt.mp hlt);apply tz8;ext i;dsimp only [tz2]
            split_ifs with hiv
            . simp [hv1];norm_num
            . have hsum : ∑ j ∈ univ.erase v,p.1 j = 0 := by
                have h := add_sum_erase univ p.1 (mem_univ v);rw [hv1,p.2.2.1] at h;linarith
              have hi0 := (sum_eq_zero_iff_of_nonneg (λ j _ => p.2.1 j)).mp hsum i
                (mem_erase.mpr ⟨hiv,mem_univ i⟩)
              simp [hi0]
    map_one_left := λ p => by
      change tzi G U v hv a₀ H_A (1,p) = p;simp only [tzi]
      by_cases hp0 : p.1 v = 0
      . rw [dif_pos hp0];have h0 : (⟨1 - ((1 : I) : ℝ),⟨by norm_num,by norm_num⟩⟩ : I) = 0 := tz8 (by simp)
        rw [h0,H_A.apply_zero];rfl
      . have hpos : 0 < p.1 v := lt_of_le_of_ne (p.2.1 v) (Ne.symm hp0);rw [dif_neg hp0,dif_neg (by simp;linarith : ¬ 2 * p.1 v <= 1 - ((1 : I) : ℝ))];apply tz8;ext i
        by_cases hiv : i = v
        . simp only [if_pos hiv];rw [hiv];simp;ring
        . simp only [if_neg hiv];simp;ring }
  exact {
    toFun := f
    invFun := g
    toFun_del := λ p hp0 => by change tzh G U v d e p = sP d;simp only [tzh,dif_pos hp0]
    invFun_south := by
      change tzj G U v hv d a₀ H_A e (sP d) = tz1 G (erase_subset v U) a₀;have hs0 : (sP d).1 0 = -1 := by simp [sP,tz0]
      rw [tzj,dif_neg (by rw [hs0];norm_num : ¬ (0 : ℝ) <= (sP d).1 0),
          dif_neg (by rw [hs0];norm_num : ¬ (-1 : ℝ) < (sP d).1 0)]
    rightHomotopy := hM1.trans hM2
    rightHomotopy_south := λ t => by
      have hs0 : (sP d).1 0 = -1 := by simp [sP,tz0]
      change ContinuousMap.Homotopy.trans hM1 hM2 (t,sP d) = sP d;simp only [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      . change tza R (_,sP d) = sP d;rw [tza,dif_pos (by rw [hs0];norm_num : (sP d).1 0 <= 0)]
      . change tze (_,sP d) = sP d
        rw [tze,dif_neg (by rw [hs0];norm_num : ¬ |(sP d).1 0| < 1),
            if_neg (by rw [hs0];norm_num : ¬ (0 : ℝ) <= (sP d).1 0)]
    midMap := midMap
    leftHomotopy1 := hN1
    leftHomotopy1_del := λ t p hp0 => by
      change tzd G U v hv a₀ H_A Q (t,p) = tz1 G (erase_subset v U) a₀;simp only [tzd,dif_pos hp0]
    leftHomotopy2 := hN2
    leftHomotopy2_del := λ t a => by
      change tzi G U v hv a₀ H_A (t,tz1 G (erase_subset v U) a) = tz1 G (erase_subset v U) (H_A (_,a));have ha0 : (tz1 G (erase_subset v U) a).1 v = 0 := a.2.2.2.1 v (by simp);simp only [tzi,dif_pos ha0];rfl }
theorem homotopyEquiv_sphere_succ_of_contractible_delV
    {n : ℕ} (G : SG n) (U : FS n) (v : Fin n) (hv : v ∈ U)
    (d : ℕ)
    (hA : tzu (IR G (U.erase v)))
    (hL : Nonempty (IR G (U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)) ≃ₕ Sp d)) :
    Nonempty (IR G U ≃ₕ Sp (d + 1)) := by
  let A : FS n := U.erase v;let L : FS n := U.filter (λ u => u ≠ v /\ ¬ G.Adj v u);have hAU : A ⊆ U := erase_subset v U
  obtain ⟨a₀,⟨H_A⟩⟩ := (contractible_iff_id_nullhomotopic (IR G A)).mp hA
  obtain ⟨e⟩ := hL
  cases d with
  | zero =>
    have hL_empty : L = ∅ := by
      by_contra hne
      obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact sphereIn_zero_isEmpty.false (e.toFun (tz2 G L u hu))
    have hall_adj : ∀ u ∈ U,u ≠ v -> G.Adj v u := λ u hu hne => by
      by_contra hnadj;have : u ∈ L := mem_filter.mpr ⟨hu,hne,hnadj⟩;rw [hL_empty] at this;exact Finset.notMem_empty u this
    have hp_dichot : ∀ p : IR G U,p.1 v = 0 \/ p.1 v = 1 := λ p => by
      by_cases hp0 : p.1 v = 0
      . exact Or.inl hp0
      . right
        have hzero : ∀ u,u ≠ v -> p.1 u = 0 := λ u huv => by
          by_cases huU : u ∈ U
          . exact (p.2.2.2.2 v u (hall_adj u huU huv)).resolve_left hp0
          . exact p.2.2.2.1 u huU
        have hsum := add_sum_erase univ p.1 (mem_univ v)
        have hrem : ∑ u ∈ univ.erase v,p.1 u = 0 :=
          sum_eq_zero λ u hu => hzero u (mem_erase.mp hu).1
        rw [hrem,add_zero,p.2.2.1] at hsum;exact hsum
    have hx_dichot : ∀ x : Sp 1,x.1 0 = -1 \/ x.1 0 = 1 := λ x => by
      have h := (tz3 x.1).mp x.2;simp only [Fin.sum_univ_one] at h;rcases sq_eq_one_iff.mp h with h1 | h1
      . exact Or.inr h1
      . exact Or.inl h1
    let fFun : IR G U -> Sp 1 := λ p => if p.1 v = 0 then sP 0 else nP 0
    have hf_cont : Continuous fFun := by
      let C₁ : Set (IR G U) := {p | p.1 v = 0};let C₂ : Set (IR G U) := {p | p.1 v = 1};have hC₁ : IsClosed C₁ := iCE ((cA v).comp cSV) cC;have hC₂ : IsClosed C₂ := iCE ((cA v).comp cSV) cC;have hcov : C₁ ∪ C₂ = Set.univ := Set.eq_univ_of_forall hp_dichot;refine tzf hC₁ hC₂ hcov ?_ ?_
      . rw [cDR]
        exact cC.congr λ p => by
          change sP 0 = fFun p.1;have h : p.1.1 v = 0 := p.2;dsimp only [fFun];rw [if_pos h]
      . rw [cDR]
        exact cC.congr λ p => by
          change nP 0 = fFun p.1;dsimp only [fFun];have h : p.1.1 v = 1 := p.2;rw [if_neg (by linarith)]
    let gFun : Sp 1 -> IR G U := λ x => if x.1 0 <= 0 then tz1 G hAU a₀ else tz2 G U v hv
    have hg_cont : Continuous gFun := by
      let S₁ : Set (Sp 1) := {x | x.1 0 = -1};let S₂ : Set (Sp 1) := {x | x.1 0 = 1}
      have hx0 : Continuous (λ x : Sp 1 => x.1 0) :=
        tzE (0 : Fin 1)
      have hS₁ : IsClosed S₁ := iCE hx0 cC;have hS₂ : IsClosed S₂ := iCE hx0 cC;have hcov : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall hx_dichot;refine tzf hS₁ hS₂ hcov ?_ ?_
      . rw [cDR]
        exact cC.congr λ x => by
          change tz1 G hAU a₀ = gFun x.1;dsimp only [gFun];have h : x.1.1 0 = -1 := x.2;rw [if_pos (by linarith)]
      . rw [cDR]
        exact cC.congr λ x => by
          change tz2 G U v hv = gFun x.1;dsimp only [gFun];have h : x.1.1 0 = 1 := x.2;rw [if_neg (by linarith)]
    let f : C(IR G U,Sp 1) := ⟨fFun,hf_cont⟩;let g : C(Sp 1,IR G U) := ⟨gFun,hg_cont⟩
    have hfg : (f.comp g).Homotopic (ContinuousMap.id (Sp 1)) := by
      suffices h : f.comp g = ContinuousMap.id (Sp 1) by rw [h]
      ext x i;have hi : i = 0 := Subsingleton.elim i 0;subst hi;change (fFun (gFun x)).1 0 = x.1 0;dsimp only [fFun,gFun];rcases hx_dichot x with hx | hx
      . have ha0v : (tz1 G hAU a₀).1 v = 0 := a₀.2.2.2.1 v (by simp [A]);rw [if_pos (by linarith : x.1 0 <= 0),if_pos ha0v,hx];simp [sP,tz0]
      . rw [if_neg (by linarith : ¬ x.1 0 <= 0),if_neg (by simp [tz2]),hx];simp [nP,tz0]
    have hgf : (g.comp f).Homotopic (ContinuousMap.id (IR G U)) := by
      let K : I × IR G U -> IR G U := λ q =>
        if hp0 : q.2.1 v = 0 then
          tz1 G hAU (H_A (⟨1 - (q.1 : ℝ),⟨by linarith [q.1.2.2],by linarith [q.1.2.1]⟩⟩,
            ⟨q.2.1,q.2.2.1,q.2.2.2.1,λ i hi => by
              by_cases hiv : i = v
              . exact hiv ▸ hp0
              . exact q.2.2.2.2.1 i λ hiU => hi (mem_erase.mpr ⟨hiv,hiU⟩),q.2.2.2.2.2⟩))
        else tz2 G U v hv
      have hK_cont : Continuous K := by
        let D₁ : Set (I × IR G U) := {q | q.2.1 v = 0};let D₂ : Set (I × IR G U) := {q | q.2.1 v = 1}
        have hqv : Continuous (λ q : I × IR G U => q.2.1 v) :=
          (cA v).comp (cSV.comp cS)
        have hD₁ : IsClosed D₁ := iCE hqv cC;have hD₂ : IsClosed D₂ := iCE hqv cC;have hcov : D₁ ∪ D₂ = Set.univ := Set.eq_univ_of_forall λ q => hp_dichot q.2;refine tzf hD₁ hD₂ hcov ?_ ?_
        . rw [cDR]
          have hτ : Continuous (λ q : D₁ =>
              (⟨1 - (q.1.1 : ℝ),⟨by linarith [q.1.1.2.2],by linarith [q.1.1.2.1]⟩⟩ : I)) :=
            cSM (cC.sub (cSV.comp (cF.comp cSV))) _
          have ha : Continuous (λ q : D₁ =>
              (⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,λ i hi => by
                by_cases hiv : i = v
                . exact hiv ▸ q.2
                . exact q.1.2.2.2.2.1 i λ hiU => hi (mem_erase.mpr ⟨hiv,hiU⟩),
                q.1.2.2.2.2.2⟩ : IR G A)) :=
            cSM (cSV.comp (cS.comp cSV)) _
          exact ((tz1 G hAU).continuous.comp (H_A.continuous.comp (hτ.prodMk ha))).congr λ q => by
            change _ = K q.1;have h : q.1.2.1 v = 0 := q.2;dsimp only [K];rw [dif_pos h];rfl
        . rw [cDR]
          exact cC.congr λ q => by
            change tz2 G U v hv = K q.1;dsimp only [K];have h : q.1.2.1 v = 1 := q.2;rw [dif_neg (by linarith)]
      refine ⟨{
        toFun := K
        continuous_toFun := hK_cont
        map_zero_left := λ p => by
          change K (0,p) = gFun (fFun p);dsimp only [K,fFun,gFun]
          by_cases hp0 : p.1 v = 0
          . rw [dif_pos hp0,if_pos hp0];have h1 : (⟨1 - ((0 : I) : ℝ),⟨by norm_num,by norm_num⟩⟩ : I) = 1 := tz8 (by simp)
            have hs0 : (sP 0).1 0 = -1 := by simp [sP,tz0]
            rw [h1,H_A.apply_one,if_pos (by rw [hs0];norm_num)];rfl
          . rw [dif_neg hp0,if_neg hp0];have hn0 : (nP 0).1 0 = 1 := by simp [nP,tz0]
            rw [if_neg (by rw [hn0];norm_num)]
        map_one_left := λ p => by
          change K (1,p) = p;dsimp only [K];rcases hp_dichot p with hp0 | hp1
          . rw [dif_pos hp0];have h0 : (⟨1 - ((1 : I) : ℝ),⟨by norm_num,by norm_num⟩⟩ : I) = 0 := tz8 (by simp)
            rw [h0,H_A.apply_zero];rfl
          . rw [dif_neg (by linarith)];apply tz8;ext i;dsimp only [tz2]
            split_ifs with hiv
            . exact hiv ▸ hp1.symm
            . have hsum : ∑ j ∈ univ.erase v,p.1 j = 0 := by
                have h := add_sum_erase univ p.1 (mem_univ v);rw [hp1,p.2.2.1] at h;linarith
              exact (sum_eq_zero_iff_of_nonneg (λ j _ => p.2.1 j) |>.mp hsum i
                (mem_erase.mpr ⟨hiv,mem_univ i⟩)).symm }⟩
    exact ⟨⟨f,g,hgf,hfg⟩⟩
  | succ m =>
    let sg := tzq G U v hv (m + 1) (Nat.succ_pos m) a₀ H_A e
    exact ⟨⟨sg.toFun,sg.invFun,
      ⟨sg.leftHomotopy1.trans sg.leftHomotopy2⟩,⟨sg.rightHomotopy⟩⟩⟩
lemma contractible_of_heq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (hY : tzu Y) : tzu X := by
  obtain ⟨y₀,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp hY
  obtain ⟨L⟩ := e.left_inv
  refine (contractible_iff_id_nullhomotopic X).mpr ⟨e.invFun y₀,⟨L.symm.trans ?_⟩⟩
  exact {
    toFun := λ q => e.invFun (H (q.1,e.toFun q.2))
    continuous_toFun := e.invFun.continuous.comp (H.continuous.comp
      (cF.prodMk (e.toFun.continuous.comp cS)))
    map_zero_left := λ x => by simp [H.apply_zero]
    map_one_left := λ x => by simp [H.apply_one] }
def ir_set_homeomorph {n : ℕ} (G : SG n) (U : Set (Fin n)) :
    IndependenceRealization G U ≃ₜ IR G U.toFinset where
  toFun p := ⟨p.1,p.2.1,p.2.2.1,λ i hi => p.2.2.2.1 i (by simpa using hi),p.2.2.2.2⟩
  invFun p := ⟨p.1,p.2.1,p.2.2.1,λ i hi => p.2.2.2.1 i (by simpa using hi),p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := cSM cSV _
  continuous_invFun := cSM cSV _
def ir_homeomorph_induced {m n : ℕ} (H : SG m) (G : SG n)
    (U : FS n) (e : Fin m ↪ Fin n)
    (hU : U = univ.map e)
    (hadj : ∀ i j : Fin m,G.Adj (e i) (e j) ↔ H.Adj i j) :
    IR H univ ≃ₜ IR G U where
  toFun q :=
    ⟨λ u => ∑ i : Fin m,if e i = u then q.1 i else 0,
      λ u => sum_nonneg λ i _ => by split_ifs;exact q.2.1 i;exact le_rfl,
      by
        rw [sum_comm]
        have hinner : ∀ i : Fin m,(∑ u : Fin n,if e i = u then q.1 i else 0) = q.1 i := λ i => by
          rw [Finset.sum_eq_single (e i)]
          . simp
          . intro u _ hu;simp [Ne.symm hu]
          . intro h;exact absurd (mem_univ _) h
        simp_rw [hinner];exact q.2.2.1,
      λ u hu => sum_eq_zero λ i _ => by
        rw [if_neg];intro h;apply hu;rw [hU];exact mem_map.mpr ⟨i,mem_univ i,h⟩,
      λ u v huv => by
        by_cases hu : ∃ i : Fin m,e i = u
        . obtain ⟨i,rfl⟩ := hu
          by_cases hv : ∃ j : Fin m,e j = v
          . obtain ⟨j,rfl⟩ := hv
            have hi : (∑ k : Fin m,if e k = e i then q.1 k else 0) = q.1 i := by
              rw [Finset.sum_eq_single i]
              . simp
              . intro k _ hk;rw [if_neg λ h => hk (e.injective h)]
              . intro h;exact absurd (mem_univ _) h
            have hj : (∑ k : Fin m,if e k = e j then q.1 k else 0) = q.1 j := by
              rw [Finset.sum_eq_single j]
              . simp
              . intro k _ hk;rw [if_neg λ h => hk (e.injective h)]
              . intro h;exact absurd (mem_univ _) h
            dsimp only;rw [hi,hj];exact q.2.2.2.2 i j ((hadj i j).mp huv)
          . right;exact sum_eq_zero λ k _ => by rw [if_neg];intro h;exact hv ⟨k,h⟩
        . left;exact sum_eq_zero λ k _ => by rw [if_neg];intro h;exact hu ⟨k,h⟩⟩
  invFun p :=
    ⟨λ i => p.1 (e i),
      λ i => p.2.1 (e i),
      by
        have hsub : univ.map e ⊆ univ := subset_univ _
        have hzero : ∀ u ∈ (univ : FS n),u ∉ univ.map e -> p.1 u = 0 := λ u _ hu =>
          p.2.2.2.1 u (hU ▸ hu)
        rw [← sum_map univ e p.1,sum_subset hsub hzero,p.2.2.1],
      λ i hi => absurd (mem_univ i) hi,
      λ i j hij => p.2.2.2.2 (e i) (e j) ((hadj i j).mpr hij)⟩
  left_inv q := by
    apply tz8;ext i;change (∑ k : Fin m,if e k = e i then q.1 k else 0) = q.1 i;rw [Finset.sum_eq_single i]
    . simp
    . intro k _ hk;rw [if_neg λ h => hk (e.injective h)]
    . intro h;exact absurd (mem_univ _) h
  right_inv p := by
    apply tz8;ext u;change (∑ i : Fin m,if e i = u then p.1 (e i) else 0) = p.1 u
    by_cases hu : ∃ i : Fin m,e i = u
    . obtain ⟨i,rfl⟩ := hu
      rw [Finset.sum_eq_single i]
      . simp
      . intro k _ hk;rw [if_neg λ h => hk (e.injective h)]
      . intro h;exact absurd (mem_univ _) h
    . rw [sum_eq_zero λ k _ => by rw [if_neg];intro h;exact hu ⟨k,h⟩]
      exact (p.2.2.2.1 u (by rw [hU];intro h;obtain ⟨i,_,hi⟩ := mem_map.mp h;exact hu ⟨i,hi⟩)).symm
  continuous_toFun := cSM (cPi λ u =>
    continuous_finsetSum univ λ i _ => by
      by_cases h : e i = u
      . simp only [if_pos h];exact (cA i).comp cSV
      . simp only [if_neg h];exact cC) _
  continuous_invFun := cSM (cPi λ i =>
    (cA (e i)).comp (cSV : Continuous λ p : IR G U => p.1)) _
def cycleGraph' (m : ℕ) : SG m where
  Adj i j := i ≠ j /\ ((i.val + 1) % m = j.val \/ (j.val + 1) % m = i.val)
  symm := ⟨λ _ _ ⟨hne,h⟩ => ⟨hne.symm,Or.symm h⟩⟩
  loopless := ⟨λ _ ⟨hne,_⟩ => hne rfl⟩
def pathGraph' (m : ℕ) : SG m where
  Adj i j := i.val + 1 = j.val \/ j.val + 1 = i.val
  symm := ⟨λ _ _ h => Or.symm h⟩
  loopless := ⟨λ i h => by omega⟩
lemma tzA {d : ℕ} (hd : 2 <= d) (x y : Sp d) : Joined x y := by
  have hnon_anti : ∀ a b : Sp d,a.1 ≠ -b.1 -> Joined a b := by
    intro a b hab
    have hnz : ∀ t : I,(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ≠ 0 := by
      intro t hzero;have hna : ‖a.1‖ = 1 := mSZ.mp a.2;have hnb : ‖b.1‖ = 1 := mSZ.mp b.2;have heq : (1 - (t : ℝ)) • a.1 = -((t : ℝ) • b.1) := eq_neg_of_add_eq_zero_left hzero;have hnorm := congrArg norm heq
      rw [norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg (by linarith [t.2.2]),
          Real.norm_of_nonneg t.2.1,hna,hnb,mul_one,mul_one] at hnorm
      have ht : (t : ℝ) = 1 / 2 := by linarith
      rw [ht] at heq;apply hab
      have h2 := congrArg ((2 : ℝ) • ·) heq
      simp only [smul_neg,smul_smul] at h2;norm_num at h2;exact h2
    refine ⟨{
      toFun := λ t => ⟨‖(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1‖⁻¹ • ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1),
        by
          rw [mSZ,norm_smul,norm_inv,norm_norm];exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz t))⟩
      continuous_toFun := by
        have hlin : Continuous (λ t : I => (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) :=
          ((cC.sub cSV).smul cC).add
            (cSV.smul cC)
        exact cSM ((hlin.norm.inv₀ λ t => norm_ne_zero_iff.mpr (hnz t)).smul hlin) _
      source' := by apply tz8;simp [mSZ.mp a.2]
      target' := by apply tz8;simp [mSZ.mp b.2] }⟩
  by_cases hab : x.1 ≠ -y.1
  . exact hnon_anti x y hab
  . push Not at hab
    let e0 : Sp d := ⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by
      rw [mSZ,EuclideanSpace.single,PiLp.norm_single];norm_num⟩
    let e1 : Sp d := ⟨EuclideanSpace.single ⟨1,by omega⟩ 1,by
      rw [mSZ,EuclideanSpace.single,PiLp.norm_single];norm_num⟩
    by_cases h0 : x.1 ≠ -e0.1 /\ e0.1 ≠ -y.1
    . exact (hnon_anti x e0 h0.1).trans (hnon_anti e0 y h0.2)
    . have hx0 : x.1 = e0.1 \/ x.1 = -e0.1 := by
        by_cases h1 : x.1 = -e0.1
        . exact Or.inr h1
        . left;have h2 : e0.1 = -y.1 := by by_contra h';exact h0 ⟨h1,h'⟩
          rw [hab,h2]
      have hne1 : x.1 ≠ -e1.1 := by
        intro h;have hc := congrFun (congrArg WithLp.ofLp h) ⟨1,by omega⟩
        rcases hx0 with hx | hx <;>
        . rw [hx] at hc;simp [e0,e1,EuclideanSpace.single] at hc
      have hne2 : e1.1 ≠ -y.1 := by
        intro h;have hc := congrFun (congrArg WithLp.ofLp (hab.trans h.symm)) ⟨1,by omega⟩
        rcases hx0 with hx | hx <;>
        . rw [hx] at hc;simp [e0,e1,EuclideanSpace.single] at hc
      exact (hnon_anti x e1 hne1).trans (hnon_anti e1 y hne2)
theorem c3_not_contractible_or_sphere :
    ¬ tzu (IR (cycleGraph' 3) univ) ∧
    ∀ d : ℕ,IsEmpty (IR (cycleGraph' 3) univ ≃ₕ Sp d) := by
  have hc3_adj : ∀ i j : Fin 3,i ≠ j -> (cycleGraph' 3).Adj i j := by intro i j hij;fin_cases i <;> fin_cases j <;> simp [cycleGraph'] at hij ⊢
  have hp_dichot : ∀ (p : IR (cycleGraph' 3) univ) (i : Fin 3),p.1 i = 0 \/ p.1 i = 1 := by
    intro p i
    by_cases h0 : p.1 i = 0
    . exact Or.inl h0
    . right
      have hother : ∀ j : Fin 3,j ≠ i -> p.1 j = 0 := λ j hji =>
        (p.2.2.2.2 i j (hc3_adj i j hji.symm)).resolve_left h0
      have hsum := add_sum_erase univ p.1 (mem_univ i)
      have hrem : ∑ j ∈ univ.erase i,p.1 j = 0 :=
        sum_eq_zero λ j hj => hother j (mem_erase.mp hj).1
      rw [hrem,add_zero,p.2.2.1] at hsum;exact hsum
  have hnot_joined : ∀ i j : Fin 3,i ≠ j →
      ¬ Joined (tz2 (cycleGraph' 3) univ i (mem_univ i))
               (tz2 (cycleGraph' 3) univ j (mem_univ j)) := by
    rintro i j hij ⟨γ⟩
    let clamp : ℝ -> I := λ t => ⟨max 0 (min 1 t),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩;let φ : ℝ -> ℝ := λ t => 1 - (γ (clamp t)).1 i
    have hφ_cont : Continuous φ :=
      cC.sub ((cA i).comp (cSV.comp
        (γ.continuous.comp (cSM (cC.max (cC.min cId)) _))))
    have hφ0 : φ 0 = 0 := by have hc0 : clamp 0 = 0 := tz8 (by change max (0 : ℝ) (min 1 0) = 0;norm_num);change 1 - (γ (clamp 0)).1 i = 0;rw [hc0,γ.source];simp [tz2]
    have hφ1 : φ 1 = 1 := by have hc1 : clamp 1 = 1 := tz8 (by change max (0 : ℝ) (min 1 1) = 1;norm_num);change 1 - (γ (clamp 1)).1 i = 1;rw [hc1,γ.target];simp [tz2,hij]
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := by rw [hφ0,hφ1];constructor <;> norm_num
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) <= 1) hφ_cont.continuousOn hmem
    rcases hp_dichot (γ (clamp t)) i with h0 | h1 <;> (dsimp only [φ] at ht;linarith)
  have hjoined_of_homotopy : ∀ {X : Type} [TopologicalSpace X] {f g : C(X,X)}
      (H : f.Homotopy g) (x : X),Joined (f x) (g x) := λ H x =>
    ⟨{ toFun := λ t => H (t,x)
       continuous_toFun := H.continuous.comp (cId.prodMk cC)
       source' := H.apply_zero x
       target' := H.apply_one x }⟩
  constructor
  . intro hC
    obtain ⟨x₀,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp hC
    have j0 := hjoined_of_homotopy H (tz2 (cycleGraph' 3) univ 0 (mem_univ _));have j1 := hjoined_of_homotopy H (tz2 (cycleGraph' 3) univ 1 (mem_univ _));exact hnot_joined 0 1 (by decide) (j0.trans j1.symm)
  . intro d;refine ⟨λ e => ?_⟩
    have hsame_img : ∀ i j : Fin 3,Joined (e.toFun (tz2 (cycleGraph' 3) univ i (mem_univ _)))
        (e.toFun (tz2 (cycleGraph' 3) univ j (mem_univ _))) -> i = j := by
      intro i j hj;by_contra hij
      obtain ⟨L⟩ := e.left_inv
      have h1 := hjoined_of_homotopy L (tz2 (cycleGraph' 3) univ i (mem_univ _));have h2 := hjoined_of_homotopy L (tz2 (cycleGraph' 3) univ j (mem_univ _));have h3 := hj.map e.invFun.continuous;exact hnot_joined i j hij (h1.symm.trans (h3.trans h2))
    match d with
    | 0 => exact sphereIn_zero_isEmpty.false (e.toFun (tz2 (cycleGraph' 3) univ 0 (mem_univ _)))
    | 1 =>
      have h2pts : ∀ x : Sp 1,x.1 0 = -1 \/ x.1 0 = 1 := λ x => by
        have h := (tz3 x.1).mp x.2;simp only [Fin.sum_univ_one] at h;exact (sq_eq_one_iff.mp h).symm
      have heq_of_0 : ∀ x y : Sp 1,x.1 0 = y.1 0 -> x = y := λ x y hxy => by
        apply tz8;ext k;rw [Subsingleton.elim k 0];exact hxy
      let y0 := e.toFun (tz2 (cycleGraph' 3) univ 0 (mem_univ _));let y1 := e.toFun (tz2 (cycleGraph' 3) univ 1 (mem_univ _));let y2 := e.toFun (tz2 (cycleGraph' 3) univ 2 (mem_univ _));have h01 : y0 = y1 -> False := λ h => absurd (hsame_img 0 1 (by change Joined y0 y1;rw [h])) (by decide);have h02 : y0 = y2 -> False := λ h => absurd (hsame_img 0 2 (by change Joined y0 y2;rw [h])) (by decide);have h12 : y1 = y2 -> False := λ h => absurd (hsame_img 1 2 (by change Joined y1 y2;rw [h])) (by decide);rcases h2pts y0 with h0 | h0 <;> rcases h2pts y1 with h1 | h1 <;> rcases h2pts y2 with h2 | h2
      . exact h01 (heq_of_0 y0 y1 (h0.trans h1.symm))
      . exact h01 (heq_of_0 y0 y1 (h0.trans h1.symm))
      . exact h02 (heq_of_0 y0 y2 (h0.trans h2.symm))
      . exact h12 (heq_of_0 y1 y2 (h1.trans h2.symm))
      . exact h12 (heq_of_0 y1 y2 (h1.trans h2.symm))
      . exact h02 (heq_of_0 y0 y2 (h0.trans h2.symm))
      . exact h01 (heq_of_0 y0 y1 (h0.trans h1.symm))
      . exact h01 (heq_of_0 y0 y1 (h0.trans h1.symm))
    | d' + 2 =>
      exact absurd (hsame_img 0 1 (tzA (by omega) _ _)) (by decide)
lemma tzb (r : ℕ) :
    tzu (IR (pathGraph' (3 * r + 1)) univ) ∧
    Nonempty (IR (pathGraph' (3 * r + 2)) univ ≃ₕ Sp (r + 1)) ∧
    Nonempty (IR (pathGraph' (3 * r + 3)) univ ≃ₕ Sp (r + 1)) := by
  have hstep_del : ∀ (m : ℕ) (hm : 4 <= m),
      tzu (IR (pathGraph' m) (univ.erase ⟨1,by omega⟩)) := λ m hm => by
    refine tz7 (pathGraph' m) _ ⟨0,by omega⟩
      (mem_erase.mpr ⟨by simp [Fin.ext_iff],mem_univ _⟩) λ u hu => ?_
    have hne : u ≠ ⟨1,by omega⟩ := (mem_erase.mp hu).1
    intro hadj;change (0 : ℕ) + 1 = u.val \/ u.val + 1 = 0 at hadj;rcases hadj with h | h
    . exact hne (Fin.ext (by change u.val = 1;omega))
    . omega
  have hstep_link : ∀ (m : ℕ) (hm : 4 <= m),
      IR (pathGraph' (m - 3)) univ ≃ₜ
        IR (pathGraph' m) (univ.filter λ u : Fin m => u ≠ ⟨1,by omega⟩ /\ ¬ (pathGraph' m).Adj ⟨1,by omega⟩ u) := by
    intro m hm;let emb : Fin (m - 3) ↪ Fin m := ⟨λ i => ⟨i.val + 3,by omega⟩,λ a b h => Fin.ext (by simp at h;omega)⟩
    refine ir_homeomorph_induced (pathGraph' (m - 3)) (pathGraph' m) _ emb ?_ (λ i j => by
      change (i.val + 3 + 1 = j.val + 3 \/ j.val + 3 + 1 = i.val + 3) ↔ (i.val + 1 = j.val \/ j.val + 1 = i.val)
      omega)
    ext u;rw [mem_filter,mem_map];simp only [mem_univ,true_and];constructor
    . rintro ⟨hne1,hna⟩
      have hge3 : 3 <= u.val := by
        by_contra hlt;push Not at hlt;have hu1 : u.val ≠ 1 := λ h => hne1 (Fin.ext h);have h02 : u.val = 0 \/ u.val = 2 := by omega
        rcases h02 with h | h <;> exact hna (by change 1 + 1 = u.val \/ u.val + 1 = 1;omega)
      exact ⟨⟨u.val - 3,by omega⟩,Fin.ext (by change u.val - 3 + 3 = u.val;omega)⟩
    . rintro ⟨i,hi⟩
      rw [← hi]
      exact ⟨λ h => by have := congrArg Fin.val h;change i.val + 3 = 1 at this;omega,
             λ h => by change 1 + 1 = i.val + 3 \/ i.val + 3 + 1 = 1 at h;omega⟩
  induction r with
  | zero =>
    refine ⟨?_,?_,?_⟩
    . exact ir_contractible_of_indep _ _ ⟨⟨0,by omega⟩,mem_univ _⟩ λ a _ b _ hab => by
        exact absurd (Fin.ext (by omega)) hab
    ·
      have hA : tzu (IR (pathGraph' 2) (univ.erase ⟨0,by omega⟩)) :=
        ir_contractible_of_indep _ _ ⟨⟨1,by omega⟩,by decide⟩ λ a ha b hb hab _ => by
          have ha' : a.val = 1 := by have h := (mem_erase.mp (Finset.mem_coe.mp ha)).1;have := a.isLt;have : a.val ≠ 0 := λ h0 => h (Fin.ext h0);omega
          have hb' : b.val = 1 := by have h := (mem_erase.mp (Finset.mem_coe.mp hb)).1;have := b.isLt;have : b.val ≠ 0 := λ h0 => h (Fin.ext h0);omega
          exact hab (Fin.ext (ha'.trans hb'.symm))
      have hL_emp : (univ.filter λ u : Fin 2 => u ≠ ⟨0,by omega⟩ /\ ¬ (pathGraph' 2).Adj ⟨0,by omega⟩ u) = ∅ := by ext u;fin_cases u <;> simp [pathGraph']
      have hL : Nonempty (IR (pathGraph' 2) (univ.filter λ u : Fin 2 => u ≠ ⟨0,by omega⟩ /\ ¬ (pathGraph' 2).Adj ⟨0,by omega⟩ u) ≃ₕ Sp 0) := by rw [hL_emp];exact ⟨ir_empty_homotopyEquiv _⟩
      exact homotopyEquiv_sphere_succ_of_contractible_delV (pathGraph' 2) univ ⟨0,by omega⟩ (mem_univ _) 0 hA hL
    ·
      have hA : tzu (IR (pathGraph' 3) (univ.erase ⟨1,by omega⟩)) :=
        ir_contractible_of_indep _ _ ⟨⟨0,by omega⟩,by decide⟩ λ a ha b hb hab hadj => by
          have ha' : a.val ≠ 1 := λ h => (mem_erase.mp (Finset.mem_coe.mp ha)).1 (Fin.ext h);have hb' : b.val ≠ 1 := λ h => (mem_erase.mp (Finset.mem_coe.mp hb)).1 (Fin.ext h);change a.val + 1 = b.val \/ b.val + 1 = a.val at hadj;omega
      have hL_emp : (univ.filter λ u : Fin 3 => u ≠ ⟨1,by omega⟩ /\ ¬ (pathGraph' 3).Adj ⟨1,by omega⟩ u) = ∅ := by ext u;fin_cases u <;> simp [pathGraph']
      have hL : Nonempty (IR (pathGraph' 3) (univ.filter λ u : Fin 3 => u ≠ ⟨1,by omega⟩ /\ ¬ (pathGraph' 3).Adj ⟨1,by omega⟩ u) ≃ₕ Sp 0) := by rw [hL_emp];exact ⟨ir_empty_homotopyEquiv _⟩
      exact homotopyEquiv_sphere_succ_of_contractible_delV (pathGraph' 3) univ ⟨1,by omega⟩ (mem_univ _) 0 hA hL
  | succ r ih =>
    refine ⟨?_,?_,?_⟩
    . have hlink_eq := hstep_link (3 * (r + 1) + 1) (by omega);have hsub : 3 * (r + 1) + 1 - 3 = 3 * r + 1 := by omega
      have hL : tzu (IR (pathGraph' (3 * (r + 1) + 1))
          (univ.filter λ u => u ≠ ⟨1,by omega⟩ /\ ¬ (pathGraph' (3 * (r + 1) + 1)).Adj ⟨1,by omega⟩ u)) :=
        contractible_of_heq hlink_eq.symm.toHomotopyEquiv (hsub ▸ ih.1)
      obtain ⟨e⟩ := homotopyEquiv_delV_of_contractible_linkV (pathGraph' (3 * (r + 1) + 1)) univ
        ⟨1,by omega⟩ (mem_univ _) hL
      exact contractible_of_heq e (hstep_del (3 * (r + 1) + 1) (by omega))
    . have hlink_eq := hstep_link (3 * (r + 1) + 2) (by omega);have hsub : 3 * (r + 1) + 2 - 3 = 3 * r + 2 := by omega
      obtain ⟨eIH⟩ := ih.2.1
      have hL : Nonempty (IR (pathGraph' (3 * (r + 1) + 2))
          (univ.filter λ u => u ≠ ⟨1,by omega⟩ /\ ¬ (pathGraph' (3 * (r + 1) + 2)).Adj ⟨1,by omega⟩ u) ≃ₕ Sp (r + 1)) :=
        ⟨hlink_eq.symm.toHomotopyEquiv.trans (hsub ▸ eIH)⟩
      exact homotopyEquiv_sphere_succ_of_contractible_delV (pathGraph' (3 * (r + 1) + 2)) univ
        ⟨1,by omega⟩ (mem_univ _) (r + 1) (hstep_del (3 * (r + 1) + 2) (by omega)) hL
    . have hlink_eq := hstep_link (3 * (r + 1) + 3) (by omega);have hsub : 3 * (r + 1) + 3 - 3 = 3 * r + 3 := by omega
      obtain ⟨eIH⟩ := ih.2.2
      have hL : Nonempty (IR (pathGraph' (3 * (r + 1) + 3))
          (univ.filter λ u => u ≠ ⟨1,by omega⟩ /\ ¬ (pathGraph' (3 * (r + 1) + 3)).Adj ⟨1,by omega⟩ u) ≃ₕ Sp (r + 1)) :=
        ⟨hlink_eq.symm.toHomotopyEquiv.trans (hsub ▸ eIH)⟩
      exact homotopyEquiv_sphere_succ_of_contractible_delV (pathGraph' (3 * (r + 1) + 3)) univ
        ⟨1,by omega⟩ (mem_univ _) (r + 1) (hstep_del (3 * (r + 1) + 3) (by omega)) hL
theorem cycle3k_homotopyEquiv_wedgeSpheres (k : ℕ) [NeZero k] (hk : 2 <= k) :
    Nonempty (IR (cycleGraph' (3 * k)) univ ≃ₕ WedgeSpheres k) := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ,k = d + 1 := ⟨k - 1,by omega⟩
  have hd : 1 <= d := by omega
  let m : ℕ := 3 * (d + 1);let G : SG m := cycleGraph' m;let v₀ : Fin m := ⟨0,by omega⟩
  let v₁ : Fin m := ⟨m - 1,by omega⟩
  have hv01_ne : v₀ ≠ v₁ := λ h => by have := congrArg Fin.val h;change 0 = m - 1 at this;omega
  have hv01 : G.Adj v₀ v₁ := ⟨hv01_ne,Or.inr (by change (m - 1 + 1) % m = 0;rw [Nat.sub_add_cancel (by omega),Nat.mod_self])⟩;let U₀ : FS m := univ.erase v₁;let U₁ : FS m := univ.erase v₀;have hv₀U₀ : v₀ ∈ U₀ := mem_erase.mpr ⟨hv01_ne,mem_univ _⟩;have hv₁U₁ : v₁ ∈ U₁ := mem_erase.mpr ⟨hv01_ne.symm,mem_univ _⟩
  have hC_eq : U₀.erase v₀ = U₁.erase v₁ := by ext u;simp [U₀,U₁,and_comm]
  let eC : IR G (U₀.erase v₀) ≃ₜ IR G (U₁.erase v₁) := {
    toFun := λ x => ⟨x.1,x.2.1,x.2.2.1,λ i hi => x.2.2.2.1 i (hC_eq ▸ hi),x.2.2.2.2⟩
    invFun := λ x => ⟨x.1,x.2.1,x.2.2.1,λ i hi => x.2.2.2.1 i (hC_eq.symm ▸ hi),x.2.2.2.2⟩
    left_inv := λ _ => rfl
    right_inv := λ _ => rfl
    continuous_toFun := cSM cSV _
    continuous_invFun := cSM cSV _ }
  have hC_contr : tzu (IR G (U₀.erase v₀)) := by
    let emb : Fin (3 * d + 1) ↪ Fin m := ⟨λ i => ⟨i.val + 1,by omega⟩,λ a b h => Fin.ext (by simp at h;omega)⟩
    have hmap : U₀.erase v₀ = univ.map emb := by
      ext u;rw [mem_erase,mem_erase,mem_map];simp only [mem_univ,and_true,true_and];constructor
      . rintro ⟨hu0,hu1⟩
        have h0 : u.val ≠ 0 := λ h => hu0 (Fin.ext h);have h1 : u.val ≠ m - 1 := λ h => hu1 (Fin.ext h);exact ⟨⟨u.val - 1,by omega⟩,Fin.ext (by change u.val - 1 + 1 = u.val;omega)⟩
      . rintro ⟨i,hi⟩
        rw [← hi]
        exact ⟨λ h => by have := congrArg Fin.val h;change i.val + 1 = 0 at this;omega,
               λ h => by have := congrArg Fin.val h;change i.val + 1 = m - 1 at this;omega⟩
    have hadj : ∀ i j : Fin (3 * d + 1),G.Adj (emb i) (emb j) ↔ (pathGraph' (3 * d + 1)).Adj i j := by
      intro i j
      change (emb i ≠ emb j /\ ((i.val + 1 + 1) % m = j.val + 1 \/ (j.val + 1 + 1) % m = i.val + 1)) ↔
        (i.val + 1 = j.val \/ j.val + 1 = i.val)
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];constructor
      . rintro ⟨_,h⟩;omega
      . intro h;exact ⟨λ he => by have := congrArg Fin.val he;change i.val + 1 = j.val + 1 at this;omega,by omega⟩
    exact contractible_of_heq (ir_homeomorph_induced _ G _ emb hmap hadj).symm.toHomotopyEquiv (tzb d).1
  have hL₀ : Nonempty (IR G (U₀.filter λ u => u ≠ v₀ /\ ¬ G.Adj v₀ u) ≃ₕ Sp d) := by
    let emb : Fin (3 * (d - 1) + 3) ↪ Fin m := ⟨λ i => ⟨i.val + 2,by omega⟩,λ a b h => Fin.ext (by simp at h;omega)⟩
    have hmap : U₀.filter (λ u => u ≠ v₀ /\ ¬ G.Adj v₀ u) = univ.map emb := by
      ext u;rw [mem_filter,mem_erase,mem_map];simp only [mem_univ,and_true,true_and];constructor
      . rintro ⟨hu1,hu0,hna⟩
        have h0 : u.val ≠ 0 := λ h => hu0 (Fin.ext h);have h1 : u.val ≠ m - 1 := λ h => hu1 (Fin.ext h);have h2 : u.val ≠ 1 := λ h => hna ⟨hu0.symm,Or.inl (by change (0 + 1) % m = u.val;rw [Nat.mod_eq_of_lt (by omega)];omega)⟩;exact ⟨⟨u.val - 2,by omega⟩,Fin.ext (by change u.val - 2 + 2 = u.val;omega)⟩
      . rintro ⟨i,hi⟩
        rw [← hi]
        refine ⟨λ h => by have := congrArg Fin.val h;change i.val + 2 = m - 1 at this;omega,
                λ h => by have := congrArg Fin.val h;change i.val + 2 = 0 at this;omega,?_⟩
        rintro ⟨_,h | h⟩
        . change (0 + 1) % m = i.val + 2 at h;rw [Nat.mod_eq_of_lt (by omega)] at h;omega
        . change (i.val + 2 + 1) % m = 0 at h;rw [Nat.mod_eq_of_lt (by omega)] at h;omega
    have hadj : ∀ i j : Fin (3 * (d - 1) + 3),G.Adj (emb i) (emb j) ↔ (pathGraph' (3 * (d - 1) + 3)).Adj i j := by
      intro i j
      change (emb i ≠ emb j /\ ((i.val + 2 + 1) % m = j.val + 2 \/ (j.val + 2 + 1) % m = i.val + 2)) ↔
        (i.val + 1 = j.val \/ j.val + 1 = i.val)
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];constructor
      . rintro ⟨_,h⟩;omega
      . intro h;exact ⟨λ he => by have := congrArg Fin.val he;change i.val + 2 = j.val + 2 at this;omega,by omega⟩
    obtain ⟨eP⟩ := (tzb (d - 1)).2.2
    have hd_eq : (d - 1) + 1 = d := by omega
    exact ⟨(ir_homeomorph_induced _ G _ emb hmap hadj).symm.toHomotopyEquiv.trans (hd_eq ▸ eP)⟩
  have hL₁ : Nonempty (IR G (U₁.filter λ u => u ≠ v₁ /\ ¬ G.Adj v₁ u) ≃ₕ Sp d) := by
    let emb : Fin (3 * (d - 1) + 3) ↪ Fin m := ⟨λ i => ⟨i.val + 1,by omega⟩,λ a b h => Fin.ext (by simp at h;omega)⟩
    have hmap : U₁.filter (λ u => u ≠ v₁ /\ ¬ G.Adj v₁ u) = univ.map emb := by
      ext u;rw [mem_filter,mem_erase,mem_map];simp only [mem_univ,and_true,true_and];constructor
      . rintro ⟨hu0,hu1,hna⟩
        have h0 : u.val ≠ 0 := λ h => hu0 (Fin.ext h);have h1 : u.val ≠ m - 1 := λ h => hu1 (Fin.ext h);have h2 : u.val ≠ m - 2 := λ h => hna ⟨hu1.symm,Or.inr (by change (u.val + 1) % m = m - 1;rw [Nat.mod_eq_of_lt (by omega)];omega)⟩;exact ⟨⟨u.val - 1,by omega⟩,Fin.ext (by change u.val - 1 + 1 = u.val;omega)⟩
      . rintro ⟨i,hi⟩
        rw [← hi]
        refine ⟨λ h => by have := congrArg Fin.val h;change i.val + 1 = 0 at this;omega,
                λ h => by have := congrArg Fin.val h;change i.val + 1 = m - 1 at this;omega,?_⟩
        rintro ⟨_,h | h⟩
        . change (m - 1 + 1) % m = i.val + 1 at h;rw [show m - 1 + 1 = m by omega,Nat.mod_self] at h;omega
        . change (i.val + 1 + 1) % m = m - 1 at h;rw [Nat.mod_eq_of_lt (by omega)] at h;omega
    have hadj : ∀ i j : Fin (3 * (d - 1) + 3),G.Adj (emb i) (emb j) ↔ (pathGraph' (3 * (d - 1) + 3)).Adj i j := by
      intro i j
      change (emb i ≠ emb j /\ ((i.val + 1 + 1) % m = j.val + 1 \/ (j.val + 1 + 1) % m = i.val + 1)) ↔
        (i.val + 1 = j.val \/ j.val + 1 = i.val)
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];constructor
      . rintro ⟨_,h⟩;omega
      . intro h;exact ⟨λ he => by have := congrArg Fin.val he;change i.val + 1 = j.val + 1 at this;omega,by omega⟩
    obtain ⟨eP⟩ := (tzb (d - 1)).2.2
    have hd_eq : (d - 1) + 1 = d := by omega
    exact ⟨(ir_homeomorph_induced _ G _ emb hmap hadj).symm.toHomotopyEquiv.trans (hd_eq ▸ eP)⟩
  obtain ⟨c₀,⟨H_C⟩⟩ := (contractible_iff_id_nullhomotopic (IR G (U₀.erase v₀))).mp hC_contr
  obtain ⟨e₀⟩ := hL₀
  obtain ⟨e₁⟩ := hL₁
  let sg₀ := tzq G U₀ v₀ hv₀U₀ d hd c₀ H_C e₀;let c₁ : IR G (U₁.erase v₁) := eC c₀
  let H_C1 : (ContinuousMap.id (IR G (U₁.erase v₁))).Homotopy (ContinuousMap.const (IR G (U₁.erase v₁)) c₁) := {
    toFun := λ q => eC (H_C (q.1,eC.symm q.2))
    continuous_toFun := eC.continuous.comp (H_C.continuous.comp
      (cF.prodMk (eC.symm.continuous.comp cS)))
    map_zero_left := λ x => by simp [H_C.apply_zero]
    map_one_left := λ x => by simp [H_C.apply_one,c₁] }
  let sg₁ := tzq G U₁ v₁ hv₁U₁ d hd c₁ H_C1 e₁;let e0 : ES (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) 1;have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_succ : ∀ j : Fin d,e0 j.succ = 0 := λ j => by simp [e0]
  let rightSp : C(Sp (d + 1),WedgeSpheres (d + 1)) :=
    ⟨λ y => ⟨e0 + y.1,Or.inl (by rw [dist_eq_norm,add_sub_cancel_left];exact mSZ.mp y.2)⟩,
     cSM (cC.add cSV) _⟩
  let leftSp : C(Sp (d + 1),WedgeSpheres (d + 1)) :=
    ⟨λ y => ⟨-e0 - y.1,Or.inr (by
      rw [dist_eq_norm,sub_neg_eq_add,show -e0 - y.1 + e0 = -y.1 by abel,norm_neg]
      exact mSZ.mp y.2)⟩,
     cSM (cC.sub cSV) _⟩
  have he0_norm : ‖e0‖ = 1 := by rw [← mSZ,tz3,Fin.sum_univ_succ];simp [he0_0,he0_succ]
  have hzero_mem : (0 : ES (d + 1)) ∈ {x | dist x e0 = 1 \/ dist x (-e0) = 1} :=
    Or.inl (by rw [dist_zero_left,he0_norm])
  let w0 : WedgeSpheres (d + 1) := ⟨0,hzero_mem⟩
  have hright_south : rightSp (sP d) = w0 := by
    apply tz8;ext i
    cases i using Fin.cases with
    | zero => simp [rightSp,w0,sP,tz0,he0_0]
    | succ j => simp [rightSp,w0,sP,tz0,he0_succ]
  have hleft_south : leftSp (sP d) = w0 := by
    apply tz8;ext i
    cases i using Fin.cases with
    | zero => simp [leftSp,w0,sP,tz0,he0_0]
    | succ j => simp [leftSp,w0,sP,tz0,he0_succ]
  have hwedge_sign : ∀ x : WedgeSpheres (d + 1),
      (0 <= x.1 0 -> dist x.1 e0 = 1) /\ (x.1 0 <= 0 -> dist x.1 (-e0) = 1) /\ (x.1 0 = 0 -> x = w0) := by
    intro x
    have hnorm_e0 : dist x.1 e0 = 1 -> (x.1 0 - 1) ^ 2 + ∑ j : Fin d,(x.1 j.succ) ^ 2 = 1 := λ h => by
      have hm : x.1 - e0 ∈ Metric.sphere (0 : ES (d + 1)) 1 := by rw [mSZ,← dist_eq_norm];exact h
      have hs := (tz3 (x.1 - e0)).mp hm;rw [Fin.sum_univ_succ] at hs
      simpa [he0_0,he0_succ] using hs
    have hnorm_ne0 : dist x.1 (-e0) = 1 -> (x.1 0 + 1) ^ 2 + ∑ j : Fin d,(x.1 j.succ) ^ 2 = 1 := λ h => by
      have hm : x.1 + e0 ∈ Metric.sphere (0 : ES (d + 1)) 1 := by rw [mSZ,← sub_neg_eq_add,← dist_eq_norm];exact h
      have hs := (tz3 (x.1 + e0)).mp hm;rw [Fin.sum_univ_succ] at hs
      simpa [he0_0,he0_succ] using hs
    have hnn : 0 <= ∑ j : Fin d,(x.1 j.succ) ^ 2 := sum_nonneg λ j _ => sq_nonneg _
    have h0eq : x.1 0 = 0 -> x = w0 := λ hx0 => by
      have hsum0 : ∑ j : Fin d,(x.1 j.succ) ^ 2 = 0 := by
        rcases x.2 with h | h
        . have := hnorm_e0 h;rw [hx0] at this;linarith
        . have := hnorm_ne0 h;rw [hx0] at this;linarith
      apply tz8;ext i
      cases i using Fin.cases with
      | zero => exact hx0
      | succ j =>
        exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg λ k _ => sq_nonneg (x.1 k.succ)).mp hsum0 j (mem_univ j))
    refine ⟨λ hge => ?_,λ hle => ?_,h0eq⟩
    . rcases x.2 with h | h
      . exact h
      . have hs := hnorm_ne0 h;have hx0 : x.1 0 = 0 := by nlinarith
        rw [h0eq hx0];rw [dist_zero_left,he0_norm]
    . rcases x.2 with h | h
      . have hs := hnorm_e0 h;have hx0 : x.1 0 = 0 := by nlinarith
        rw [h0eq hx0];rw [dist_zero_left,norm_neg,he0_norm]
      . exact h
  have hU0sub : U₀ ⊆ univ := subset_univ _;have hU1sub : U₁ ⊆ univ := subset_univ _
  have htoU0 : ∀ p : IR G univ,p.1 v₁ = 0 -> ∀ i ∉ U₀,p.1 i = 0 := λ p hp i hi => by
    have : i = v₁ := by by_contra hne;exact hi (mem_erase.mpr ⟨hne,mem_univ i⟩)
    exact this ▸ hp
  have htoU1 : ∀ p : IR G univ,p.1 v₀ = 0 -> ∀ i ∉ U₁,p.1 i = 0 := λ p hp i hi => by
    have : i = v₀ := by by_contra hne;exact hi (mem_erase.mpr ⟨hne,mem_univ i⟩)
    exact this ▸ hp
  let fFun : IR G univ -> WedgeSpheres (d + 1) := λ p =>
    if hp1 : p.1 v₁ = 0 then rightSp (sg₀.toFun ⟨p.1,p.2.1,p.2.2.1,htoU0 p hp1,p.2.2.2.2⟩)
    else leftSp (sg₁.toFun ⟨p.1,p.2.1,p.2.2.1,htoU1 p ((p.2.2.2.2 v₀ v₁ hv01).resolve_right hp1),p.2.2.2.2⟩)
  have hf_cont : Continuous fFun := by
    let P₀ : Set (IR G univ) := {p | p.1 v₁ = 0};let P₁ : Set (IR G univ) := {p | p.1 v₀ = 0};have hP₀ : IsClosed P₀ := iCE ((cA v₁).comp cSV) cC;have hP₁ : IsClosed P₁ := iCE ((cA v₀).comp cSV) cC;have hPcov : P₀ ∪ P₁ = Set.univ := Set.eq_univ_of_forall λ p => (p.2.2.2.2 v₀ v₁ hv01).symm;refine tzf hP₀ hP₁ hPcov ?_ ?_
    . rw [cDR]
      have h0 : Continuous (λ p : P₀ => (⟨p.1.1,p.1.2.1,p.1.2.2.1,htoU0 p.1 p.2,p.1.2.2.2.2⟩ : IR G U₀)) :=
        cSM (cSV.comp cSV) _
      exact (rightSp.continuous.comp (sg₀.toFun.continuous.comp h0)).congr λ p => by
        change _ = fFun p.1;have h : p.1.1 v₁ = 0 := p.2;dsimp only [fFun];rw [dif_pos h];rfl
    . rw [cDR]
      have h1 : Continuous (λ p : P₁ => (⟨p.1.1,p.1.2.1,p.1.2.2.1,htoU1 p.1 p.2,p.1.2.2.2.2⟩ : IR G U₁)) :=
        cSM (cSV.comp cSV) _
      exact (leftSp.continuous.comp (sg₁.toFun.continuous.comp h1)).congr λ p => by
        change _ = fFun p.1;have h0 : p.1.1 v₀ = 0 := p.2;dsimp only [fFun]
        by_cases h1' : p.1.1 v₁ = 0
        . rw [dif_pos h1'];change leftSp (sg₁.toFun _) = rightSp (sg₀.toFun _);rw [sg₀.toFun_del _ h0,sg₁.toFun_del _ h1',hright_south,hleft_south]
        . rw [dif_neg h1'];rfl
  let gFun : WedgeSpheres (d + 1) -> IR G univ := λ x =>
    if hx : 0 <= x.1 0 then
      tz1 G hU0sub (sg₀.invFun ⟨x.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign x).1 hx⟩)
    else
      tz1 G hU1sub (sg₁.invFun ⟨-(x.1 + e0),by
        rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign x).2.1 (le_of_lt (not_le.mp hx))⟩)
  have hinv_eq_c0 : (tz1 G hU0sub (sg₀.invFun (sP d))).1 =
      (tz1 G hU1sub (sg₁.invFun (sP d))).1 := by
    rw [sg₀.invFun_south,sg₁.invFun_south];rfl
  have hwx_cont : Continuous (λ x : WedgeSpheres (d + 1) => x.1 0) :=
    (EuclideanSpace.proj (0 : Fin (d + 1))).continuous.comp cSV
  have hg_cont : Continuous gFun := by
    let Wp : Set (WedgeSpheres (d + 1)) := {x | 0 <= x.1 0};let Wn : Set (WedgeSpheres (d + 1)) := {x | x.1 0 <= 0};have hWp : IsClosed Wp := iCL cC hwx_cont;have hWn : IsClosed Wn := iCL hwx_cont cC;have hWcov : Wp ∪ Wn = Set.univ := Set.eq_univ_of_forall λ x => le_total 0 (x.1 0);refine tzf hWp hWn hWcov ?_ ?_
    . rw [cDR]
      have hr : Continuous (λ x : Wp =>
          (⟨x.1.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign x.1).1 x.2⟩ : Sp (d + 1))) :=
        cSM ((cSV.comp cSV).sub cC) _
      exact ((tz1 G hU0sub).continuous.comp (sg₀.invFun.continuous.comp hr)).congr λ x => by
        change _ = gFun x.1;have h : 0 <= x.1.1 0 := x.2;dsimp only [gFun];rw [dif_pos h];rfl
    . rw [cDR]
      have hl : Continuous (λ x : Wn =>
          (⟨-(x.1.1 + e0),by rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign x.1).2.1 x.2⟩ : Sp (d + 1))) :=
        cSM ((cSV.comp cSV).add cC).neg _
      exact ((tz1 G hU1sub).continuous.comp (sg₁.invFun.continuous.comp hl)).congr λ x => by
        change _ = gFun x.1;have hle : x.1.1 0 <= 0 := x.2;dsimp only [gFun]
        by_cases hge : 0 <= x.1.1 0
        . rw [dif_pos hge];have hx0 : x.1.1 = 0 := congrArg Subtype.val ((hwedge_sign x.1).2.2 (le_antisymm hle hge))
          have hsp1 : (⟨-(x.1.1 + e0),by rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign x.1).2.1 hle⟩ : Sp (d + 1)) = sP d := by
            apply tz8;ext i;change -(x.1.1 i + e0 i) = (sP d).1 i;rw [hx0]
            cases i using Fin.cases with
            | zero => simp [sP,tz0,he0_0]
            | succ j => simp [sP,tz0,he0_succ]
          have hsp2 : (⟨x.1.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign x.1).1 hge⟩ : Sp (d + 1)) = sP d := by
            apply tz8;ext i;change x.1.1 i - e0 i = (sP d).1 i;rw [hx0]
            cases i using Fin.cases with
            | zero => simp [sP,tz0,he0_0]
            | succ j => simp [sP,tz0,he0_succ]
          change tz1 G hU1sub (sg₁.invFun ⟨-(x.1.1 + e0),_⟩) = tz1 G hU0sub (sg₀.invFun ⟨x.1.1 - e0,_⟩);rw [hsp1,hsp2];exact tz8 hinv_eq_c0.symm
        . rw [dif_neg hge];rfl
  let F : C(IR G univ,WedgeSpheres (d + 1)) := ⟨fFun,hf_cont⟩;let G_inv : C(WedgeSpheres (d + 1),IR G univ) := ⟨gFun,hg_cont⟩
  have hFG : (F.comp G_inv).Homotopic (ContinuousMap.id (WedgeSpheres (d + 1))) := by
    let M : I × WedgeSpheres (d + 1) -> WedgeSpheres (d + 1) := λ q =>
      if hx : 0 <= q.2.1 0 then
        rightSp (sg₀.rightHomotopy (q.1,⟨q.2.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign q.2).1 hx⟩))
      else
        leftSp (sg₁.rightHomotopy (q.1,⟨-(q.2.1 + e0),by
          rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign q.2).2.1 (le_of_lt (not_le.mp hx))⟩))
    have hM_cont : Continuous M := by
      let Wp : Set (I × WedgeSpheres (d + 1)) := {q | 0 <= q.2.1 0};let Wn : Set (I × WedgeSpheres (d + 1)) := {q | q.2.1 0 <= 0};have hWp : IsClosed Wp := iCL cC (hwx_cont.comp cS);have hWn : IsClosed Wn := iCL (hwx_cont.comp cS) cC;have hcov : Wp ∪ Wn = Set.univ := Set.eq_univ_of_forall λ q => le_total 0 (q.2.1 0);refine tzf hWp hWn hcov ?_ ?_
      . rw [cDR]
        have hr : Continuous (λ q : Wp =>
            (q.1.1,(⟨q.1.2.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign q.1.2).1 q.2⟩ : Sp (d + 1)))) :=
          (cF.comp cSV).prodMk
            (cSM ((cSV.comp (cS.comp cSV)).sub cC) _)
        exact (rightSp.continuous.comp (sg₀.rightHomotopy.continuous.comp hr)).congr λ q => by
          change _ = M q.1;have h : 0 <= q.1.2.1 0 := q.2;dsimp only [M];rw [dif_pos h];rfl
      . rw [cDR]
        have hl : Continuous (λ q : Wn =>
            (q.1.1,(⟨-(q.1.2.1 + e0),by rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign q.1.2).2.1 q.2⟩ : Sp (d + 1)))) :=
          (cF.comp cSV).prodMk
            (cSM ((cSV.comp (cS.comp cSV)).add cC).neg _)
        exact (leftSp.continuous.comp (sg₁.rightHomotopy.continuous.comp hl)).congr λ q => by
          change _ = M q.1;have hle : q.1.2.1 0 <= 0 := q.2;dsimp only [M]
          by_cases hge : 0 <= q.1.2.1 0
          . rw [dif_pos hge];have hx0 : q.1.2.1 = 0 := congrArg Subtype.val ((hwedge_sign q.1.2).2.2 (le_antisymm hle hge))
            have hsp1 : (⟨-(q.1.2.1 + e0),by rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign q.1.2).2.1 hle⟩ : Sp (d + 1)) = sP d := by
              apply tz8;ext i;change -(q.1.2.1 i + e0 i) = (sP d).1 i;rw [hx0]
              cases i using Fin.cases with
              | zero => simp [sP,tz0,he0_0]
              | succ j => simp [sP,tz0,he0_succ]
            have hsp2 : (⟨q.1.2.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign q.1.2).1 hge⟩ : Sp (d + 1)) = sP d := by
              apply tz8;ext i;change q.1.2.1 i - e0 i = (sP d).1 i;rw [hx0]
              cases i using Fin.cases with
              | zero => simp [sP,tz0,he0_0]
              | succ j => simp [sP,tz0,he0_succ]
            change leftSp (sg₁.rightHomotopy (q.1.1,⟨-(q.1.2.1 + e0),_⟩)) = rightSp (sg₀.rightHomotopy (q.1.1,⟨q.1.2.1 - e0,_⟩));rw [hsp1,hsp2,sg₀.rightHomotopy_south,sg₁.rightHomotopy_south,hright_south,hleft_south]
          . rw [dif_neg hge];rfl
    refine ⟨{
      toFun := M
      continuous_toFun := hM_cont
      map_zero_left := λ x => by
        change M (0,x) = fFun (gFun x);dsimp only [M,gFun]
        by_cases hx : 0 <= x.1 0
        . rw [dif_pos hx,dif_pos hx,sg₀.rightHomotopy.apply_zero];let s0 : Sp (d + 1) := ⟨x.1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign x).1 hx⟩
          have hv10 : (tz1 G hU0sub (sg₀.invFun s0)).1 v₁ = 0 := (sg₀.invFun s0).2.2.2.1 v₁ (by simp [U₀]);change rightSp (sg₀.toFun (sg₀.invFun s0)) = fFun (tz1 G hU0sub (sg₀.invFun s0));dsimp only [fFun];rw [dif_pos hv10];rfl
        . rw [dif_neg hx,dif_neg hx,sg₁.rightHomotopy.apply_zero]
          let s1 : Sp (d + 1) := ⟨-(x.1 + e0),by
            rw [mSZ,norm_neg,← sub_neg_eq_add,← dist_eq_norm];exact (hwedge_sign x).2.1 (le_of_lt (not_le.mp hx))⟩
          change leftSp (sg₁.toFun (sg₁.invFun s1)) = fFun (tz1 G hU1sub (sg₁.invFun s1));dsimp only [fFun]
          by_cases hv10 : (tz1 G hU1sub (sg₁.invFun s1)).1 v₁ = 0
          . rw [dif_pos hv10];have hv00 : (tz1 G hU1sub (sg₁.invFun s1)).1 v₀ = 0 := (sg₁.invFun s1).2.2.2.1 v₀ (by simp [U₁]);rw [sg₀.toFun_del _ hv00,hright_south];rw [sg₁.toFun_del _ hv10,hleft_south]
          . rw [dif_neg hv10];rfl
      map_one_left := λ x => by
        change M (1,x) = x;dsimp only [M]
        by_cases hx : 0 <= x.1 0
        . rw [dif_pos hx,sg₀.rightHomotopy.apply_one];apply tz8;change e0 + (x.1 - e0) = x.1;abel
        . rw [dif_neg hx,sg₁.rightHomotopy.apply_one];apply tz8;change -e0 - (-(x.1 + e0)) = x.1;abel }⟩
  have hGF : (G_inv.comp F).Homotopic (ContinuousMap.id (IR G univ)) := by
    let N1 : I × IR G univ -> IR G univ := λ q =>
      if hp1 : q.2.1 v₁ = 0 then tz1 G hU0sub (sg₀.leftHomotopy1 (q.1,⟨q.2.1,q.2.2.1,q.2.2.2.1,htoU0 q.2 hp1,q.2.2.2.2.2⟩))
      else tz1 G hU1sub (sg₁.leftHomotopy1 (q.1,⟨q.2.1,q.2.2.1,q.2.2.2.1,htoU1 q.2 ((q.2.2.2.2.2 v₀ v₁ hv01).resolve_right hp1),q.2.2.2.2.2⟩))
    let N2 : I × IR G univ -> IR G univ := λ q =>
      if hp1 : q.2.1 v₁ = 0 then tz1 G hU0sub (sg₀.leftHomotopy2 (q.1,⟨q.2.1,q.2.2.1,q.2.2.2.1,htoU0 q.2 hp1,q.2.2.2.2.2⟩))
      else tz1 G hU1sub (sg₁.leftHomotopy2 (q.1,⟨q.2.1,q.2.2.1,q.2.2.2.1,htoU1 q.2 ((q.2.2.2.2.2 v₀ v₁ hv01).resolve_right hp1),q.2.2.2.2.2⟩))
    let D₀ : Set (I × IR G univ) := {q | q.2.1 v₁ = 0};let D₁ : Set (I × IR G univ) := {q | q.2.1 v₀ = 0};have hD₀ : IsClosed D₀ := iCE ((cA v₁).comp (cSV.comp cS)) cC;have hD₁ : IsClosed D₁ := iCE ((cA v₀).comp (cSV.comp cS)) cC;have hDcov : D₀ ∪ D₁ = Set.univ := Set.eq_univ_of_forall λ q => (q.2.2.2.2.2 v₀ v₁ hv01).symm
    have hN1_cont : Continuous N1 := by
      refine tzf hD₀ hD₁ hDcov ?_ ?_
      . rw [cDR]
        have h0 : Continuous (λ q : D₀ => (q.1.1,(⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,htoU0 q.1.2 q.2,q.1.2.2.2.2.2⟩ : IR G U₀))) :=
          (cF.comp cSV).prodMk
            (cSM (cSV.comp (cS.comp cSV)) _)
        exact ((tz1 G hU0sub).continuous.comp (sg₀.leftHomotopy1.continuous.comp h0)).congr λ q => by
          change _ = N1 q.1;have h : q.1.2.1 v₁ = 0 := q.2;dsimp only [N1];rw [dif_pos h];rfl
      . rw [cDR]
        have h1 : Continuous (λ q : D₁ => (q.1.1,(⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,htoU1 q.1.2 q.2,q.1.2.2.2.2.2⟩ : IR G U₁))) :=
          (cF.comp cSV).prodMk
            (cSM (cSV.comp (cS.comp cSV)) _)
        exact ((tz1 G hU1sub).continuous.comp (sg₁.leftHomotopy1.continuous.comp h1)).congr λ q => by
          change _ = N1 q.1;have h0 : q.1.2.1 v₀ = 0 := q.2;dsimp only [N1]
          by_cases h1' : q.1.2.1 v₁ = 0
          . rw [dif_pos h1'];change tz1 G hU1sub (sg₁.leftHomotopy1 (q.1.1,_)) = tz1 G hU0sub (sg₀.leftHomotopy1 (q.1.1,_));rw [sg₀.leftHomotopy1_del _ _ h0,sg₁.leftHomotopy1_del _ _ h1'];rfl
          . rw [dif_neg h1'];rfl
    have hN2_cont : Continuous N2 := by
      refine tzf hD₀ hD₁ hDcov ?_ ?_
      . rw [cDR]
        have h0 : Continuous (λ q : D₀ => (q.1.1,(⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,htoU0 q.1.2 q.2,q.1.2.2.2.2.2⟩ : IR G U₀))) :=
          (cF.comp cSV).prodMk
            (cSM (cSV.comp (cS.comp cSV)) _)
        exact ((tz1 G hU0sub).continuous.comp (sg₀.leftHomotopy2.continuous.comp h0)).congr λ q => by
          change _ = N2 q.1;have h : q.1.2.1 v₁ = 0 := q.2;dsimp only [N2];rw [dif_pos h];rfl
      . rw [cDR]
        have h1 : Continuous (λ q : D₁ => (q.1.1,(⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,htoU1 q.1.2 q.2,q.1.2.2.2.2.2⟩ : IR G U₁))) :=
          (cF.comp cSV).prodMk
            (cSM (cSV.comp (cS.comp cSV)) _)
        exact ((tz1 G hU1sub).continuous.comp (sg₁.leftHomotopy2.continuous.comp h1)).congr λ q => by
          change _ = N2 q.1;have h0 : q.1.2.1 v₀ = 0 := q.2;dsimp only [N2]
          by_cases h1' : q.1.2.1 v₁ = 0
          . rw [dif_pos h1']
            let c : IR G (U₀.erase v₀) := ⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,λ i hi => by
              by_cases hi0 : i = v₀
              . exact hi0 ▸ h0
              . exact htoU0 q.1.2 h1' i λ hiU => hi (mem_erase.mpr ⟨hi0,hiU⟩),q.1.2.2.2.2.2⟩
            have hc0_eq : (⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,htoU0 q.1.2 h1',q.1.2.2.2.2.2⟩ : IR G U₀) =
                tz1 G (erase_subset v₀ U₀) c := rfl
            let c' : IR G (U₁.erase v₁) := eC c
            have hc1_eq : (⟨q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,htoU1 q.1.2 q.2,q.1.2.2.2.2.2⟩ : IR G U₁) =
                tz1 G (erase_subset v₁ U₁) c' := rfl
            change tz1 G hU1sub (sg₁.leftHomotopy2 (q.1.1,_)) = tz1 G hU0sub (sg₀.leftHomotopy2 (q.1.1,_));rw [hc0_eq,hc1_eq,sg₀.leftHomotopy2_del,sg₁.leftHomotopy2_del];rfl
          . rw [dif_neg h1'];rfl
    let mid : C(IR G univ,IR G univ) :=
      ⟨λ p => N1 (1,p),hN1_cont.comp (cC.prodMk cId)⟩
    let hH1 : (G_inv.comp F).Homotopy mid := {
      toFun := N1
      continuous_toFun := hN1_cont
      map_zero_left := λ p => by
        change N1 (0,p) = gFun (fFun p);dsimp only [N1,fFun,gFun]
        by_cases hp1 : p.1 v₁ = 0
        . rw [dif_pos hp1,dif_pos hp1,sg₀.leftHomotopy1.apply_zero];let y0 : Sp (d + 1) := sg₀.toFun ⟨p.1,p.2.1,p.2.2.1,htoU0 p hp1,p.2.2.2.2⟩
          have hge : 0 <= (rightSp y0).1 0 := by change 0 <= e0 0 + y0.1 0;rw [he0_0];linarith [(sCB y0 0).1]
          rw [dif_pos hge]
          congr 1;exact congrArg sg₀.invFun (tz8 (by change y0.1 = e0 + y0.1 - e0;abel))
        . rw [dif_neg hp1,dif_neg hp1,sg₁.leftHomotopy1.apply_zero];let y1 : Sp (d + 1) := sg₁.toFun ⟨p.1,p.2.1,p.2.2.1,htoU1 p ((p.2.2.2.2 v₀ v₁ hv01).resolve_right hp1),p.2.2.2.2⟩
          have hle : (leftSp y1).1 0 <= 0 := by change -e0 0 - y1.1 0 <= 0;rw [he0_0];linarith [(sCB y1 0).1]
          by_cases hge : 0 <= (leftSp y1).1 0
          . rw [dif_pos hge];have h0 : (leftSp y1).1 0 = 0 := le_antisymm hle hge;have hlw0 : leftSp y1 = w0 := (hwedge_sign (leftSp y1)).2.2 h0
            have hsp : y1 = sP d := by
              apply tz8;ext i;have hc := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hlw0)) i
              cases i using Fin.cases with
              | zero => simp [leftSp,w0,sP,tz0,he0_0] at hc ⊢;linarith
              | succ j => simp [leftSp,w0,sP,tz0,he0_succ] at hc ⊢;linarith
            have hsp2 : (⟨(leftSp y1).1 - e0,by rw [mSZ,← dist_eq_norm];exact (hwedge_sign (leftSp y1)).1 hge⟩ : Sp (d + 1)) = sP d := by
              apply tz8;ext i;change (leftSp y1).1 i - e0 i = (sP d).1 i;rw [show (leftSp y1).1 = 0 from congrArg Subtype.val hlw0]
              cases i using Fin.cases with
              | zero => simp [sP,tz0,he0_0]
              | succ j => simp [sP,tz0,he0_succ]
            change tz1 G hU1sub (sg₁.invFun y1) = tz1 G hU0sub (sg₀.invFun ⟨(leftSp y1).1 - e0,_⟩);rw [hsp2,hsp];exact tz8 hinv_eq_c0.symm
          . rw [dif_neg hge]
            congr 1;exact congrArg sg₁.invFun (tz8 (by change y1.1 = -(-e0 - y1.1 + e0);abel))
      map_one_left := λ _ => rfl }
    let hH2 : mid.Homotopy (ContinuousMap.id (IR G univ)) := {
      toFun := N2
      continuous_toFun := hN2_cont
      map_zero_left := λ p => by
        change N2 (0,p) = N1 (1,p);dsimp only [N2,N1]
        by_cases hp1 : p.1 v₁ = 0
        . rw [dif_pos hp1,dif_pos hp1,sg₀.leftHomotopy1.apply_one,sg₀.leftHomotopy2.apply_zero]
        . rw [dif_neg hp1,dif_neg hp1,sg₁.leftHomotopy1.apply_one,sg₁.leftHomotopy2.apply_zero]
      map_one_left := λ p => by
        change N2 (1,p) = p;dsimp only [N2]
        by_cases hp1 : p.1 v₁ = 0
        . rw [dif_pos hp1,sg₀.leftHomotopy2.apply_one];rfl
        . rw [dif_neg hp1,sg₁.leftHomotopy2.apply_one];rfl }
    exact ⟨hH1.trans hH2⟩
  exact ⟨⟨F,G_inv,hGF,hFG⟩⟩
end OMA.Arxiv2009.Top

namespace OMA.Arxiv2009.Kim
open OMA.S_arxiv_2009_11077
open scoped BigOperators Classical
open Finset Module
abbrev qMk := @Submodule.Quotient.mk
abbrev SG (n : ℕ) := SimpleGraph (Fin n)
abbrev FS (n : ℕ) := Finset (Fin n)
abbrev kzH := ContractibleSpace
abbrev Sp := SphereIn
abbrev kzp := @LinearMap.finrank_range_add_finrank_ker
section SimplicialHomology
variable {n : ℕ} (G : SG n)
abbrev ISx (U : FS n) (k : ℕ) : Type :=
  {s : FS n // s.card = k /\ s ⊆ U /\ G.IsIndepSet (s : Set (Fin n))}
abbrev kzf (U : FS n) (k : ℕ) : Type :=
  ISx G U k -> ℚ
def kzm (s : FS n) (x : Fin n) : ℕ :=
  (s.filter (· < x)).card
lemma kzc {s : FS n} {x y : Fin n} (hxy : x < y) :
    kzm (insert y s) x = kzm s x := by
  unfold kzm
  congr 1
  ext z;simp only [mem_filter,mem_insert];constructor
  . rintro ⟨rfl | hz,hzx⟩
    . exact absurd (lt_trans hxy hzx) (lt_irrefl _)
    . exact ⟨hz,hzx⟩
  . rintro ⟨hz,hzx⟩
    exact ⟨Or.inr hz,hzx⟩
lemma kzd {s : FS n} {x y : Fin n} (hy : y ∉ s) (hyx : y < x) :
    kzm (insert y s) x = kzm s x + 1 := by
  unfold kzm
  have h : (insert y s).filter (· < x) = insert y (s.filter (· < x)) := by
    ext z;simp only [mem_filter,mem_insert];constructor
    . rintro ⟨rfl | hz,hzx⟩
      . exact Or.inl rfl
      . exact Or.inr ⟨hz,hzx⟩
    . rintro (rfl | ⟨hz,hzx⟩)
      . exact ⟨Or.inl rfl,hyx⟩
      . exact ⟨Or.inr hz,hzx⟩
  rw [h,card_insert_of_notMem];simp [hy]
lemma kzn {s : FS n} {x : Fin n}
    (hs : G.IsIndepSet (s : Set (Fin n))) :
    G.IsIndepSet ((insert x s : FS n) : Set (Fin n)) ↔ ∀ y ∈ s,¬ G.Adj x y := by
  constructor
  . intro h y hy hadj;exact h (by simp) (by simp [hy]) (G.ne_of_adj hadj) hadj
  . intro h a ha b hb hab hadj;simp only [Finset.coe_insert,Set.mem_insert_iff,mem_coe] at ha hb;rcases ha with rfl | ha <;> rcases hb with rfl | hb
    . exact hab rfl
    . exact h b hb hadj
    . exact h a ha hadj.symm
    . exact hs ha hb hab hadj
def kzk (U : FS n) (k : ℕ) :
    kzf G U (k + 1) →ₗ[ℚ] kzf G U k :=
  open scoped Classical in
  { toFun := λ c t =>
      ∑ x : Fin n,
        if h : x ∈ U /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))
        then (-1 : ℚ) ^ kzm t.1 x *
          c ⟨insert x t.1,by rw [card_insert_of_notMem h.2.1,t.2.1],
             insert_subset_iff.mpr ⟨h.1,t.2.2.1⟩,h.2.2⟩
        else 0
    map_add' := λ c₁ c₂ => by
      ext t;simp only [Pi.add_apply,← Finset.sum_add_distrib];refine sum_congr rfl λ x _ => ?_
      split_ifs <;> ring
    map_smul' := λ r c => by
      ext t;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum];refine sum_congr rfl λ x _ => ?_
      split_ifs <;> ring }
lemma kzx (U : FS n) (k : ℕ) (c : kzf G U (k + 1)) (t : ISx G U k) :
    open scoped Classical in
    kzk G U k c t = ∑ x : Fin n,
      if h : x ∈ U /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))
      then (-1 : ℚ) ^ kzm t.1 x *
        c ⟨insert x t.1,by rw [card_insert_of_notMem h.2.1,t.2.1],
           insert_subset_iff.mpr ⟨h.1,t.2.2.1⟩,h.2.2⟩
      else 0 := rfl
lemma kzl (U : FS n) (k : ℕ) :
    (kzk G U k).comp (kzk G U (k + 1)) = 0 := by
  classical
  refine LinearMap.ext λ c => funext λ r => ?_;simp only [LinearMap.comp_apply,LinearMap.zero_apply,Pi.zero_apply,kzx]
  have hterm : ∀ x : Fin n,
      (if hx : x ∈ U /\ x ∉ r.1 /\ G.IsIndepSet ((insert x r.1 : FS n) : Set (Fin n))
       then (-1 : ℚ) ^ kzm r.1 x *
         ∑ y : Fin n,
           if hy : y ∈ U /\ y ∉ insert x r.1 ∧
             G.IsIndepSet ((insert y (insert x r.1) : FS n) : Set (Fin n))
           then (-1 : ℚ) ^ kzm (insert x r.1) y *
             c ⟨insert y (insert x r.1),
                by rw [card_insert_of_notMem hy.2.1,card_insert_of_notMem hx.2.1,
                       r.2.1],
                insert_subset_iff.mpr ⟨hy.1,insert_subset_iff.mpr ⟨hx.1,r.2.2.1⟩⟩,
                hy.2.2⟩
           else 0
       else 0) =
      ∑ y : Fin n,
        if hxy : x ≠ y /\ x ∈ U /\ y ∈ U /\ x ∉ r.1 /\ y ∉ r.1 ∧
          G.IsIndepSet ((insert y (insert x r.1) : FS n) : Set (Fin n))
        then (-1 : ℚ) ^ (kzm r.1 x + kzm (insert x r.1) y) *
          c ⟨insert y (insert x r.1),
             by rw [card_insert_of_notMem (by simp [hxy.1.symm,hxy.2.2.2.2.1]),
                    card_insert_of_notMem hxy.2.2.2.1,r.2.1],
             insert_subset_iff.mpr ⟨hxy.2.2.1,
               insert_subset_iff.mpr ⟨hxy.2.1,r.2.2.1⟩⟩,
             hxy.2.2.2.2.2⟩
        else 0 := by
    intro x
    split_ifs with hx
    . rw [Finset.mul_sum];refine sum_congr rfl λ y _ => ?_
      by_cases hy : y ∈ U /\ y ∉ insert x r.1 ∧
          G.IsIndepSet ((insert y (insert x r.1) : FS n) : Set (Fin n))
      . have hxy : x ≠ y /\ x ∈ U /\ y ∈ U /\ x ∉ r.1 /\ y ∉ r.1 ∧
            G.IsIndepSet ((insert y (insert x r.1) : FS n) : Set (Fin n)) := by
          refine ⟨?_,hx.1,hy.1,hx.2.1,?_,hy.2.2⟩
          . intro h;subst h;exact hy.2.1 (mem_insert_self _ _)
          . intro h;exact hy.2.1 (mem_insert_of_mem h)
        rw [dif_pos hy,dif_pos hxy,pow_add,mul_assoc]
      . have hxy : ¬ (x ≠ y /\ x ∈ U /\ y ∈ U /\ x ∉ r.1 /\ y ∉ r.1 ∧
            G.IsIndepSet ((insert y (insert x r.1) : FS n) : Set (Fin n))) := by
          rintro ⟨hne,_,hyU,_,hyr,hind⟩
          exact hy ⟨hyU,by simp [hne.symm,hyr],hind⟩
        rw [dif_neg hy,dif_neg hxy,mul_zero]
    . symm
      apply sum_eq_zero;intro y _
      split_ifs with hxy
      . exfalso;apply hx;refine ⟨hxy.2.1,hxy.2.2.2.1,?_⟩;intro a ha b hb hab
        exact hxy.2.2.2.2.2 (by rw [Finset.coe_insert];exact Set.mem_insert_of_mem _ ha)
          (by rw [Finset.coe_insert];exact Set.mem_insert_of_mem _ hb) hab
      . rfl
  simp_rw [hterm]
  let F : Fin n × Fin n -> ℚ := λ p =>
    if hxy : p.1 ≠ p.2 /\ p.1 ∈ U /\ p.2 ∈ U /\ p.1 ∉ r.1 /\ p.2 ∉ r.1 ∧
      G.IsIndepSet ((insert p.2 (insert p.1 r.1) : FS n) : Set (Fin n))
    then (-1 : ℚ) ^ (kzm r.1 p.1 + kzm (insert p.1 r.1) p.2) *
      c ⟨insert p.2 (insert p.1 r.1),
         by rw [card_insert_of_notMem (by simp [hxy.1.symm,hxy.2.2.2.2.1]),
                card_insert_of_notMem hxy.2.2.2.1,r.2.1],
         insert_subset_iff.mpr ⟨hxy.2.2.1,
           insert_subset_iff.mpr ⟨hxy.2.1,r.2.2.1⟩⟩,
         hxy.2.2.2.2.2⟩
    else 0
  have hsum : (∑ x : Fin n,∑ y : Fin n,F (x,y)) = ∑ p : Fin n × Fin n,F p :=
    (Fintype.sum_prod_type F).symm
  change ∑ x : Fin n,∑ y : Fin n,F (x,y) = 0;rw [hsum]
  have hskew : ∀ p : Fin n × Fin n,F (p.2,p.1) = -F p := by
    intro ⟨x,y⟩;dsimp only [F];have hcomm : insert x (insert y r.1) = insert y (insert x r.1) := Finset.insert_comm x y r.1
    by_cases hxy : x ≠ y /\ x ∈ U /\ y ∈ U /\ x ∉ r.1 /\ y ∉ r.1 ∧
        G.IsIndepSet ((insert y (insert x r.1) : FS n) : Set (Fin n))
    . have hyx : y ≠ x /\ y ∈ U /\ x ∈ U /\ y ∉ r.1 /\ x ∉ r.1 ∧
          G.IsIndepSet ((insert x (insert y r.1) : FS n) : Set (Fin n)) := by
        refine ⟨hxy.1.symm,hxy.2.2.1,hxy.2.1,hxy.2.2.2.2.1,hxy.2.2.2.1,?_⟩;rw [hcomm];exact hxy.2.2.2.2.2
      rw [dif_pos hxy,dif_pos hyx];rcases lt_or_gt_of_ne hxy.1 with hlt | hgt
      . rw [kzd hxy.2.2.2.1 hlt,kzc hlt,← neg_mul]
        refine congrArg₂ (· * ·) ?_ (congrArg c (Subtype.ext hcomm))
        have hpos : kzm r.1 x + (kzm r.1 y + 1) = (kzm r.1 y + kzm r.1 x) + 1 := by omega
        rw [hpos,pow_succ];ring
      . rw [kzc hgt,kzd hxy.2.2.2.2.1 hgt,← neg_mul]
        refine congrArg₂ (· * ·) ?_ (congrArg c (Subtype.ext hcomm))
        have hpos : kzm r.1 y + (kzm r.1 x + 1) = (kzm r.1 x + kzm r.1 y) + 1 := by omega
        rw [hpos,pow_succ];ring
    . have hyx : ¬ (y ≠ x /\ y ∈ U /\ x ∈ U /\ y ∉ r.1 /\ x ∉ r.1 ∧
          G.IsIndepSet ((insert x (insert y r.1) : FS n) : Set (Fin n))) := by
        rintro ⟨hne,hyU,hxU,hyr,hxr,hind⟩
        apply hxy;refine ⟨hne.symm,hxU,hyU,hxr,hyr,?_⟩;rw [← hcomm];exact hind
      rw [dif_neg hxy,dif_neg hyx,neg_zero]
  have h2 : (∑ p : Fin n × Fin n,F p) + (∑ p : Fin n × Fin n,F p) = 0 := by
    calc (∑ p : Fin n × Fin n,F p) + (∑ p : Fin n × Fin n,F p)
        = (∑ p : Fin n × Fin n,F p) + (∑ p : Fin n × Fin n,F (p.2,p.1)) := by
          congr 1
          exact (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) F).symm
      _ = ∑ p : Fin n × Fin n,(F p + F (p.2,p.1)) := (Finset.sum_add_distrib).symm
      _ = 0 := sum_eq_zero λ p _ => by rw [hskew p,add_neg_cancel]
  linarith
def cyc (U : FS n) : (k : ℕ) -> Submodule ℚ (kzf G U k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (kzk G U k)
def bdr (U : FS n) (k : ℕ) : Submodule ℚ (kzf G U k) :=
  LinearMap.range (kzk G U k)
lemma kzq (U : FS n) :
    ∀ k : ℕ,bdr G U k <= cyc G U k
  | 0 => le_top
  | k + 1 => by
    intro x hx
    obtain ⟨y,rfl⟩ := hx
    change kzk G U k (kzk G U (k + 1) y) = 0;have h := congrFun (congrArg DFunLike.coe (kzl G U k)) y
    simpa using h
abbrev kzw (U : FS n) (k : ℕ) : Type :=
  (cyc G U k) ⧸ (bdr G U k).comap (cyc G U k).subtype
def kz1 (U : FS n) (k : ℕ) : ℕ :=
  finrank ℚ (kzw G U k)
lemma kze (U : FS n) (k : ℕ) :
    finrank ℚ (bdr G U k) <= finrank ℚ (cyc G U k) :=
  Submodule.finrank_mono (kzq G U k)
lemma kzh (U : FS n) (k : ℕ) :
    kz1 G U k = finrank ℚ (cyc G U k) - finrank ℚ (bdr G U k) := by
  have hle := kzq G U k
  have h1 : kz1 G U k +
      finrank ℚ ((bdr G U k).comap (cyc G U k).subtype) =
      finrank ℚ (cyc G U k) :=
    Submodule.finrank_quotient_add_finrank ((bdr G U k).comap (cyc G U k).subtype)
  have h2 : finrank ℚ ((bdr G U k).comap (cyc G U k).subtype) =
      finrank ℚ (bdr G U k) := by
    have he : ((bdr G U k).comap (cyc G U k).subtype) ≃ₗ[ℚ] bdr G U k :=
      { toFun := λ x => ⟨x.1.1,x.2⟩
        invFun := λ y => ⟨⟨y.1,hle y.2⟩,y.2⟩
        left_inv := λ _ => rfl
        right_inv := λ _ => rfl
        map_add' := λ _ _ => rfl
        map_smul' := λ _ _ => rfl }
    exact he.finrank_eq
  omega
lemma kzP (U : FS n) (k : ℕ) (hk : U.card < k) :
    kz1 G U k = 0 := by
  classical
  have hempty : IsEmpty (ISx G U k) := by refine ⟨λ s => ?_⟩;have := Finset.card_le_card s.2.2.1;omega
  have h0 : finrank ℚ (kzf G U k) = 0 := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_zero]
  have hle : finrank ℚ (cyc G U k) <= finrank ℚ (kzf G U k) :=
    Submodule.finrank_le _
  rw [kzh];omega
lemma kzD (U : FS n) :
    open scoped Classical in
    (∑ k ∈ range (n + 1),(-1 : ℤ) ^ k * (kz1 G U k : ℤ)) =
      ∑ s ∈ U.powerset,if G.IsIndepSet (s : Set (Fin n)) then (-1 : ℤ) ^ s.card else 0 := by
  classical
  have hcz : ∀ k : ℕ,(kz1 G U k : ℤ) =
      (finrank ℚ (cyc G U k) : ℤ) - (finrank ℚ (bdr G U k) : ℤ) := by
    intro k;rw [kzh,Nat.cast_sub (kze G U k)]
  have hrn : ∀ k : ℕ,(finrank ℚ (bdr G U k) : ℤ) +
      (finrank ℚ (cyc G U (k + 1)) : ℤ) = (finrank ℚ (kzf G U (k + 1)) : ℤ) := by
    intro k;have h := kzp (kzk G U k)
    exact_mod_cast h
  have h0 : (finrank ℚ (cyc G U 0) : ℤ) = (finrank ℚ (kzf G U 0) : ℤ) := by change (finrank ℚ (⊤ : Submodule ℚ (kzf G U 0)) : ℤ) = _;rw [finrank_top]
  have htop : finrank ℚ (bdr G U n) = 0 := by
    have hempty : IsEmpty (ISx G U (n + 1)) := by
      refine ⟨λ s => ?_⟩
      have hle : s.1.card <= n := by
        calc s.1.card <= (univ : FS n).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega
    have h1 := hrn n
    have h2 : finrank ℚ (kzf G U (n + 1)) = 0 := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_zero]
    omega
  have htele : ∀ m : ℕ,
      (∑ k ∈ range (m + 1),(-1 : ℤ) ^ k * (kz1 G U k : ℤ)) +
        (-1 : ℤ) ^ m * (finrank ℚ (bdr G U m) : ℤ) =
      (∑ k ∈ range (m + 1),(-1 : ℤ) ^ k * (finrank ℚ (kzf G U k) : ℤ)) := by
    intro m
    induction m with
    | zero =>
      simp [hcz 0,h0]
    | succ m ih =>
      rw [Finset.sum_range_succ (n := m + 1),Finset.sum_range_succ (n := m + 1)]
      have hstep := hrn m;have hbm := hcz (m + 1);have hpow1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ];ring
      linear_combination ih - (-1 : ℤ) ^ m * hstep - (-1 : ℤ) ^ m * hbm +
        ((kz1 G U (m + 1) : ℤ) + (finrank ℚ (bdr G U (m + 1)) : ℤ) -
          (finrank ℚ (kzf G U (m + 1)) : ℤ)) * hpow1
  have hfinal := htele n;rw [htop,Nat.cast_zero,mul_zero,add_zero] at hfinal;rw [hfinal]
  have hcard : ∀ k : ℕ,(finrank ℚ (kzf G U k) : ℤ) =
      ((U.powerset.filter λ s : FS n => s.card = k /\ G.IsIndepSet (s : Set (Fin n))).card : ℤ) := by
    intro k;rw [Module.finrank_fintype_fun_eq_card]
    congr 1
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := λ s => ⟨s.1,mem_filter.mpr
          ⟨mem_powerset.mpr s.2.2.1,s.2.1,s.2.2.2⟩⟩
        invFun := λ s => ⟨s.1,(mem_filter.mp s.2).2.1,
          mem_powerset.mp (mem_filter.mp s.2).1,
          (mem_filter.mp s.2).2.2⟩
        left_inv := λ _ => rfl
        right_inv := λ _ => rfl }
  simp_rw [hcard]
  have hfiber : (∑ s ∈ U.powerset,if G.IsIndepSet (s : Set (Fin n)) then (-1 : ℤ) ^ s.card else 0) =
      ∑ k ∈ range (n + 1),
        ∑ s ∈ U.powerset.filter (λ s : FS n => s.card = k),
          if G.IsIndepSet (s : Set (Fin n)) then (-1 : ℤ) ^ s.card else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
    intro s _;rw [mem_range]
    have hle : s.card <= n := by
      calc s.card <= (univ : FS n).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  rw [hfiber];refine sum_congr rfl λ k _ => ?_;rw [← Finset.sum_filter,Finset.filter_filter]
  have hconst : ∀ s ∈ U.powerset.filter (λ s : FS n => s.card = k /\ G.IsIndepSet (s : Set (Fin n))),
      (-1 : ℤ) ^ s.card = (-1 : ℤ) ^ k := by
    intro s hs;rw [(mem_filter.mp hs).2.1]
  rw [sum_congr rfl hconst,Finset.sum_const,nsmul_eq_mul,mul_comm]
section VertexLES
variable (U : FS n) (v : Fin n) (hv : v ∈ U)
def kz9 : FS n := U.erase v
def kz5 : FS n :=
  open scoped Classical in U.filter (λ u => u ≠ v /\ ¬ G.Adj v u)
lemma kzu : kz5 G U v ⊆ kz9 U v := by
  classical
  intro u hu;simp only [kz5,mem_filter] at hu;exact mem_erase.mpr ⟨hu.2.1,hu.1⟩
lemma kzj : kz9 U v ⊆ U := erase_subset v U
def iCh (k : ℕ) : kzf G (kz9 U v) k →ₗ[ℚ] kzf G U k :=
  open scoped Classical in
  { toFun := λ c s =>
      if h : s.1 ⊆ kz9 U v then c ⟨s.1,s.2.1,h,s.2.2.2⟩ else 0
    map_add' := λ c₁ c₂ => by ext s;simp only [Pi.add_apply];split_ifs <;> simp
    map_smul' := λ r c => by ext s;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];split_ifs <;> simp }
def pCh (k : ℕ) : kzf G U (k + 1) →ₗ[ℚ] kzf G (kz5 G U v) k :=
  open scoped Classical in
  { toFun := λ c t =>
      have hv_not : v ∉ t.1 := λ h => by
        have := (mem_filter.mp (t.2.2.1 h)).2.1;exact this rfl
      have hind : G.IsIndepSet ((insert v t.1 : FS n) : Set (Fin n)) :=
        (kzn G t.2.2.2).mpr λ u hu => (mem_filter.mp (t.2.2.1 hu)).2.2
      (-1 : ℚ) ^ kzm t.1 v *
        c ⟨insert v t.1,by rw [card_insert_of_notMem hv_not,t.2.1],
           insert_subset_iff.mpr ⟨hv,t.2.2.1.trans ((kzu G U v).trans (kzj U v))⟩,
           hind⟩
    map_add' := λ c₁ c₂ => by ext t;simp only [Pi.add_apply];ring
    map_smul' := λ r c => by ext t;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring }
def lCh (k : ℕ) : kzf G (kz5 G U v) k →ₗ[ℚ] kzf G U (k + 1) :=
  open scoped Classical in
  { toFun := λ d s =>
      if h : v ∈ s.1 then
        let t := s.1.erase v
        have ht_sub : t ⊆ kz5 G U v := by
          intro u hu
          obtain ⟨hne,hus⟩ := mem_erase.mp hu
          refine mem_filter.mpr ⟨s.2.2.1 hus,hne,?_⟩;intro hadj;exact s.2.2.2 h hus hne.symm hadj
        (-1 : ℚ) ^ kzm t v * d ⟨t,by rw [card_erase_of_mem h,s.2.1];simp,ht_sub,
          s.2.2.2.mono (by simp [t])⟩
      else 0
    map_add' := λ d₁ d₂ => by
      ext s;simp only [Pi.add_apply];split_ifs <;> ring
    map_smul' := λ r d => by
      ext s;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];split_ifs <;> ring }
lemma kz4 (k : ℕ) (d : kzf G (kz5 G U v) k) :
    pCh G U v hv k (lCh G U v k d) = d := by
  classical
  ext t;dsimp only [pCh,lCh,LinearMap.coe_mk,AddHom.coe_mk];have hv_not : v ∉ t.1 := λ h => (mem_filter.mp (t.2.2.1 h)).2.1 rfl;rw [dif_pos (mem_insert_self v t.1)];have her : (insert v t.1).erase v = t.1 := Finset.erase_insert hv_not;have hdeq : ∀ h1,d ⟨(insert v t.1).erase v,h1⟩ = d t := λ _ => congrArg d (Subtype.ext her);rw [hdeq,her,← mul_assoc,← pow_add,← two_mul,pow_mul];norm_num
lemma kz8 (k : ℕ) : Function.Injective (iCh G U v k) := by
  classical
  intro c₁ c₂ h;ext s;have h1 := congrFun h ⟨s.1,s.2.1,s.2.2.1.trans (kzj U v),s.2.2.2⟩
  simpa [iCh,s.2.2.1] using h1
lemma kz0 (k : ℕ) :
    LinearMap.ker (pCh G U v hv k) = LinearMap.range (iCh G U v (k + 1)) := by
  classical
  ext c;constructor
  . intro hc;refine ⟨λ s => c ⟨s.1,s.2.1,s.2.2.1.trans (kzj U v),s.2.2.2⟩,?_⟩;ext s;dsimp only [iCh,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hsub : s.1 ⊆ kz9 U v
    . rw [dif_pos hsub]
    . rw [dif_neg hsub]
      have hvs : v ∈ s.1 := by by_contra hnv;apply hsub;intro u hu;exact mem_erase.mpr ⟨λ heq => hnv (heq ▸ hu),s.2.2.1 hu⟩
      let t : ISx G (kz5 G U v) k :=
        ⟨s.1.erase v,by rw [card_erase_of_mem hvs,s.2.1];simp,
         λ u hu => by
           obtain ⟨hne,hus⟩ := mem_erase.mp hu
           exact mem_filter.mpr ⟨s.2.2.1 hus,hne,λ hadj => s.2.2.2 hvs hus hne.symm hadj⟩,
         s.2.2.2.mono (by simp)⟩
      have ht0 := congrFun hc t;dsimp only [pCh,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at ht0;have hins : insert v t.1 = s.1 := insert_erase hvs;have hceq : ∀ h1,c ⟨insert v t.1,h1⟩ = c s := λ _ => congrArg c (Subtype.ext hins);rw [hceq] at ht0;have hne : (-1 : ℚ) ^ kzm t.1 v ≠ 0 := by positivity
      exact (mul_eq_zero.mp ht0).resolve_left hne |>.symm
  . rintro ⟨d,rfl⟩
    ext t;dsimp only [pCh,iCh,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
    have hnot : ¬ insert v t.1 ⊆ kz9 U v := λ h =>
      (mem_erase.mp (h (mem_insert_self v t.1))).1 rfl
    rw [dif_neg hnot,mul_zero]
lemma kz7 (k : ℕ) (c : kzf G (kz9 U v) (k + 1)) :
    kzk G U k (iCh G U v (k + 1) c) = iCh G U v k (kzk G (kz9 U v) k c) := by
  classical
  ext t;simp only [kzx,iCh,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases ht : t.1 ⊆ kz9 U v
  . rw [dif_pos ht];refine sum_congr rfl λ x _ => ?_
    by_cases hxv : x = v
    . subst hxv
      have hnot : ¬ insert x t.1 ⊆ kz9 U x := λ h =>
        (mem_erase.mp (h (mem_insert_self x t.1))).1 rfl
      have hnot2 : x ∉ kz9 U x := notMem_erase x U
      have hneg : ¬ (x ∈ kz9 U x /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))) :=
        λ h => hnot2 h.1
      rw [dif_neg hneg]
      by_cases h1 : x ∈ U /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))
      . rw [dif_pos h1,dif_neg hnot,mul_zero]
      . rw [dif_neg h1]
    . have hxmem : x ∈ U ↔ x ∈ kz9 U v := by simp [kz9,hxv]
      have hins : insert x t.1 ⊆ kz9 U v ↔ x ∈ kz9 U v := by
        constructor
        . intro h;exact h (mem_insert_self x t.1)
        . intro h;exact insert_subset_iff.mpr ⟨h,ht⟩
      by_cases h1 : x ∈ U /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))
      . have h2 : x ∈ kz9 U v /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n)) :=
          ⟨hxmem.mp h1.1,h1.2⟩
        rw [dif_pos h1,dif_pos (hins.mpr h2.1),dif_pos h2]
      . have h2 : ¬ (x ∈ kz9 U v /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))) :=
          λ h => h1 ⟨hxmem.mpr h.1,h.2⟩
        rw [dif_neg h1,dif_neg h2]
  . rw [dif_neg ht];apply sum_eq_zero;intro x _
    split_ifs with h1 h2
    . exfalso;exact ht ((subset_insert x t.1).trans h2)
    . simp
    . rfl
lemma kzb (k : ℕ) (c : kzf G U (k + 2)) :
    pCh G U v hv k (kzk G U (k + 1) c) =
      - kzk G (kz5 G U v) k (pCh G U v hv (k + 1) c) := by
  classical
  ext t
  simp only [pCh,kzx,LinearMap.coe_mk,AddHom.coe_mk,Pi.neg_apply,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  have hvt : v ∉ t.1 := λ h => (mem_filter.mp (t.2.2.1 h)).2.1 rfl;refine sum_congr rfl λ x _ => ?_
  by_cases h1 : x ∈ U /\ x ∉ insert v t.1 ∧
      G.IsIndepSet ((insert x (insert v t.1) : FS n) : Set (Fin n))
  . have hxv : x ≠ v := λ h => h1.2.1 (h ▸ mem_insert_self v t.1);have hxt : x ∉ t.1 := λ h => h1.2.1 (mem_insert_of_mem h)
    have hnotadj : ¬ G.Adj v x := λ hadj =>
      h1.2.2 (by simp) (by simp) hxv.symm hadj
    have hxL : x ∈ kz5 G U v := mem_filter.mpr ⟨h1.1,hxv,hnotadj⟩
    have hind2 : G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n)) :=
      h1.2.2.mono (by
        intro y hy;simp only [Finset.coe_insert,Set.mem_insert_iff] at hy ⊢;rcases hy with rfl | hy
        . exact Or.inl rfl
        . exact Or.inr (Or.inr hy))
    have h2 : x ∈ kz5 G U v /\ x ∉ t.1 /\ G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n)) :=
      ⟨hxL,hxt,hind2⟩
    rw [dif_pos h1,dif_pos h2];have hcomm : insert x (insert v t.1) = insert v (insert x t.1) := Finset.insert_comm x v t.1;rcases lt_or_gt_of_ne hxv with hlt | hgt
    . rw [kzc hlt,kzd hxt hlt,← mul_assoc,← neg_mul,← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (congrArg c (Subtype.ext hcomm))
      rw [pow_succ];ring
    . rw [kzd hvt hgt,kzc hgt,← mul_assoc,← neg_mul,← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (congrArg c (Subtype.ext hcomm))
      rw [pow_succ];ring
  . have h2 : ¬ (x ∈ kz5 G U v /\ x ∉ t.1 ∧
        G.IsIndepSet ((insert x t.1 : FS n) : Set (Fin n))) := by
      rintro ⟨hxL,hxt,hind2⟩
      obtain ⟨hxU,hxv,hnotadj⟩ := mem_filter.mp hxL
      apply h1;refine ⟨hxU,by simp [hxv,hxt],?_⟩
      rw [Finset.insert_comm];refine (kzn G hind2).mpr λ y hy => ?_;rcases mem_insert.mp hy with rfl | hy
      . exact hnotadj
      . exact (mem_filter.mp (t.2.2.1 hy)).2.2
    rw [dif_neg h1,dif_neg h2,mul_zero,neg_zero]
def kzr (k : ℕ) : cyc G (kz9 U v) k →ₗ[ℚ] cyc G U k :=
  { toFun := λ z => ⟨iCh G U v k z.1,by
      cases k with
      | zero => trivial
      | succ k =>
        change kzk G U k (iCh G U v (k + 1) z.1) = 0;rw [kz7,show kzk G (kz9 U v) k z.1 = 0 from z.2,map_zero]⟩
    map_add' := λ _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := λ _ _ => Subtype.ext (map_smul _ _ _) }
def iHm (k : ℕ) : kzw G (kz9 U v) k →ₗ[ℚ] kzw G U k :=
  Submodule.mapQ _ _ (kzr G U v k)
    (by
      intro z hz
      obtain ⟨w,hw⟩ := hz
      exact ⟨iCh G U v (k + 1) w,by
        change kzk G U k (iCh G U v (k + 1) w) = iCh G U v k z.1;rw [kz7,hw];rfl⟩)
def kzi (k : ℕ) : cyc G U (k + 1) →ₗ[ℚ] cyc G (kz5 G U v) k :=
  { toFun := λ z => ⟨pCh G U v hv k z.1,by
      cases k with
      | zero => trivial
      | succ k =>
        change kzk G (kz5 G U v) k (pCh G U v hv (k + 1) z.1) = 0;have h := kzb G U v hv k z.1;have hz0 : kzk G U (k + 1) z.1 = 0 := z.2;rw [hz0,map_zero] at h;exact neg_eq_zero.mp h.symm⟩
    map_add' := λ _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := λ _ _ => Subtype.ext (map_smul _ _ _) }
def pHm (k : ℕ) : kzw G U (k + 1) →ₗ[ℚ] kzw G (kz5 G U v) k :=
  Submodule.mapQ _ _ (kzi G U v hv k)
    (by
      intro z hz
      obtain ⟨w,hw⟩ := hz
      refine ⟨-pCh G U v hv (k + 1) w,?_⟩;change kzk G (kz5 G U v) k (-pCh G U v hv (k + 1) w) = pCh G U v hv k z.1;rw [map_neg,← kzb,hw];rfl)
def rCh (k : ℕ) : kzf G U k →ₗ[ℚ] kzf G (kz9 U v) k :=
  { toFun := λ c s => c ⟨s.1,s.2.1,s.2.2.1.trans (kzj U v),s.2.2.2⟩
    map_add' := λ _ _ => rfl
    map_smul' := λ _ _ => rfl }
lemma kz2 (k : ℕ) {c : kzf G U k}
    (hc : c ∈ LinearMap.range (iCh G U v k)) :
    iCh G U v k (rCh G U v k c) = c := by
  classical
  obtain ⟨a,rfl⟩ := hc
  congr 1
  ext s;dsimp only [rCh,iCh,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_pos s.2.2.1]
include hv in
lemma kz3 (k : ℕ) (z : cyc G (kz5 G U v) k) :
    kzk G U k (lCh G U v k z.1) ∈ LinearMap.range (iCh G U v k) := by
  classical
  cases k with
  | zero =>
    refine ⟨rCh G U v 0 (kzk G U 0 (lCh G U v 0 z.1)),?_⟩;ext s;dsimp only [iCh,rCh,LinearMap.coe_mk,AddHom.coe_mk];have h0 : s.1 = ∅ := card_eq_zero.mp s.2.1;have hsub : s.1 ⊆ kz9 U v := by rw [h0];exact empty_subset _
    rw [dif_pos hsub]
  | succ k =>
    rw [← kz0 G U v hv k];change pCh G U v hv k (kzk G U (k + 1) (lCh G U v (k + 1) z.1)) = 0;rw [kzb,kz4,show kzk G (kz5 G U v) k z.1 = 0 from z.2,neg_zero]
include hv in
def kzg (k : ℕ) : cyc G (kz5 G U v) k →ₗ[ℚ] cyc G (kz9 U v) k :=
  { toFun := λ z => ⟨rCh G U v k (kzk G U k (lCh G U v k z.1)),by
      cases k with
      | zero => trivial
      | succ k =>
        change kzk G (kz9 U v) k (rCh G U v (k + 1) (kzk G U (k + 1) (lCh G U v (k + 1) z.1))) = 0;apply kz8 G U v k
        rw [map_zero,← kz7,
            kz2 G U v (k + 1) (kz3 G U v hv (k + 1) z)]
        have h0 := congrFun (congrArg DFunLike.coe (kzl G U k)) (lCh G U v (k + 1) z.1)
        simpa using h0⟩
    map_add' := λ _ _ => Subtype.ext (by simp [map_add])
    map_smul' := λ _ _ => Subtype.ext (by simp [map_smul]) }
include hv in
def cHm (k : ℕ) : kzw G (kz5 G U v) k →ₗ[ℚ] kzw G (kz9 U v) k :=
  Submodule.mapQ _ _ (kzg G U v hv k)
    (by
      intro z hz
      obtain ⟨w,hw⟩ := hz
      let W : kzf G U (k + 2) := lCh G U v (k + 1) w
      have hker : lCh G U v k z.1 + kzk G U (k + 1) W ∈ LinearMap.ker (pCh G U v hv k) := by change pCh G U v hv k (lCh G U v k z.1 + kzk G U (k + 1) W) = 0;have hw' : kzk G (kz5 G U v) k w = z.1 := hw;rw [map_add,kz4,kzb,kz4,hw',add_neg_cancel]
      rw [kz0] at hker
      obtain ⟨u,hu⟩ := hker
      refine ⟨u,?_⟩;change kzk G (kz9 U v) k u = (kzg G U v hv k z).1;apply kz8 G U v k;rw [← kz7,hu,map_add]
      have h0 : kzk G U k (kzk G U (k + 1) W) = 0 := by
        have := congrFun (congrArg DFunLike.coe (kzl G U k)) W
        simpa using this
      rw [h0,add_zero];exact (kz2 G U v k (kz3 G U v hv k z)).symm)
lemma kzs (k : ℕ) :
    LinearMap.ker (pHm G U v hv k) = LinearMap.range (iHm G U v (k + 1)) := by
  classical
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    constructor
    . intro hz;change qMk (kzi G U v hv k z) = 0 at hz;rw [Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨w,hw⟩ := hz
      let W : kzf G U (k + 2) := lCh G U v (k + 1) w
      have hker : z.1 + kzk G U (k + 1) W ∈ LinearMap.ker (pCh G U v hv k) := by change pCh G U v hv k (z.1 + kzk G U (k + 1) W) = 0;rw [map_add,kzb,kz4];have hw' : kzk G (kz5 G U v) k w = pCh G U v hv k z.1 := hw;rw [hw',add_neg_cancel]
      rw [kz0] at hker
      obtain ⟨a,ha⟩ := hker
      have ha_cyc : a ∈ cyc G (kz9 U v) (k + 1) := by
        change kzk G (kz9 U v) k a = 0;apply kz8 G U v k;rw [map_zero,← kz7,ha,map_add,show kzk G U k z.1 = 0 from z.2]
        have h0 : kzk G U k (kzk G U (k + 1) W) = 0 := by
          have := congrFun (congrArg DFunLike.coe (kzl G U k)) W
          simpa using this
        rw [h0,add_zero]
      refine ⟨qMk ⟨a,ha_cyc⟩,?_⟩;change qMk (kzr G U v (k + 1) ⟨a,ha_cyc⟩) = qMk z;rw [Submodule.Quotient.eq];refine ⟨W,?_⟩;change kzk G U (k + 1) W = iCh G U v (k + 1) a - z.1;rw [ha];abel
    . rintro ⟨y,hy⟩
      rw [← hy]
      induction y using Submodule.Quotient.induction_on with
      | H a =>
        change qMk (kzi G U v hv k (kzr G U v (k + 1) a)) = 0;rw [Submodule.Quotient.mk_eq_zero];refine ⟨0,?_⟩;change kzk G (kz5 G U v) k 0 = pCh G U v hv k (iCh G U v (k + 1) a.1);rw [map_zero]
        have hmem : iCh G U v (k + 1) a.1 ∈ LinearMap.ker (pCh G U v hv k) := by rw [kz0];exact ⟨a.1,rfl⟩
        exact hmem.symm
lemma kza : Function.Surjective (iHm G U v 0) := by
  classical
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    refine ⟨qMk ⟨rCh G U v 0 z.1,trivial⟩,?_⟩
    change qMk (kzr G U v 0 ⟨rCh G U v 0 z.1,trivial⟩) =
      qMk z
    congr 1
    apply Subtype.ext;ext s;change (if h : s.1 ⊆ kz9 U v then z.1 ⟨s.1,s.2.1,h.trans (kzj U v),s.2.2.2⟩ else 0) = z.1 s;have h0 : s.1 = ∅ := card_eq_zero.mp s.2.1;have hsub : s.1 ⊆ kz9 U v := by rw [h0];exact empty_subset _
    rw [dif_pos hsub]
lemma kzC (k : ℕ) :
    LinearMap.ker (iHm G U v k) = LinearMap.range (cHm G U v hv k) := by
  classical
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    constructor
    . intro ha;change qMk (kzr G U v k a) = 0 at ha;rw [Submodule.Quotient.mk_eq_zero] at ha
      obtain ⟨W,hW⟩ := ha
      have hW' : kzk G U k W = iCh G U v k a.1 := hW
      have hz_cyc : pCh G U v hv k W ∈ cyc G (kz5 G U v) k := by
        cases k with
        | zero => trivial
        | succ k =>
          change kzk G (kz5 G U v) k (pCh G U v hv (k + 1) W) = 0;have h1 := kzb G U v hv k W
          have h2 : pCh G U v hv k (iCh G U v (k + 1) a.1) = 0 := by
            have : iCh G U v (k + 1) a.1 ∈ LinearMap.ker (pCh G U v hv k) := by rw [kz0];exact ⟨a.1,rfl⟩
            exact this
          rw [hW',h2] at h1;exact neg_eq_zero.mp h1.symm
      refine ⟨qMk ⟨pCh G U v hv k W,hz_cyc⟩,?_⟩
      change qMk (kzg G U v hv k ⟨pCh G U v hv k W,hz_cyc⟩) =
        qMk a
      rw [Submodule.Quotient.eq]
      have hdiff : lCh G U v k (pCh G U v hv k W) - W ∈ LinearMap.ker (pCh G U v hv k) := by change pCh G U v hv k (lCh G U v k (pCh G U v hv k W) - W) = 0;rw [map_sub,kz4,sub_self]
      rw [kz0] at hdiff
      obtain ⟨b,hb⟩ := hdiff
      refine ⟨b,?_⟩;change kzk G (kz9 U v) k b = (kzg G U v hv k ⟨pCh G U v hv k W,hz_cyc⟩).1 - a.1;apply kz8 G U v k;rw [← kz7,hb,map_sub,map_sub,hW']
      have hr := kz2 G U v k
        (kz3 G U v hv k ⟨pCh G U v hv k W,hz_cyc⟩)
      exact congrArg (· - iCh G U v k a.1) hr.symm
    . rintro ⟨y,hy⟩
      rw [← hy]
      induction y using Submodule.Quotient.induction_on with
      | H z =>
        change qMk (kzr G U v k (kzg G U v hv k z)) = 0;rw [Submodule.Quotient.mk_eq_zero];refine ⟨lCh G U v k z.1,?_⟩;exact (kz2 G U v k (kz3 G U v hv k z)).symm
lemma kzB (k : ℕ) :
    LinearMap.ker (cHm G U v hv k) = LinearMap.range (pHm G U v hv k) := by
  classical
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    constructor
    . intro hz;change qMk (kzg G U v hv k z) = 0 at hz;rw [Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨b,hb⟩ := hz
      have hb' : kzk G (kz9 U v) k b = (kzg G U v hv k z).1 := hb
      have hcyc : lCh G U v k z.1 - iCh G U v (k + 1) b ∈ cyc G U (k + 1) := by
        change kzk G U k (lCh G U v k z.1 - iCh G U v (k + 1) b) = 0;rw [map_sub,kz7,hb'];have hr := kz2 G U v k (kz3 G U v hv k z)
        change kzk G U k (lCh G U v k z.1) -
          iCh G U v k (rCh G U v k (kzk G U k (lCh G U v k z.1))) = 0
        rw [hr,sub_self]
      refine ⟨qMk ⟨lCh G U v k z.1 - iCh G U v (k + 1) b,hcyc⟩,?_⟩;change qMk (kzi G U v hv k ⟨_,hcyc⟩) = qMk z
      congr 1
      apply Subtype.ext;change pCh G U v hv k (lCh G U v k z.1 - iCh G U v (k + 1) b) = z.1;rw [map_sub,kz4]
      have h0 : pCh G U v hv k (iCh G U v (k + 1) b) = 0 := by
        have : iCh G U v (k + 1) b ∈ LinearMap.ker (pCh G U v hv k) := by rw [kz0];exact ⟨b,rfl⟩
        exact this
      rw [h0,sub_zero]
    . rintro ⟨y,hy⟩
      rw [← hy]
      induction y using Submodule.Quotient.induction_on with
      | H w =>
        change qMk (kzg G U v hv k (kzi G U v hv k w)) = 0;rw [Submodule.Quotient.mk_eq_zero]
        have hdiff : lCh G U v k (pCh G U v hv k w.1) - w.1 ∈
            LinearMap.ker (pCh G U v hv k) := by
          change pCh G U v hv k (lCh G U v k (pCh G U v hv k w.1) - w.1) = 0;rw [map_sub,kz4,sub_self]
        rw [kz0] at hdiff
        obtain ⟨b,hb⟩ := hdiff
        refine ⟨b,?_⟩;change kzk G (kz9 U v) k b = (kzg G U v hv k (kzi G U v hv k w)).1;apply kz8 G U v k;rw [← kz7,hb,map_sub,show kzk G U k w.1 = 0 from w.2,sub_zero]
        exact (kz2 G U v k
          (kz3 G U v hv k (kzi G U v hv k w))).symm
end VertexLES
section BettiAlgebra
lemma kz6 {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [Module.Finite ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] [Module.Finite ℚ V₂]
    [AddCommGroup V₃] [Module ℚ V₃] [Module.Finite ℚ V₃]
    (f : V₁ →ₗ[ℚ] V₂) (g : V₂ →ₗ[ℚ] V₃) (hex : LinearMap.ker g = LinearMap.range f) :
    finrank ℚ V₂ = finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.range g) := by
  have h := kzp g;rw [hex] at h;omega
lemma kzv {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [Module.Finite ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] [Module.Finite ℚ V₂]
    [AddCommGroup V₃] [Module ℚ V₃] [Module.Finite ℚ V₃]
    (f : V₁ →ₗ[ℚ] V₂) (g : V₂ →ₗ[ℚ] V₃) (hex : LinearMap.ker g = LinearMap.range f) :
    finrank ℚ V₂ <= finrank ℚ V₁ + finrank ℚ V₃ := by
  have h1 := kz6 f g hex
  have h2 : finrank ℚ (LinearMap.range f) <= finrank ℚ V₁ := by have := kzp f;omega
  have h3 : finrank ℚ (LinearMap.range g) <= finrank ℚ V₃ := Submodule.finrank_le _;omega
lemma kzF (U : FS n) (v : Fin n) (hv : v ∈ U) (k : ℕ) :
    kz1 G U (k + 1) <= kz1 G (kz9 U v) (k + 1) + kz1 G (kz5 G U v) k :=
  kzv (iHm G U v (k + 1)) (pHm G U v hv k) (kzs G U v hv k)
lemma kzK (U : FS n) (v : Fin n) :
    kz1 G U 0 <= kz1 G (kz9 U v) 0 := by
  have h := kzp (iHm G U v 0);rw [LinearMap.range_eq_top.mpr (kza G U v),finrank_top] at h;unfold kz1;omega
lemma kzJ (U : FS n) (v : Fin n) (hv : v ∈ U) (k : ℕ)
    (h1 : kz1 G (kz5 G U v) k = 0) (h2 : k = 0 \/ kz1 G (kz5 G U v) (k - 1) = 0) :
    kz1 G U k = kz1 G (kz9 U v) k := by
  have hconn0 : LinearMap.range (cHm G U v hv k) = ⊥ := by
    have hle : finrank ℚ (LinearMap.range (cHm G U v hv k)) <= kz1 G (kz5 G U v) k := by have := kzp (cHm G U v hv k);unfold kz1;omega
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : LinearMap.ker (iHm G U v k) = ⊥ := by rw [kzC G U v hv k,hconn0]
  have hrg : finrank ℚ (LinearMap.range (iHm G U v k)) = kz1 G (kz9 U v) k := by have h := kzp (iHm G U v k);rw [hinj,finrank_bot,add_zero] at h;exact h
  rcases k with _ | k
  . have htop : LinearMap.range (iHm G U v 0) = ⊤ :=
      LinearMap.range_eq_top.mpr (kza G U v)
    rw [htop,finrank_top] at hrg;exact hrg
  . have h2' : kz1 G (kz5 G U v) k = 0 := h2.resolve_left (Nat.succ_ne_zero k)
    have hproj0 : finrank ℚ (LinearMap.range (pHm G U v hv k)) = 0 := by
      have hle : finrank ℚ (LinearMap.range (pHm G U v hv k)) <= kz1 G (kz5 G U v) k :=
        Submodule.finrank_le _
      omega
    have h3 := kz6 (iHm G U v (k + 1)) (pHm G U v hv k) (kzs G U v hv k);unfold kz1 at *
    omega
lemma kzI (U : FS n) (v : Fin n) (hv : v ∈ U) (k : ℕ)
    (h1 : kz1 G (kz9 U v) (k + 1) = 0) (h2 : kz1 G (kz9 U v) k = 0) :
    kz1 G U (k + 1) = kz1 G (kz5 G U v) k := by
  have hincl0 : LinearMap.range (iHm G U v (k + 1)) = ⊥ := by
    have hle : finrank ℚ (LinearMap.range (iHm G U v (k + 1))) <= kz1 G (kz9 U v) (k + 1) := by have := kzp (iHm G U v (k + 1));unfold kz1;omega
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hker0 : LinearMap.ker (pHm G U v hv k) = ⊥ := by rw [kzs G U v hv k,hincl0]
  have hconn0 : LinearMap.ker (cHm G U v hv k) = ⊤ := by
    have h := kzp (cHm G U v hv k)
    have hrg : finrank ℚ (LinearMap.range (cHm G U v hv k)) = 0 := by
      have hle : finrank ℚ (LinearMap.range (cHm G U v hv k)) <= kz1 G (kz9 U v) k :=
        Submodule.finrank_le _
      omega
    rw [hrg,zero_add] at h;exact Submodule.eq_top_of_finrank_eq h
  have hsurj : LinearMap.range (pHm G U v hv k) = ⊤ := by rw [← kzB G U v hv k,hconn0]
  have h := kzp (pHm G U v hv k);rw [hsurj,finrank_top,hker0,finrank_bot,add_zero] at h;exact h.symm
lemma kzR (U : FS n) (v : Fin n) (hv : v ∈ U) (d : ℕ)
    (hL : ∀ i,kz1 G (kz5 G U v) i = if i = d then 1 else 0)
    (hA : ∀ i,kz1 G (kz9 U v) i = if i = d + 1 then 1 else 0) :
    kz1 G U (d + 1) = 2 := by
  have hL1 : kz1 G (kz5 G U v) (d + 1) = 0 := by simp [hL]
  have hA0 : kz1 G (kz9 U v) d = 0 := by simp [hA]
  have hconn1 : LinearMap.range (cHm G U v hv (d + 1)) = ⊥ := by
    have hle : finrank ℚ (LinearMap.range (cHm G U v hv (d + 1))) <= kz1 G (kz5 G U v) (d + 1) := by have := kzp (cHm G U v hv (d + 1));unfold kz1;omega
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : LinearMap.ker (iHm G U v (d + 1)) = ⊥ := by rw [kzC G U v hv (d + 1),hconn1]
  have hrg_incl : finrank ℚ (LinearMap.range (iHm G U v (d + 1))) = 1 := by
    have h := kzp (iHm G U v (d + 1));rw [hinj,finrank_bot,add_zero] at h;have hAd : kz1 G (kz9 U v) (d + 1) = 1 := by simp [hA]
    unfold kz1 at hAd;omega
  have hconn0 : LinearMap.ker (cHm G U v hv d) = ⊤ := by
    have h := kzp (cHm G U v hv d)
    have hrg : finrank ℚ (LinearMap.range (cHm G U v hv d)) = 0 := by
      have hle : finrank ℚ (LinearMap.range (cHm G U v hv d)) <= kz1 G (kz9 U v) d :=
        Submodule.finrank_le _
      omega
    rw [hrg,zero_add] at h;exact Submodule.eq_top_of_finrank_eq h
  have hrg_proj : finrank ℚ (LinearMap.range (pHm G U v hv d)) = 1 := by
    rw [← kzB G U v hv d,hconn0,finrank_top]
    simpa [kz1] using hL d
  have h3 := kz6 (iHm G U v (d + 1)) (pHm G U v hv d) (kzs G U v hv d);unfold kz1;omega
lemma kzQ (U : FS n) (v : Fin n) (hv : v ∈ U) (d : ℕ)
    (hL : ∀ i,kz1 G (kz5 G U v) i = if i = d then 1 else 0)
    (hA : ∀ i,kz1 G (kz9 U v) i = if i = d then 1 else 0) :
    kz1 G U (d + 1) = kz1 G U d := by
  have hA1 : kz1 G (kz9 U v) (d + 1) = 0 := by simp [hA]
  have hincl1 : LinearMap.range (iHm G U v (d + 1)) = ⊥ := by
    have hle : finrank ℚ (LinearMap.range (iHm G U v (d + 1))) <= kz1 G (kz9 U v) (d + 1) := by have := kzp (iHm G U v (d + 1));unfold kz1;omega
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hproj_inj : LinearMap.ker (pHm G U v hv d) = ⊥ := by rw [kzs G U v hv d,hincl1]
  have hrg_proj : finrank ℚ (LinearMap.range (pHm G U v hv d)) = kz1 G U (d + 1) := by have h := kzp (pHm G U v hv d);rw [hproj_inj,finrank_bot,add_zero] at h;exact h
  have h1 := kz6 (pHm G U v hv d) (cHm G U v hv d) (kzB G U v hv d);have h2 := kz6 (cHm G U v hv d) (iHm G U v d) (kzC G U v hv d)
  have hrg_incl : finrank ℚ (LinearMap.range (iHm G U v d)) = kz1 G U d := by
    rcases d with _ | d'
    . rw [LinearMap.range_eq_top.mpr (kza G U v),finrank_top];rfl
    . have hL' : kz1 G (kz5 G U v) d' = 0 := by simp [hL]
      have hproj0 : finrank ℚ (LinearMap.range (pHm G U v hv d')) = 0 := by
        have hle : finrank ℚ (LinearMap.range (pHm G U v hv d')) <= kz1 G (kz5 G U v) d' :=
          Submodule.finrank_le _
        omega
      have h3 := kz6 (iHm G U v (d' + 1)) (pHm G U v hv d')
        (kzs G U v hv d')
      unfold kz1;omega
  have hLd : kz1 G (kz5 G U v) d = 1 := by simp [hL]
  have hAd : kz1 G (kz9 U v) d = 1 := by simp [hA]
  unfold kz1 at hLd hAd;omega
lemma kzL (U : FS n) (hU : U.Nonempty) :
    kz1 G U 0 = 0 := by
  classical
  obtain ⟨v,hv⟩ := hU
  have hsurj : Function.Surjective (kzk G U 0) := by
    intro c;let s₀ : ISx G U 0 := ⟨∅,rfl,empty_subset _,by simp⟩
    let d : kzf G U 1 := λ s => if s.1 = {v} then c s₀ else 0;refine ⟨d,?_⟩;ext t;have ht : t = s₀ := Subtype.ext (card_eq_zero.mp t.2.1);subst ht;rw [kzx];rw [sum_eq_single v]
    . have hind : G.IsIndepSet (({v} : FS n) : Set (Fin n)) := by simp
      have hcond : v ∈ U /\ v ∉ (∅ : FS n) ∧
          G.IsIndepSet ((insert v ∅ : FS n) : Set (Fin n)) := ⟨hv,by simp,by simp⟩
      rw [dif_pos hcond];simp [d,kzm,s₀]
    . intro x _ hxv
      split_ifs with hx
      . simp [d,s₀,hxv]
      . rfl
    . intro h;exact absurd (mem_univ v) h
  rw [kzh];have h1 : bdr G U 0 = ⊤ := LinearMap.range_eq_top.mpr hsurj;have h2 : cyc G U 0 = ⊤ := rfl;rw [h1,h2,Nat.sub_self]
lemma kzN (k : ℕ) :
    kz1 G ∅ k = if k = 0 then 1 else 0 := by
  classical
  cases k with
  | zero =>
    rw [if_pos rfl,kzh]
    have h0 : finrank ℚ (cyc G ∅ 0) = 1 := by
      change finrank ℚ (⊤ : Submodule ℚ (kzf G ∅ 0)) = 1;rw [finrank_top,Module.finrank_fintype_fun_eq_card]
      have huniq : Unique (ISx G ∅ 0) :=
        { default := ⟨∅,rfl,Finset.Subset.refl _,by simp⟩
          uniq := λ s => Subtype.ext (card_eq_zero.mp s.2.1) }
      exact Fintype.card_unique
    have h1 : finrank ℚ (bdr G ∅ 0) = 0 := by
      have hempty : IsEmpty (ISx G ∅ 1) := ⟨λ s => by
        have := Finset.card_le_card s.2.2.1;simp [s.2.1] at this⟩
      have hle : finrank ℚ (bdr G ∅ 0) <= finrank ℚ (kzf G ∅ 1) := by
        have h := kzp (kzk G ∅ 0)
        change finrank ℚ (bdr G ∅ 0) + finrank ℚ (LinearMap.ker (kzk G ∅ 0)) =
          finrank ℚ (kzf G ∅ 1) at h
        omega
      have hc : finrank ℚ (kzf G ∅ 1) = 0 := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_zero]
      omega
    omega
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k)];exact kzP G ∅ (k + 1) (by simp)
lemma kzM (U : FS n) (hU : U.Nonempty)
    (hind : G.IsIndepSet (U : Set (Fin n))) (k : ℕ) :
    kz1 G U k = 0 := by
  classical
  induction hcard : U.card generalizing U k with
  | zero => exact absurd (card_eq_zero.mp hcard) hU.ne_empty
  | succ m ih =>
    obtain ⟨v,hv⟩ := hU
    have hlink : kz5 G U v = kz9 U v := by
      ext u;simp only [kz5,kz9,mem_filter,mem_erase];constructor
      . rintro ⟨huU,huv,_⟩;exact ⟨huv,huU⟩
      . rintro ⟨huv,huU⟩;exact ⟨huU,huv,λ hadj => hind hv huU huv.symm hadj⟩
    cases m with
    | zero =>
      have hdel : kz9 U v = ∅ := by rw [← card_eq_zero,kz9,card_erase_of_mem hv,hcard]
      cases k with
      | zero => exact kzL G U ⟨v,hv⟩
      | succ k =>
        have hle := kzF G U v hv k;rw [hlink,hdel,kzN,kzN] at hle
        cases k with
        | zero =>
          have h1 : finrank ℚ (kzf G U 1) = 1 := by
            rw [Module.finrank_fintype_fun_eq_card]
            have hUeq : U = {v} := by
              obtain ⟨x,hx⟩ := card_eq_one.mp hcard
              have : v = x := mem_singleton.mp (hx ▸ hv);rw [hx,this]
            have huniq : Unique (ISx G U 1) :=
              { default := ⟨{v},by simp,by simp [hv],by simp⟩
                uniq := λ s => Subtype.ext (by
                  have hsub : s.1 ⊆ {v} := hUeq ▸ s.2.2.1;exact Finset.eq_of_subset_of_card_le hsub (by simp [s.2.1])) }
            exact Fintype.card_unique
          have h0 : finrank ℚ (bdr G U 0) = 1 := by
            have hsurj := kzL G U ⟨v,hv⟩;rw [kzh] at hsurj
            have hc0 : finrank ℚ (cyc G U 0) = 1 := by
              change finrank ℚ (⊤ : Submodule ℚ (kzf G U 0)) = 1;rw [finrank_top,Module.finrank_fintype_fun_eq_card]
              have huniq : Unique (ISx G U 0) :=
                { default := ⟨∅,rfl,empty_subset _,by simp⟩
                  uniq := λ s => Subtype.ext (card_eq_zero.mp s.2.1) }
              exact Fintype.card_unique
            have hle0 := kze G U 0;omega
          have hrn := kzp (kzk G U 0);rw [kzh];change finrank ℚ (LinearMap.ker (kzk G U 0)) - finrank ℚ (bdr G U 1) = 0
          change finrank ℚ (bdr G U 0) + finrank ℚ (LinearMap.ker (kzk G U 0)) =
            finrank ℚ (kzf G U 1) at hrn
          omega
        | succ k' =>
          simp at hle;exact hle
    | succ m' =>
      have hdel_card : (kz9 U v).card = m' + 1 := by rw [kz9,card_erase_of_mem hv,hcard];simp
      have hdel_ne : (kz9 U v).Nonempty := card_pos.mp (by omega)
      have hdel_ind : G.IsIndepSet ((kz9 U v : FS n) : Set (Fin n)) :=
        hind.mono (by exact_mod_cast kzj U v)
      cases k with
      | zero => exact kzL G U ⟨v,hv⟩
      | succ k =>
        have hle := kzF G U v hv k
        rw [hlink,ih (kz9 U v) hdel_ne hdel_ind (k + 1) hdel_card,
            ih (kz9 U v) hdel_ne hdel_ind k hdel_card] at hle
        omega
end BettiAlgebra
end SimplicialHomology
section KimInduction
open scoped ContinuousMap
abbrev IR {n : ℕ} (G : SG n) (U : FS n) : Type :=
  IndependenceRealization G (U : Set (Fin n))
lemma kzo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (hY : kzH Y) : kzH X := by
  obtain ⟨y₀,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp hY
  obtain ⟨L⟩ := e.left_inv
  refine (contractible_iff_id_nullhomotopic X).mpr ⟨e.invFun y₀,⟨L.symm.trans ?_⟩⟩
  refine {
    toFun := λ q => e.invFun (H (q.1,e.toFun q.2))
    continuous_toFun := e.invFun.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (e.toFun.continuous.comp continuous_snd)))
    map_zero_left := λ x => by simp [H.apply_zero]
    map_one_left := λ x => by simp [H.apply_one] }
def kzA {n : ℕ} (G : SG n) (U : FS n) : Option ℕ -> Prop
  | none => kzH (IR G U) /\ ∀ i,kz1 G U i = 0
  | some d => Nonempty (IR G U ≃ₕ Sp d) /\ ∀ i,kz1 G U i = if i = d then 1 else 0
lemma kzG {n : ℕ} {G : SG n} {U : FS n}
    {o₁ o₂ : Option ℕ} (h₁ : kzA G U o₁) (h₂ : kzA G U o₂) :
    o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some d =>
      have a := h₁.2 d;have b := h₂.2 d;simp at b;omega
  | some d₁ =>
    cases o₂ with
    | none =>
      have a := h₁.2 d₁;have b := h₂.2 d₁;simp at a;omega
    | some d₂ =>
      have a := h₁.2 d₁;have b := h₂.2 d₁;simp at a
      by_cases h : d₁ = d₂
      . exact congrArg some h
      . simp [h] at b;omega
lemma kzO {n : ℕ} {G : SG n} {U : FS n}
    {o : Option ℕ} (h : kzA G U o) (i : ℕ) : kz1 G U i <= 1 := by
  cases o with
  | none => simp [h.2 i]
  | some d => rw [h.2 i];split_ifs <;> omega
lemma kzE {n : ℕ} {G : SG n} {U : FS n}
    {o : Option ℕ} (h : kzA G U o) {i j : ℕ} (hi : 0 < kz1 G U i)
    (hj : 0 < kz1 G U j) : i = j := by
  cases o with
  | none => rw [h.2 i] at hi;omega
  | some d =>
    rw [h.2 i] at hi;rw [h.2 j] at hj
    split_ifs at hi <;> split_ifs at hj <;> omega
lemma kzt {n : ℕ} {G : SG n}
    (hG : ¬ HasForbiddenCycle G) {u v w : Fin n}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : False := by
  apply hG;have h1 : u ≠ v := G.ne_of_adj huv;have h2 : v ≠ w := G.ne_of_adj hvw;have h3 : u ≠ w := G.ne_of_adj huw;let f : Fin (3 * 1) -> Fin n := ![u,v,w]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals first | exact absurd hab h1 | exact absurd hab h1.symm |
                      exact absurd hab h2 | exact absurd hab h2.symm |
                      exact absurd hab h3 | exact absurd hab h3.symm
  refine ⟨1,Nat.one_pos,⟨f,hf⟩,λ i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [f,huv,huv.symm,hvw,hvw.symm,huw,huw.symm]
lemma kzy {n : ℕ} {G : SG n}
    (hG : ¬ HasForbiddenCycle G) (U : FS n) (e : Fin U.card ≃ U) :
    ¬ HasForbiddenCycle (SimpleGraph.comap (λ i : Fin U.card => (e i).1) G) := by
  rintro ⟨k,hk,v,hv⟩
  apply hG
  let emb : Fin U.card ↪ Fin n :=
    ⟨λ i => (e i).1,λ a b hab => e.injective (Subtype.ext hab)⟩
  refine ⟨k,hk,v.trans emb,λ i j => ?_⟩;exact hv i j
lemma kzz {n : ℕ} (G : SG n) (U : FS n)
    (e : Fin U.card ≃ U) :
    (∑ s ∈ U.powerset,if G.IsIndepSet (s : Set (Fin n)) then (-1 : ℤ) ^ s.card else 0) =
    ∑ t : Finset (Fin U.card),
      if (SimpleGraph.comap (λ i : Fin U.card => (e i).1) G).IsIndepSet (t : Set (Fin U.card))
      then (-1 : ℤ) ^ t.card else 0 := by
  let emb : Fin U.card ↪ Fin n :=
    ⟨λ i => (e i).1,λ a b hab => e.injective (Subtype.ext hab)⟩
  symm
  refine sum_nbij (λ t : Finset (Fin U.card) => t.map emb) ?_ ?_ ?_ ?_
  . intro t _;rw [mem_powerset];intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e i).2
  . intro t₁ _ t₂ _ h;exact map_injective emb h
  . intro s hs;rw [mem_coe,mem_powerset] at hs;refine ⟨(univ.filter λ i : Fin U.card => (e i).1 ∈ s),mem_coe.mpr (mem_univ _),?_⟩;ext x;simp only [mem_map,mem_filter,mem_univ,true_and,emb];constructor
    . rintro ⟨i,hi,rfl⟩;exact hi
    . intro hx;refine ⟨e.symm ⟨x,hs hx⟩,?_,congrArg Subtype.val (e.apply_symm_apply ⟨x,hs hx⟩)⟩
      simpa using hx
  . intro t _;have hcard : (t.map emb).card = t.card := card_map emb
    have hind : (SimpleGraph.comap (λ i : Fin U.card => (e i).1) G).IsIndepSet (t : Set (Fin U.card)) ↔
        G.IsIndepSet ((t.map emb : FS n) : Set (Fin n)) := by
      constructor
      . intro h x hx y hy hxy hadj
        obtain ⟨i,hi,rfl⟩ := mem_map.mp (by exact_mod_cast hx)
        obtain ⟨j,hj,rfl⟩ := mem_map.mp (by exact_mod_cast hy)
        have hij : i ≠ j := λ h' => hxy (congrArg emb h');exact h hi hj hij hadj
      . intro h i hi j hj hij hadj;have hxi : emb i ∈ t.map emb := mem_map.mpr ⟨i,hi,rfl⟩;have hxj : emb j ∈ t.map emb := mem_map.mpr ⟨j,hj,rfl⟩;exact h hxi hxj (λ h' => hij (emb.injective h')) hadj
    rw [hcard]
    by_cases ht : (SimpleGraph.comap (λ i : Fin U.card => (e i).1) G).IsIndepSet (t : Set (Fin U.card))
    . rw [if_pos ht,if_pos (hind.mp ht)]
    . rw [if_neg ht,if_neg (mt hind.mpr ht)]
theorem kim_induction
    (hEmpty : ∀ {n : ℕ} (G : SG n),Nonempty (IR G ∅ ≃ₕ Sp 0))
    (hIndep : ∀ {n : ℕ} (G : SG n) (U : FS n),
      U.Nonempty -> G.IsIndepSet (U : Set (Fin n)) -> kzH (IR G U))
    (hG1 : ∀ {n : ℕ} (G : SG n) (U : FS n) (v : Fin n),
      v ∈ U -> kzH (IR G (kz5 G U v)) -> Nonempty (IR G U ≃ₕ IR G (kz9 U v)))
    (hG2 : ∀ {n : ℕ} (G : SG n) (U : FS n) (v : Fin n),
      v ∈ U -> ∀ d : ℕ,kzH (IR G (kz9 U v)) →
        Nonempty (IR G (kz5 G U v) ≃ₕ Sp d) -> Nonempty (IR G U ≃ₕ Sp (d + 1)))
    (hCSSS : ∀ {m : ℕ} (H : SG m),¬ HasForbiddenCycle H →
      |∑ s : FS m,if H.IsIndepSet (s : Set (Fin m)) then (-1 : ℤ) ^ s.card else 0| <= 1)
    {n : ℕ} (G : SG n) (hG : ¬ HasForbiddenCycle G) (U : FS n) :
    ∃ o : Option ℕ,kzA G U o := by
  have upgradeG1 : ∀ (W : FS n) (v : Fin n) (hv : v ∈ W) (o : Option ℕ),
      kzA G (kz5 G W v) none -> kzA G (kz9 W v) o -> kzA G W o := by
    intro W v hv o hL hA
    obtain ⟨e⟩ := hG1 G W v hv hL.1
    have hbet : ∀ i,kz1 G W i = kz1 G (kz9 W v) i := λ i =>
      kzJ G W v hv i (hL.2 i) (Or.inr (hL.2 (i - 1)))
    cases o with
    | none => exact ⟨kzo e hA.1,λ i => by rw [hbet i,hA.2 i]⟩
    | some d =>
      obtain ⟨eA⟩ := hA.1
      exact ⟨⟨e.trans eA⟩,λ i => by rw [hbet i,hA.2 i]⟩
  have upgradeG2 : ∀ (W : FS n) (v : Fin n) (hv : v ∈ W) (d : ℕ),
      kzA G (kz9 W v) none -> kzA G (kz5 G W v) (some d) →
      kzA G W (some (d + 1)) := by
    intro W v hv d hA hL;refine ⟨hG2 G W v hv d hA.1 hL.1,λ i => ?_⟩
    cases i with
    | zero => simp [kzL G W ⟨v,hv⟩]
    | succ k =>
      rw [kzI G W v hv k (hA.2 (k + 1)) (hA.2 k),hL.2 k];simp
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ m ih =>
    by_contra hbad
    have hIH : ∀ W : FS n,W.card < U.card -> ∃ o,kzA G W o :=
      λ W hW => ih W.card (hcard ▸ hW) W rfl
    have hUne : U.Nonempty := by by_contra hem;rw [not_nonempty_iff_eq_empty] at hem;subst hem;exact hbad ⟨some 0,hEmpty G,λ i => kzN G i⟩
    have hUnotInd : ¬ G.IsIndepSet (U : Set (Fin n)) := λ hind =>
      hbad ⟨none,hIndep G U hUne hind,λ i => kzM G U hUne hind i⟩
    let subU : FS n -> FS n -> FS n := λ X Y =>
      U.filter (λ w => w ∉ X /\ w ∉ Y /\ ∀ x ∈ X,¬ G.Adj x w)
    have hsubU_lt : ∀ X Y : FS n,X ⊆ U -> Y ⊆ U -> (X ∪ Y).Nonempty →
        (subU X Y).card < U.card := by
      intro X Y hXU hYU ⟨w,hw⟩;refine card_lt_card ⟨filter_subset _ U,λ hsub => ?_⟩
      have hwU : w ∈ U := by rcases mem_union.mp hw with h | h;exact hXU h;exact hYU h
      have hwf := mem_filter.mp (hsub hwU);rcases mem_union.mp hw with h | h
      . exact hwf.2.1 h
      . exact hwf.2.2.1 h
    let dFun : FS n -> FS n -> Option ℕ := λ X Y =>
      if h : G.IsIndepSet (X : Set (Fin n)) /\ (subU X Y).card < U.card then
        Classical.choose (hIH (subU X Y) h.2)
      else none
    have hdFun_spec : ∀ X Y : FS n,X ⊆ U -> Y ⊆ U -> (X ∪ Y).Nonempty →
        G.IsIndepSet (X : Set (Fin n)) -> kzA G (subU X Y) (dFun X Y) := by
      intro X Y hXU hYU hne hind;have hlt := hsubU_lt X Y hXU hYU hne;dsimp only [dFun];rw [dif_pos ⟨hind,hlt⟩];exact Classical.choose_spec (hIH (subU X Y) hlt)
    have hdFun_eq : ∀ {X Y : FS n} {o : Option ℕ},X ⊆ U -> Y ⊆ U -> (X ∪ Y).Nonempty →
        G.IsIndepSet (X : Set (Fin n)) -> kzA G (subU X Y) o -> dFun X Y = o :=
      λ hXU hYU hne hind ho => kzG (hdFun_spec _ _ hXU hYU hne hind) ho
    have hdFun_indep_of_some : ∀ {X Y : FS n} {k : ℕ},
        dFun X Y = some k -> G.IsIndepSet (X : Set (Fin n)) := by
      intro X Y k hk;by_contra hn;dsimp only [dFun] at hk;rw [dif_neg (λ h => hn h.1)] at hk;exact nomatch hk
    have htriple : ∀ (X Y : FS n) (v : Fin n),
        X ⊆ U -> Y ⊆ U -> Disjoint X Y -> (X ∪ Y).Nonempty →
        v ∈ U -> v ∉ X -> v ∉ Y →
        (dFun X Y = none /\ dFun (insert v X) Y = none /\ dFun X (insert v Y) = none) ∨
        (∃ k,dFun X Y = some k /\ dFun (insert v X) Y = none /\ dFun X (insert v Y) = some k) ∨
        (∃ k,dFun X Y = none /\ dFun (insert v X) Y = some k /\ dFun X (insert v Y) = some k) ∨
        (∃ k,dFun X Y = some (k + 1) /\ dFun (insert v X) Y = some k /\ dFun X (insert v Y) = none) := by
      intro X Y v hXU hYU hdisj hne hvU hvX hvY;have hvXU : insert v X ⊆ U := insert_subset_iff.mpr ⟨hvU,hXU⟩;have hvYU : insert v Y ⊆ U := insert_subset_iff.mpr ⟨hvU,hYU⟩;have hne1 : (insert v X ∪ Y).Nonempty := ⟨v,mem_union_left _ (mem_insert_self v X)⟩;have hne2 : (X ∪ insert v Y).Nonempty := ⟨v,mem_union_right _ (mem_insert_self v Y)⟩
      by_cases hXind : G.IsIndepSet (X : Set (Fin n))
      . by_cases hadjX : ∃ x ∈ X,G.Adj x v
        ·
          obtain ⟨x,hxX,hxv⟩ := hadjX
          have hnind : ¬ G.IsIndepSet ((insert v X : FS n) : Set (Fin n)) := λ h =>
            h (mem_insert_of_mem hxX) (mem_insert_self v X) (G.ne_of_adj hxv) hxv
          have hdL : dFun (insert v X) Y = none := by dsimp only [dFun];rw [dif_neg (λ h => hnind h.1)]
          have hsub_eq : subU X (insert v Y) = subU X Y := by
            ext w;simp only [subU,mem_filter,mem_insert,not_or];constructor
            . rintro ⟨hwU,hwX,⟨_,hwY⟩,hna⟩;exact ⟨hwU,hwX,hwY,hna⟩
            . rintro ⟨hwU,hwX,hwY,hna⟩
              refine ⟨hwU,hwX,⟨λ hwv => hna x hxX (hwv ▸ hxv),hwY⟩,hna⟩
          have hdA : dFun X (insert v Y) = dFun X Y := by have h1 := hdFun_spec X Y hXU hYU hne hXind;have h2 := hdFun_spec X (insert v Y) hXU hvYU hne2 hXind;rw [hsub_eq] at h2;exact kzG h2 h1
          cases hdW : dFun X Y with
          | none => exact Or.inl ⟨rfl,hdL,hdA.trans hdW⟩
          | some k => exact Or.inr (Or.inl ⟨k,rfl,hdL,hdA.trans hdW⟩)
        ·
          push Not at hadjX
          have hvW : v ∈ subU X Y := mem_filter.mpr ⟨hvU,hvX,hvY,hadjX⟩
          have hdel_eq : kz9 (subU X Y) v = subU X (insert v Y) := by ext w;simp only [kz9,subU,mem_erase,mem_filter,mem_insert,not_or];tauto
          have hlink_eq : kz5 G (subU X Y) v = subU (insert v X) Y := by
            ext w;simp only [kz5,subU,mem_filter,mem_insert,not_or];constructor
            . rintro ⟨⟨hwU,hwX,hwY,hna⟩,hwv,hnv⟩
              refine ⟨hwU,⟨hwv,hwX⟩,hwY,λ x hx => ?_⟩;rcases hx with rfl | hxX
              . exact hnv
              . exact hna x hxX
            . rintro ⟨hwU,⟨hwv,hwX⟩,hwY,hna⟩
              exact ⟨⟨hwU,hwX,hwY,λ x hxX => hna x (Or.inr hxX)⟩,hwv,hna v (Or.inl rfl)⟩
          have hvXind : G.IsIndepSet ((insert v X : FS n) : Set (Fin n)) :=
            (kzn G hXind).mpr (λ x hxX h => hadjX x hxX h.symm)
          have hWspec := hdFun_spec X Y hXU hYU hne hXind;have hLspec := hdFun_spec (insert v X) Y hvXU hYU hne1 hvXind;have hAspec := hdFun_spec X (insert v Y) hXU hvYU hne2 hXind;rw [← hlink_eq] at hLspec;rw [← hdel_eq] at hAspec
          cases hdL : dFun (insert v X) Y with
          | none =>
            rw [hdL] at hLspec;have hW := upgradeG1 (subU X Y) v hvW (dFun X (insert v Y)) hLspec hAspec;have heq := kzG hWspec hW
            cases hdA : dFun X (insert v Y) with
            | none => exact Or.inl ⟨heq.trans hdA,rfl,rfl⟩
            | some k => exact Or.inr (Or.inl ⟨k,heq.trans hdA,rfl,rfl⟩)
          | some k =>
            rw [hdL] at hLspec
            cases hdA : dFun X (insert v Y) with
            | none =>
              rw [hdA] at hAspec;have hW := upgradeG2 (subU X Y) v hvW k hAspec hLspec;have heq := kzG hWspec hW;exact Or.inr (Or.inr (Or.inr ⟨k,heq,rfl,rfl⟩))
            | some l =>
              rw [hdA] at hAspec
              by_cases hkl : k = l
              . subst hkl;have hsame := kzQ G (subU X Y) v hvW k hLspec.2 hAspec.2
                have hzero_k : kz1 G (subU X Y) k = 0 := by by_contra hne0;have hpos1 : 0 < kz1 G (subU X Y) k := Nat.pos_of_ne_zero hne0;have hpos2 : 0 < kz1 G (subU X Y) (k + 1) := hsame ▸ hpos1;exact Nat.succ_ne_self k (kzE hWspec hpos2 hpos1)
                have hdW_none : dFun X Y = none := by
                  cases hdW : dFun X Y with
                  | none => rfl
                  | some d =>
                    rw [hdW] at hWspec;have hd1 : kz1 G (subU X Y) d = 1 := by simp [hWspec.2 d]
                    have hle : d = k \/ d = k + 1 := by
                      cases d with
                      | zero =>
                        have := kzL G (subU X Y) ⟨v,hvW⟩;omega
                      | succ d' =>
                        have hle' := kzF G (subU X Y) v hvW d';rw [hAspec.2 (d' + 1),hLspec.2 d'] at hle'
                        split_ifs at hle' <;> omega
                    rcases hle with rfl | rfl <;> omega
                exact Or.inr (Or.inr (Or.inl ⟨k,hdW_none,rfl,rfl⟩))
              ·
                exfalso
                by_cases hadj_kl : k + 1 = l
                . subst hadj_kl;have h2 := kzR G (subU X Y) v hvW k hLspec.2 hAspec.2;have hle1 := kzO hWspec (k + 1);omega
                ·
                  have hl_ne0 : l ≠ 0 := by
                    intro hl0;subst hl0;have hA0 : kz1 G (kz9 (subU X Y) v) 0 = 1 := by simp [hAspec.2 0]
                    have hAemp : kz9 (subU X Y) v = ∅ := by by_contra hneA;have := kzL G (kz9 (subU X Y) v) (nonempty_iff_ne_empty.mpr hneA);omega
                    have hLemp : kz5 G (subU X Y) v = ∅ :=
                      subset_empty.mp (hAemp ▸ kzu G (subU X Y) v)
                    have hL0 : kz1 G (kz5 G (subU X Y) v) 0 = 1 := by rw [hLemp,kzN];simp
                    rw [hLspec.2 0] at hL0;split_ifs at hL0 with hk0;exact hkl hk0.symm
                  have hb1 : kz1 G (subU X Y) (k + 1) = 1 := by
                    rw [kzI G (subU X Y) v hvW k
                      (by rw [hAspec.2 (k + 1)];simp [hadj_kl])
                      (by rw [hAspec.2 k];simp [hkl]),hLspec.2 k];simp
                  have hb2 : kz1 G (subU X Y) l = 1 := by
                    rw [kzJ G (subU X Y) v hvW l
                      (by rw [hLspec.2 l];simp [Ne.symm hkl])
                      (Or.inr (by rw [hLspec.2 (l - 1)];split_ifs with h';omega;rfl)),hAspec.2 l];simp
                  exact hadj_kl (kzE hWspec (by omega) (by omega))
      ·
        have hn1 : ¬ G.IsIndepSet ((insert v X : FS n) : Set (Fin n)) := λ h =>
          hXind (h.mono (by exact_mod_cast subset_insert v X))
        exact Or.inl ⟨by dsimp only [dFun];rw [dif_neg (λ h => hXind h.1)],
                      by dsimp only [dFun];rw [dif_neg (λ h => hn1 h.1)],
                      by dsimp only [dFun];rw [dif_neg (λ h => hXind h.1)]⟩
    have hsub_v_empty : ∀ v ∈ U,subU {v} ∅ = kz5 G U v := λ v _ => by
      ext w;simp [subU,kz5]
    have hsub_empty_v : ∀ v ∈ U,subU ∅ {v} = kz9 U v := λ v _ => by
      ext w;simp [subU,kz9];tauto
    have hno_two_betti : ∀ k l : ℕ,k < l -> 0 < kz1 G U k -> 0 < kz1 G U l -> False := by
      intro k l hkl hbk hbl
      have hk_pos : 1 <= k := by
        have h0 := kzL G U hUne;by_contra hk0;push Not at hk0;have : k = 0 := by omega
        subst this;omega
      have hv_split : ∀ v ∈ U,
          (dFun {v} ∅ = some (k - 1) /\ dFun ∅ {v} = some l) ∨
          (dFun {v} ∅ = some (l - 1) /\ dFun ∅ {v} = some k) := by
        intro v hvU
        have hLspec := hdFun_spec {v} ∅ (singleton_subset_iff.mpr hvU) (empty_subset _)
          ⟨v,by simp⟩ (by simp)
        have hAspec := hdFun_spec ∅ {v} (empty_subset _) (singleton_subset_iff.mpr hvU)
          ⟨v,by simp⟩ (by simp)
        rw [hsub_v_empty v hvU] at hLspec;rw [hsub_empty_v v hvU] at hAspec;have hlek := kzF G U v hvU (k - 1);have hlel := kzF G U v hvU (l - 1);rw [show k - 1 + 1 = k by omega] at hlek
        rw [show l - 1 + 1 = l by omega] at hlel
        cases hdL : dFun {v} ∅ with
        | none =>
          rw [hdL] at hLspec;have hkA : 0 < kz1 G (kz9 U v) k := by have := hLspec.2 (k - 1);omega
          have hlA : 0 < kz1 G (kz9 U v) l := by have := hLspec.2 (l - 1);omega
          exact absurd (kzE hAspec hkA hlA) (ne_of_lt hkl)
        | some dL =>
          rw [hdL] at hLspec
          cases hdA : dFun ∅ {v} with
          | none =>
            rw [hdA] at hAspec;have hkL : 0 < kz1 G (kz5 G U v) (k - 1) := by have := hAspec.2 k;omega
            have hlL : 0 < kz1 G (kz5 G U v) (l - 1) := by have := hAspec.2 l;omega
            have := kzE hLspec hkL hlL;omega
          | some dA =>
            rw [hdA] at hAspec;have h1 := hLspec.2 (k - 1);have h2 := hAspec.2 k;have h3 := hLspec.2 (l - 1);have h4 := hAspec.2 l
            by_cases hdk : dL = k - 1
            . left;refine ⟨congrArg some hdk,congrArg some ?_⟩
              have h3' : kz1 G (kz5 G U v) (l - 1) = 0 := by rw [h3];split_ifs with h <;> omega
              have h4' : 0 < kz1 G (kz9 U v) l := by omega
              rw [h4] at h4';split_ifs at h4' with h;exact h.symm;omega
            . right;have h1' : kz1 G (kz5 G U v) (k - 1) = 0 := by rw [h1];split_ifs with h <;> omega
              have h2' : 0 < kz1 G (kz9 U v) k := by omega
              have hdAk : dA = k := by rw [h2] at h2';split_ifs at h2' with h;exact h.symm;omega
              have h4' : kz1 G (kz9 U v) l = 0 := by rw [h4];split_ifs with h <;> omega
              have h3' : 0 < kz1 G (kz5 G U v) (l - 1) := by omega
              have hdLl : dL = l - 1 := by rw [h3] at h3';split_ifs at h3' with h;exact h.symm;omega
              exact ⟨congrArg some hdLl,congrArg some hdAk⟩
      let V₁ : FS n := U.filter (λ v => dFun {v} ∅ = some (k - 1) /\ dFun ∅ {v} = some l);let V₂ : FS n := U.filter (λ v => dFun {v} ∅ = some (l - 1) /\ dFun ∅ {v} = some k);have hV₁U : V₁ ⊆ U := filter_subset _ U;have hV₂U : V₂ ⊆ U := filter_subset _ U
      have hpart : ∀ v ∈ U,v ∈ V₁ ↔ v ∉ V₂ := λ v hvU => by
        simp only [V₁,V₂,mem_filter,hvU,true_and];rcases hv_split v hvU with ⟨h1,h2⟩ | ⟨h1,h2⟩
        . constructor
          . intro _ ⟨_,h2'⟩;rw [h2] at h2';exact absurd (Option.some.inj h2') (ne_of_gt hkl)
          . intro _;exact ⟨h1,h2⟩
        . constructor
          . intro ⟨_,h2'⟩ _;rw [h2] at h2';exact absurd (Option.some.inj h2') (ne_of_lt hkl)
          . intro h;exact absurd ⟨h1,h2⟩ h
      have hV₂_ind : G.IsIndepSet (V₂ : Set (Fin n)) := by
        intro u hu v hv huv hadj;have hu' := mem_filter.mp hu;have hv' := mem_filter.mp hv
        have ht1 := htriple {u} ∅ v (singleton_subset_iff.mpr hu'.1) (empty_subset _)
          (disjoint_empty_right _) ⟨u,by simp⟩ hv'.1 (by simp [Ne.symm huv]) (by simp)
        have ht2 := htriple ∅ {v} u (empty_subset _) (singleton_subset_iff.mpr hv'.1)
          (disjoint_empty_left _) ⟨v,by simp⟩ hu'.1 (by simp) (by simp [huv])
        rw [hu'.2.1] at ht1;rw [hv'.2.2] at ht2
        have hduv_none : dFun {u} {v} = none := by
          rcases ht1 with ⟨h,_,_⟩ | ⟨a,h1,_,h3⟩ | ⟨a,h,_,_⟩ | ⟨a,_,_,h3⟩
          . exact nomatch h
          . rcases ht2 with ⟨h',_,_⟩ | ⟨b,_,h2',_⟩ | ⟨b,h',_,_⟩ | ⟨b,h1',h2',_⟩
            . exact nomatch h'
            . exact h2'
            . exact nomatch h'
            . have ha := Option.some.inj h1;have hb := Option.some.inj h1';change dFun {u} {v} = some a at h3;change dFun {u} {v} = some b at h2'
              rw [h3] at h2';have := Option.some.inj h2';omega
          . exact nomatch h
          . exact h3
        rcases ht1 with ⟨h,_,_⟩ | ⟨a,_,_,h3⟩ | ⟨a,h,_,_⟩ | ⟨a,_,h2,_⟩
        . exact nomatch h
        . change dFun {u} {v} = some a at h3;rw [hduv_none] at h3;exact nomatch h3
        . exact nomatch h
        . have hind_uv := hdFun_indep_of_some h2
          exact hind_uv (mem_insert_of_mem (mem_singleton_self u))
            (mem_insert_self v {u}) huv hadj
      have hV₁_ne : V₁.Nonempty := by
        by_contra hem;rw [not_nonempty_iff_eq_empty] at hem
        have hUV₂ : U = V₂ := Finset.Subset.antisymm (λ v hv => by
          by_contra hv2;have := (hpart v hv).mpr hv2;rw [hem] at this;exact notMem_empty v this) hV₂U
        exact hUnotInd (hUV₂ ▸ hV₂_ind)
      have hind_V₁ : ∀ m : ℕ,1 <= m →
          ∀ X Y : FS n,X ⊆ V₁ -> Y ⊆ V₁ -> Disjoint X Y -> X.card + Y.card = m →
          (Y = ∅ -> X.card <= k /\ dFun X ∅ = some (k - X.card)) ∧
          (X.Nonempty -> Y.Nonempty -> dFun X Y = none) ∧
          (X = ∅ -> dFun ∅ Y = some l) := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro hm1 X Y hXV hYV hdisj hsum
          by_cases hm_eq1 : m = 1
          . refine ⟨λ hY => ?_,λ hX hY => ?_,λ hX => ?_⟩
            . subst hY;simp at hsum
              obtain ⟨v,rfl⟩ := card_eq_one.mp (hsum.trans hm_eq1)
              have hv1 := mem_filter.mp (hXV (mem_singleton_self v));exact ⟨hk_pos,by simpa using hv1.2.1⟩
            . have := card_pos.mpr hX;have := card_pos.mpr hY;omega
            . subst hX;simp at hsum
              obtain ⟨v,rfl⟩ := card_eq_one.mp (hsum.trans hm_eq1)
              have hv1 := mem_filter.mp (hYV (mem_singleton_self v));exact hv1.2.2
          . have hm_ge2 : 2 <= m := by omega
            let A : FS n := X ∪ Y;have hAV : A ⊆ V₁ := union_subset hXV hYV;have hAcard : A.card = m := by rw [card_union_of_disjoint hdisj,hsum]
            have hstep1 : (dFun ∅ A = none \/ dFun ∅ A = some l) ∧
                ∀ a ∈ A,(dFun ∅ A = none -> dFun {a} (A.erase a) = some (l - 1)) ∧
                         (dFun ∅ A = some l -> dFun {a} (A.erase a) = none) := by
              have hfor : ∀ a ∈ A,
                  (dFun ∅ A = some l /\ dFun {a} (A.erase a) = none) ∨
                  (dFun ∅ A = none /\ dFun {a} (A.erase a) = some (l - 1)) := by
                intro a haA;have hAsub : A.erase a ⊆ V₁ := (erase_subset a A).trans hAV;have hAecard : (A.erase a).card = m - 1 := by rw [card_erase_of_mem haA,hAcard]
                have hih := (ihm (m - 1) (by omega) (by omega) ∅ (A.erase a)
                  (empty_subset _) hAsub (disjoint_empty_left _) (by simp [hAecard])).2.2 rfl
                have htr := htriple ∅ (A.erase a) a (empty_subset _) (hAsub.trans hV₁U)
                  (disjoint_empty_left _)
                  (card_pos.mp (by simp [hAecard];omega)) (hV₁U (hAV haA)) (by simp) (notMem_erase a A)
                rw [hih,insert_erase haA] at htr;rcases htr with ⟨h,_,_⟩ | ⟨c,h1,h2,h3⟩ | ⟨c,h,_,_⟩ | ⟨c,h1,h2,h3⟩
                . exact nomatch h
                . left;have hc := Option.some.inj h1;subst hc;exact ⟨h3,h2⟩
                . exact nomatch h
                . right;have hc := Option.some.inj h1;exact ⟨h3,by change dFun {a} (A.erase a) = some c at h2;rw [h2];congr 1;omega⟩
              obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0 < A.card by omega)
              refine ⟨?_,λ a ha => ?_⟩
              . rcases hfor a₀ ha₀ with ⟨h,_⟩ | ⟨h,_⟩
                . exact Or.inr h
                . exact Or.inl h
              . rcases hfor a ha with ⟨h1,h2⟩ | ⟨h1,h2⟩
                . exact ⟨λ hn => absurd (hn.symm.trans h1) (by simp),λ _ => h2⟩
                . exact ⟨λ _ => h2,λ hl => absurd (hl.symm.trans h1) (by simp)⟩
            have hpart_ind : ∀ r : ℕ,1 <= r -> r < m →
                ∀ A₁ A₂ : FS n,Disjoint A₁ A₂ -> A₁ ∪ A₂ = A -> A₁.card = r →
                (dFun ∅ A = none -> dFun A₁ A₂ = some (l - 1)) ∧
                (dFun ∅ A = some l -> dFun A₁ A₂ = none) := by
              intro r
              induction r with
              | zero => intro h;omega
              | succ r ih_r =>
                intro _ hrm A₁ A₂ hd12 hun hcard1
                cases r with
                | zero =>
                  obtain ⟨a,rfl⟩ := card_eq_one.mp hcard1
                  have haA : a ∈ A := hun ▸ mem_union_left _ (mem_singleton_self a)
                  have hA2 : A₂ = A.erase a := by
                    ext x;rw [← hun];simp only [mem_erase,mem_union,mem_singleton];constructor
                    . intro hx;exact ⟨λ h => disjoint_left.mp hd12 (mem_singleton.mpr h) hx,Or.inr hx⟩
                    . rintro ⟨hne,rfl | hx⟩;exact absurd rfl hne;exact hx
                  rw [hA2];exact hstep1.2 a haA
                | succ r' =>
                  obtain ⟨a,ha1⟩ := card_pos.mp (show 0 < A₁.card by omega)
                  have hA1e_ne : (A₁.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha1,hcard1];omega)
                  have hA2_ne : A₂.Nonempty := by
                    have hsumA : A₁.card + A₂.card = m := by rw [← card_union_of_disjoint hd12,hun,hAcard]
                    exact card_pos.mp (by omega)
                  have hA1eV : A₁.erase a ⊆ V₁ := (erase_subset a A₁).trans ((hun ▸ subset_union_left).trans hAV);have hA2V : A₂ ⊆ V₁ := (hun ▸ subset_union_right).trans hAV;have hdisj_e : Disjoint (A₁.erase a) A₂ := hd12.mono_left (erase_subset a A₁)
                  have hcard_e : (A₁.erase a).card + A₂.card = m - 1 := by
                    have hsumA : A₁.card + A₂.card = m := by rw [← card_union_of_disjoint hd12,hun,hAcard]
                    rw [card_erase_of_mem ha1];omega
                  have hmid_none : dFun (A₁.erase a) A₂ = none :=
                    (ihm (m - 1) (by omega) (by omega) (A₁.erase a) A₂ hA1eV hA2V hdisj_e hcard_e).2.1 hA1e_ne hA2_ne
                  have haA2 : a ∉ A₂ := disjoint_left.mp hd12 ha1
                  have htr := htriple (A₁.erase a) A₂ a (hA1eV.trans hV₁U) (hA2V.trans hV₁U) hdisj_e
                    (hA2_ne.mono subset_union_right) (hV₁U (hAV (hun ▸ mem_union_left _ ha1)))
                    (notMem_erase a A₁) haA2
                  rw [hmid_none,insert_erase ha1] at htr
                  have heq_step : dFun A₁ A₂ = dFun (A₁.erase a) (insert a A₂) := by
                    rcases htr with ⟨_,h2,h3⟩ | ⟨_,h1,_,_⟩ | ⟨c,_,h2,h3⟩ | ⟨_,h1,_,_⟩
                    . exact h2.trans h3.symm
                    . exact nomatch h1
                    . exact h2.trans h3.symm
                    . exact nomatch h1
                  rw [heq_step]
                  have hd_new : Disjoint (A₁.erase a) (insert a A₂) :=
                    disjoint_insert_right.mpr ⟨notMem_erase a A₁,hdisj_e⟩
                  have hun_new : A₁.erase a ∪ insert a A₂ = A := by
                    rw [← hun];ext x;simp only [mem_union,mem_erase,mem_insert]
                    by_cases hxa : x = a
                    . subst hxa;simp [ha1]
                    . simp [hxa]
                  exact ih_r (by omega) (by omega) (A₁.erase a) (insert a A₂) hd_new hun_new
                    (by rw [card_erase_of_mem ha1,hcard1];omega)
            obtain ⟨a,haA⟩ := card_pos.mp (show 0 < A.card by omega)
            have hAecard : (A.erase a).card = m - 1 := by rw [card_erase_of_mem haA,hAcard]
            have hAeV : A.erase a ⊆ V₁ := (erase_subset a A).trans hAV
            have ⟨hAe_le,hAe_val⟩ := (ihm (m - 1) (by omega) (by omega) (A.erase a) ∅ hAeV
              (empty_subset _) (disjoint_empty_right _) (by simp [hAecard])).1 rfl
            rw [hAecard] at hAe_le hAe_val
            have htr := htriple (A.erase a) ∅ a (hAeV.trans hV₁U) (empty_subset _)
              (disjoint_empty_right _) (card_pos.mp (by simp [hAecard];omega))
              (hV₁U (hAV haA)) (notMem_erase a A) (by simp)
            rw [hAe_val,insert_erase haA] at htr
            have hpart_a := hpart_ind (m - 1) (by omega) (by omega) (A.erase a) {a}
              (disjoint_singleton_right.mpr (notMem_erase a A))
              (by ext x;simp [mem_erase];by_cases hx : x = a;subst hx;simp [haA];simp [hx]) hAecard
            have hd_a_none : dFun (A.erase a) {a} = none := by
              by_contra hne_none
              have hval_l : dFun (A.erase a) {a} = some (l - 1) := by
                rcases hstep1.1 with h0 | hl
                . exact hpart_a.1 h0
                . exact absurd (hpart_a.2 hl) hne_none
              rcases htr with ⟨h,_,_⟩ | ⟨c,h1,_,h3⟩ | ⟨c,h,_,_⟩ | ⟨c,_,_,h3⟩
              . exact nomatch h
              . have hc := Option.some.inj h1;change dFun (A.erase a) {a} = some c at h3
                rw [hval_l] at h3;have hcl := Option.some.inj h3;omega
              . exact nomatch h
              . exact hne_none h3
            have h_empty_A : dFun ∅ A = some l := by
              rcases hstep1.1 with h0 | hl
              . have := hpart_a.1 h0;rw [hd_a_none] at this;exact nomatch this
              . exact hl
            have h_A_empty : m <= k /\ dFun A ∅ = some (k - m) := by
              rcases htr with ⟨h,_,_⟩ | ⟨c,_,_,h3⟩ | ⟨c,h,_,_⟩ | ⟨c,h1,h2,_⟩
              . exact nomatch h
              . change dFun (A.erase a) {a} = some c at h3;rw [hd_a_none] at h3;exact nomatch h3
              . exact nomatch h
              . have hc := Option.some.inj h1;exact ⟨by omega,by rw [h2];congr 1;omega⟩
            refine ⟨λ hY => ?_,λ hXne hYne => ?_,λ hX => ?_⟩
            . subst hY;have hAX : A = X := by simp [A]
              rw [hAX] at h_A_empty hAcard;exact hAcard ▸ h_A_empty
            . have hXlt : X.card < m := by have := card_pos.mpr hYne;omega
              exact (hpart_ind X.card (card_pos.mpr hXne) hXlt X Y hdisj rfl rfl).2 h_empty_A
            . subst hX;have hAY : A = Y := by simp [A]
              exact hAY ▸ h_empty_A
      have h_dV₁ : dFun ∅ V₁ = some l :=
        (hind_V₁ V₁.card (card_pos.mpr hV₁_ne) ∅ V₁ (empty_subset _) (Finset.Subset.refl _)
          (disjoint_empty_left _) (by simp)).2.2 rfl
      have hsub_V₁ : subU ∅ V₁ = V₂ := by
        ext v;simp only [subU,mem_filter,notMem_empty,not_false_eq_true,
          IsEmpty.forall_iff,implies_true,and_true,true_and]
        constructor
        . rintro ⟨hvU,hv1⟩;by_contra hv2;exact hv1 ((hpart v hvU).mpr hv2)
        . intro hv2;have hvU := hV₂U hv2;exact ⟨hvU,λ hv1 => (hpart v hvU).mp hv1 hv2⟩
      have hV₁spec := hdFun_spec ∅ V₁ (empty_subset _) hV₁U (hV₁_ne.mono subset_union_right) (by simp);rw [hsub_V₁,h_dV₁] at hV₁spec
      by_cases hV₂ne : V₂.Nonempty
      . have h0 := kzM G V₂ hV₂ne hV₂_ind l;have h1 := hV₁spec.2 l;simp at h1;omega
      . rw [not_nonempty_iff_eq_empty] at hV₂ne;rw [hV₂ne] at hV₁spec;have h1 := hV₁spec.2 l;rw [kzN] at h1;split_ifs at h1 <;> omega
    have htotal_betti : ∑ i ∈ range (n + 1),kz1 G U i <= 1 := by
      by_contra hgt1;push Not at hgt1
      have hex : ∃ k ∈ range (n + 1),0 < kz1 G U k := by
        by_contra hall;push Not at hall
        have h0 : ∑ i ∈ range (n + 1),kz1 G U i = 0 :=
          sum_eq_zero λ i hi => Nat.eq_zero_of_le_zero (hall i hi)
        omega
      obtain ⟨k,hk_mem,hbk_pos⟩ := hex
      have hother : ∀ i ∈ range (n + 1),i ≠ k -> kz1 G U i = 0 := by
        intro i _ hik;by_contra hbi0;rcases lt_or_gt_of_ne hik with hlt | hgt
        . exact hno_two_betti i k hlt (Nat.pos_of_ne_zero hbi0) hbk_pos
        . exact hno_two_betti k i hgt hbk_pos (Nat.pos_of_ne_zero hbi0)
      have hsum_eq : ∑ i ∈ range (n + 1),kz1 G U i = kz1 G U k :=
        sum_eq_single k (λ i hi hik => hother i hi hik) (λ h => absurd hk_mem h)
      have hbk_ge2 : 2 <= kz1 G U k := by omega
      have heul := kzD G U
      have hlhs : (∑ i ∈ range (n + 1),(-1 : ℤ) ^ i * (kz1 G U i : ℤ)) =
          (-1 : ℤ) ^ k * (kz1 G U k : ℤ) :=
        sum_eq_single k (λ i hi hik => by rw [hother i hi hik];simp) (λ h => absurd hk_mem h)
      have habs_lhs : |∑ i ∈ range (n + 1),(-1 : ℤ) ^ i * (kz1 G U i : ℤ)| = (kz1 G U k : ℤ) := by rw [hlhs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm;have hcsss_U := hCSSS (SimpleGraph.comap (λ i : Fin U.card => (e i).1) G) (kzy hG U e)
      have hbridge : (∑ k ∈ range (n + 1),(-1 : ℤ) ^ k * (kz1 G U k : ℤ)) =
          ∑ t : Finset (Fin U.card),
            if (SimpleGraph.comap (λ i : Fin U.card => (e i).1) G).IsIndepSet (t : Set (Fin U.card))
            then (-1 : ℤ) ^ t.card else 0 := heul.trans (kzz G U e)
      have hcsss_U' : |∑ k ∈ range (n + 1),(-1 : ℤ) ^ k * (kz1 G U k : ℤ)| <= 1 := by rw [hbridge];convert hcsss_U
      rw [habs_lhs] at hcsss_U';omega
    have hdiag : ∀ v ∈ U,∃ d : ℕ,1 <= d /\ dFun {v} ∅ = some d /\ dFun ∅ {v} = some d := by
      intro v hvU;have hLspec := hdFun_spec {v} ∅ (singleton_subset_iff.mpr hvU) (empty_subset _) ⟨v,by simp⟩ (by simp)
      have hAspec := hdFun_spec ∅ {v} (empty_subset _) (singleton_subset_iff.mpr hvU) ⟨v,by simp⟩ (by simp)
      rw [hsub_v_empty v hvU] at hLspec;rw [hsub_empty_v v hvU] at hAspec
      cases hdL : dFun {v} ∅ with
      | none =>
        rw [hdL] at hLspec;exact absurd ⟨dFun ∅ {v},upgradeG1 U v hvU (dFun ∅ {v}) hLspec hAspec⟩ hbad
      | some dL =>
        rw [hdL] at hLspec
        cases hdA : dFun ∅ {v} with
        | none =>
          rw [hdA] at hAspec;exact absurd ⟨some (dL + 1),upgradeG2 U v hvU dL hAspec hLspec⟩ hbad
        | some dA =>
          rw [hdA] at hAspec
          have hdA_pos : 1 <= dA := by
            by_contra h0;push Not at h0;have hA0 : dA = 0 := by omega
            subst hA0
            have hAemp : kz9 U v = ∅ := by by_contra hneA;have := kzL G (kz9 U v) (nonempty_iff_ne_empty.mpr hneA);have := hAspec.2 0;simp at this;omega
            have hUeq : U = {v} := by
              ext w;constructor
              . intro hw;by_contra hne;have : w ∈ kz9 U v := mem_erase.mpr ⟨notMem_singleton.mp hne,hw⟩;rw [hAemp] at this;exact notMem_empty w this
              . intro hw;exact (mem_singleton.mp hw) ▸ hvU
            exact hUnotInd (by rw [hUeq];simp)
          have hdL_pos : 1 <= dL := by
            by_contra h0;push Not at h0;have hL0 : dL = 0 := by omega
            subst hL0
            have hLemp : kz5 G U v = ∅ := by by_contra hneL;have := kzL G (kz5 G U v) (nonempty_iff_ne_empty.mpr hneL);have := hLspec.2 0;simp at this;omega
            have hA_ne : (kz9 U v).Nonempty := by by_contra hem;rw [not_nonempty_iff_eq_empty] at hem;have h0 := hAspec.2 dA;rw [hem,kzN] at h0;split_ifs at h0 <;> omega
            have hA_ind : G.IsIndepSet ((kz9 U v : FS n) : Set (Fin n)) := by
              intro a ha b hb hab hadj;have ha' := mem_erase.mp ha;have hb' := mem_erase.mp hb
              have hva : G.Adj v a := by
                by_contra hna;have : a ∈ kz5 G U v := mem_filter.mpr ⟨ha'.2,ha'.1,hna⟩
                rw [hLemp] at this;exact notMem_empty a this
              have hvb : G.Adj v b := by
                by_contra hnb;have : b ∈ kz5 G U v := mem_filter.mpr ⟨hb'.2,hb'.1,hnb⟩
                rw [hLemp] at this;exact notMem_empty b this
              exact kzt hG hva hadj hvb
            have h0 := kzM G (kz9 U v) hA_ne hA_ind dA;have h1 := hAspec.2 dA;simp at h1;omega
          have hdL_lt : dL + 1 < n + 1 := by
            have hle : dL <= (kz5 G U v).card := by by_contra hgt;push Not at hgt;have := kzP G (kz5 G U v) dL hgt;have := hLspec.2 dL;simp at this;omega
            have hltU : (kz5 G U v).card < U.card := by refine card_lt_card ⟨filter_subset _ U,λ hsub => ?_⟩;exact (mem_filter.mp (hsub hvU)).2.1 rfl
            have hUn : U.card <= n := by simpa using card_le_univ U
            omega
          have hdA_lt : dA < n + 1 := by
            have hle : dA <= (kz9 U v).card := by by_contra hgt;push Not at hgt;have := kzP G (kz9 U v) dA hgt;have := hAspec.2 dA;simp at this;omega
            have hUn : (kz9 U v).card <= n := by simpa using card_le_univ (kz9 U v)
            omega
          have hdLA : dL = dA := by
            by_contra hne
            by_cases hadj_d : dL + 1 = dA
            . subst hadj_d;have h2 := kzR G U v hvU dL hLspec.2 hAspec.2
              have hle := single_le_sum (f := λ i => kz1 G U i)
                (λ _ _ => Nat.zero_le _) (mem_range.mpr hdL_lt)
              omega
            . have hb1 : kz1 G U (dL + 1) = 1 := by
                rw [kzI G U v hvU dL
                  (by rw [hAspec.2 (dL + 1)];simp [hadj_d])
                  (by rw [hAspec.2 dL];simp [hne]),hLspec.2 dL];simp
              have hb2 : kz1 G U dA = 1 := by
                rw [kzJ G U v hvU dA
                  (by rw [hLspec.2 dA];simp [Ne.symm hne])
                  (Or.inr (by rw [hLspec.2 (dA - 1)];split_ifs with h';omega;rfl)),hAspec.2 dA];simp
              have hle : kz1 G U (dL + 1) + kz1 G U dA <= ∑ i ∈ range (n + 1),kz1 G U i := by
                have hsub : ({dL + 1,dA} : Finset ℕ) ⊆ range (n + 1) := by intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl <;> exact mem_range.mpr (by assumption)
                calc kz1 G U (dL + 1) + kz1 G U dA
                    = ∑ i ∈ ({dL + 1,dA} : Finset ℕ),kz1 G U i := by rw [sum_pair hadj_d]
                  _ <= ∑ i ∈ range (n + 1),kz1 G U i :=
                      sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ => Nat.zero_le _
              omega
          exact ⟨dL,hdL_pos,rfl,hdLA ▸ rfl⟩
    obtain ⟨v₀,hv₀⟩ := hUne
    obtain ⟨k,hk_pos,hv₀L,hv₀A⟩ := hdiag v₀ hv₀
    have hall_k : ∀ v ∈ U,dFun {v} ∅ = some k /\ dFun ∅ {v} = some k := by
      intro v hv
      obtain ⟨d,hd_pos,hvL,hvA⟩ := hdiag v hv
      suffices hdk : d = k by subst hdk;exact ⟨hvL,hvA⟩
      by_contra hne
      have hnot_lt : ∀ u w : Fin n,u ∈ U -> w ∈ U -> ∀ p q : ℕ,p < q →
          dFun {u} ∅ = some p -> dFun ∅ {u} = some p →
          dFun {w} ∅ = some q -> dFun ∅ {w} = some q -> False := by
        intro u w hu hw p q hpq huL huA hwL hwA;have huw : u ≠ w := λ h => by subst h;rw [huL] at hwL;have := Option.some.inj hwL;omega
        have ht1 := htriple {w} ∅ u (singleton_subset_iff.mpr hw) (empty_subset _)
          (disjoint_empty_right _) ⟨w,by simp⟩ hu (by simp [huw]) (by simp)
        have ht2 := htriple {u} ∅ w (singleton_subset_iff.mpr hu) (empty_subset _)
          (disjoint_empty_right _) ⟨u,by simp⟩ hw (by simp [Ne.symm huw]) (by simp)
        have ht3 := htriple ∅ {u} w (empty_subset _) (singleton_subset_iff.mpr hu)
          (disjoint_empty_left _) ⟨u,by simp⟩ hw (by simp) (by simp [Ne.symm huw])
        rw [hwL] at ht1;rw [huL] at ht2;rw [huA] at ht3;have hpair : insert u ({w} : FS n) = insert w {u} := by ext x;simp [or_comm]
        rw [hpair] at ht1
        have hdwu : dFun {w} {u} = some q := by
          rcases ht1 with ⟨h,_,_⟩ | ⟨a,h1,_,h3⟩ | ⟨a,h,_,_⟩ | ⟨a,h1,h2,_⟩
          . exact nomatch h
          . exact (Option.some.inj h1) ▸ h3
          . exact nomatch h
          ·
            have ha := Option.some.inj h1;rcases ht2 with ⟨h',_,_⟩ | ⟨b,_,h2',_⟩ | ⟨b,h',_,_⟩ | ⟨b,h1',h2',_⟩
            . exact nomatch h'
            . rw [h2] at h2';exact nomatch h2'
            . exact nomatch h'
            . have hb := Option.some.inj h1';rw [h2] at h2';have := Option.some.inj h2';omega
        have hdwu' : dFun (insert w (∅ : FS n)) ({u} : FS n) = some q := hdwu;rw [hdwu'] at ht3;rcases ht3 with ⟨h,_,_⟩ | ⟨a,_,h2,_⟩ | ⟨a,h,_,_⟩ | ⟨a,h1,h2,_⟩
        . exact nomatch h
        . exact nomatch h2
        . exact nomatch h
        . have h1' := Option.some.inj h1;have h2' := Option.some.inj h2;omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . exact hnot_lt v v₀ hv hv₀ d k hlt hvL hvA hv₀L hv₀A
      . exact hnot_lt v₀ v hv₀ hv k d hgt hv₀L hv₀A hvL hvA
    apply hUnotInd;intro u hu v hv huv hadj
    have ht1 := htriple {v} ∅ u (singleton_subset_iff.mpr hv) (empty_subset _)
      (disjoint_empty_right _) ⟨v,by simp⟩ hu (by simp [huv]) (by simp)
    have ht2 := htriple ∅ {u} v (empty_subset _) (singleton_subset_iff.mpr hu)
      (disjoint_empty_left _) ⟨u,by simp⟩ hv (by simp) (by simp [Ne.symm huv])
    rw [(hall_k v hv).1] at ht1;rw [(hall_k u hu).2] at ht2
    have hdvu_none : dFun {v} {u} = none := by
      rcases ht1 with ⟨h,_,_⟩ | ⟨a,h1,_,h3⟩ | ⟨a,h,_,_⟩ | ⟨a,_,_,h3⟩
      . exact nomatch h
      . rcases ht2 with ⟨h',_,_⟩ | ⟨b,_,h2',_⟩ | ⟨b,h',_,_⟩ | ⟨b,h1',h2',_⟩
        . exact nomatch h'
        . exact h2'
        . exact nomatch h'
        . have ha := Option.some.inj h1;have hb := Option.some.inj h1';change dFun {v} {u} = some a at h3;change dFun {v} {u} = some b at h2'
          rw [h3] at h2';have := Option.some.inj h2';omega
      . exact nomatch h
      . exact h3
    rcases ht1 with ⟨h,_,_⟩ | ⟨a,_,_,h3⟩ | ⟨a,h,_,_⟩ | ⟨a,_,h2,_⟩
    . exact nomatch h
    . change dFun {v} {u} = some a at h3;rw [hdvu_none] at h3;exact nomatch h3
    . exact nomatch h
    . have hind_uv := hdFun_indep_of_some h2
      exact hind_uv (mem_insert_self u {v})
        (mem_insert_of_mem (mem_singleton_self v)) huv hadj
end KimInduction
end OMA.Arxiv2009.Kim

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_11077.main := by
  classical
  intro n G
  constructor
  · intro hAll ⟨k, hk, v, hv⟩
    let U : Set (Fin n) := Set.range v
    have hset := (OMA.Arxiv2009.Top.ir_set_homeomorph G U).symm
    have hadj : ∀ i j : Fin (3 * k), G.Adj (v i) (v j) ↔ (OMA.Arxiv2009.Top.cycleGraph' (3 * k)).Adj i j := by
      intro i j
      constructor
      · intro h
        exact ⟨fun hij => G.ne_of_adj h (congrArg v hij), (hv i j).mp h⟩
      · rintro ⟨_, h⟩
        exact (hv i j).mpr h
    have hhomeo : OMA.Arxiv2009.Top.IR (OMA.Arxiv2009.Top.cycleGraph' (3 * k)) Finset.univ ≃ₜ
        OMA.S_arxiv_2009_11077.IndependenceRealization G U :=
      (OMA.Arxiv2009.Top.ir_homeomorph_induced (OMA.Arxiv2009.Top.cycleGraph' (3 * k)) G
        _ v (by ext x; simp [U]) hadj).trans hset
    have heq := hhomeo.toHomotopyEquiv
    by_cases hk1 : k = 1
    · subst hk1
      have ⟨hnc, hns⟩ := OMA.Arxiv2009.Top.c3_not_contractible_or_sphere
      rcases hAll U with hC | ⟨d, ⟨e⟩⟩
      · exact hnc (OMA.Arxiv2009.Top.contractible_of_heq heq hC)
      · exact (hns d).false (heq.trans e)
    · have hk2 : 2 ≤ k := by omega
      have : NeZero k := ⟨by omega⟩
      obtain ⟨eW⟩ := OMA.Arxiv2009.Top.cycle3k_homotopyEquiv_wedgeSpheres k hk2
      have ⟨hnc, hns⟩ := OMA.Arxiv2009.MV.wedgeSpheres_not_contractible_or_sphere k hk2
      rcases hAll U with hC | ⟨d, ⟨e⟩⟩
      · exact hnc (OMA.Arxiv2009.Top.contractible_of_heq (eW.symm.trans heq) hC)
      · exact (hns d).false ((eW.symm.trans heq).trans e)
  · intro hG U
    have hKim := OMA.Arxiv2009.Kim.kim_induction
      (fun G' => ⟨OMA.Arxiv2009.Top.ir_empty_homotopyEquiv G'⟩)
      (fun G' U' hne hind => OMA.Arxiv2009.Top.ir_contractible_of_indep G' U' hne hind)
      (fun G' U' v hv hL => OMA.Arxiv2009.Top.homotopyEquiv_delV_of_contractible_linkV G' U' v hv hL)
      (fun G' U' v hv d hA hL => OMA.Arxiv2009.Top.homotopyEquiv_sphere_succ_of_contractible_delV G' U' v hv d hA hL)
      (fun H hH => by simpa [OMA.Arxiv2009.CSSS.eulerIndep] using OMA.Arxiv2009.CSSS.abs_eulerIndep_le_one H hH)
      G hG (@Set.toFinset (Fin n) U (Subtype.fintype (· ∈ U)))
    obtain ⟨o, ho⟩ := hKim
    have hset := (OMA.Arxiv2009.Top.ir_set_homeomorph G U).toHomotopyEquiv
    cases o with
    | none => exact Or.inl (OMA.Arxiv2009.Top.contractible_of_heq hset ho.1)
    | some d =>
      obtain ⟨e⟩ := ho.1
      exact Or.inr ⟨d, ⟨hset.trans e⟩⟩
