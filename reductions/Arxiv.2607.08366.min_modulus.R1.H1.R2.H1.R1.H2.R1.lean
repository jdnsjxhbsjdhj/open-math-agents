import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1

-- Reduction Arxiv.2607.08366.min_modulus.R1.H1.R2.H1.R1.H2.R1 of step Arxiv.2607.08366.min_modulus.R1.H1.R2.H1.R1.H2
-- Credit: @erubboli

/-!
Cancel the common part of the two triples in each translated-sum
intersection. A reduced ordered pair of disjoint j-sets has at most
C(10−2j,3−j) paddings, giving weights 28, 6 and 1. Distinct reduced
pairs at a fixed difference must cross in both directions.

The open inputs concern only the reduced pairs: an inverse assertion
for many singleton representations and an aggregate budget at levels
two and three. In the affine doubling case we prove the desired bound by
padding every nonempty subset of size at most five. This uses the idea
of @jeongminl and @alireza-karimi in the sibling level-five reduction,
but splits directly with a shift, without translating the validity test.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1_H2_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/114169 (via LTS Wiki)
-- Credit: @ACabrejas (validity-to-multiset lemma and sum conversion).
private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

variable {N : ℕ} {A : Finset (ZMod N)}

private lemma pad (t : ZMod N) (ht : ∀ x ∈ A, ∃ y ∈ A, y+y=x+t)
    (S : Finset (ZMod N)) (hs : S ⊆ A) (hne : 0 < #S) (r : ℕ) :
    ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ A) ∧ P.card = #S+r ∧
      P.sum = (∑ x ∈ S, x) + r • t ∧ (0 < r → ¬P.Nodup) := by
  induction r with
  | zero => exact ⟨S.val,fun _ hx => hs hx, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨P,hp,hc,he,_⟩ := ih
    induction P using Multiset.induction_on with
    | empty => simp at hc; omega
    | @cons x Q _ =>
      obtain ⟨y,hy,hy'⟩ := ht x (hp x (by simp))
      refine ⟨y ::ₘ y ::ₘ Q,?_,?_,?_,?_⟩
      · intro z hz
        simp only [Multiset.mem_cons,or_self_left] at hz
        rcases hz with rfl | hz
        · exact hy
        · exact hp z (by simp [hz])
      · simp only [Multiset.card_cons] at hc ⊢; omega
      · simp only [Multiset.sum_cons] at he ⊢
        rw [succ_nsmul]
        linear_combination he + hy'
      · simp

private lemma inside_sum (P : Multiset (ZMod N)) (hp : ∀ x ∈ P, x ∈ A) :
    P.sum ∈ P.card • A := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons x Q ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,succ_nsmul,add_comm (Q.card • A)]
    exact mem_add.mpr ⟨x,hp _ (by simp),Q.sum,ih (fun z hz => hp z (by simp [hz])),rfl⟩

lemma affine_five (hv : IsValidMod A) (ha : #A=10) (t : ZMod N)
    (ht : ∀ x ∈ A, ∃ y ∈ A, y+y=x+t) : 637 ≤ #(A+A+A+A+A) := by
  let B := (Icc 1 5).biUnion fun j => A.powersetCard j
  let val (S : Finset (ZMod N)) := (∑ x ∈ S, x) + (5-#S) • t
  have mem {S} (hs : S ∈ B) : S ⊆ A ∧ 0 < #S ∧ #S ≤ 5 := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hs
    obtain ⟨hs,he⟩ := mem_powersetCard.mp h
    exact ⟨hs,by rw [he]; exact (mem_Icc.mp hj).1,by rw [he]; exact (mem_Icc.mp hj).2⟩
  have card : #B = 637 := by
    unfold B
    rw [card_biUnion]
    · simp_rw [card_powersetCard,ha]
      decide
    · intro i _ j _ ne
      exact disjoint_left.mpr fun S hs ht =>
        ne ((mem_powersetCard.mp hs).2.symm.trans (mem_powersetCard.mp ht).2)
  have sub : B.image val ⊆ A+A+A+A+A := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hl,hu⟩ := mem hs
    obtain ⟨P,hp,hc,he,_⟩ := pad t ht S hs hl (5-#S)
    have h := inside_sum P hp
    rw [he,hc,Nat.add_sub_of_le hu] at h
    simpa only [show 5=(((1+1)+1)+1)+1 by decide,add_smul,one_smul] using h
  have compare (S T : Finset (ZMod N)) (hs : S ∈ B) (hT : T ∈ B)
      (hle : #S ≤ #T) (he : val S=val T) : S = T := by
    obtain ⟨hs,hl,_⟩ := mem hs
    obtain ⟨hT,_,hu⟩ := mem hT
    obtain ⟨P,hp,hc,hp',hr⟩ := pad t ht S hs hl (#T-#S)
    have eq : P.sum = ∑ x ∈ T, x := by
      unfold val at he
      rw [show 5-#S = (#T-#S)+(5-#T) by omega,add_smul,← add_assoc] at he
      exact hp'.trans (add_right_cancel he)
    have hit := multiset_eq_of_valid hv P hp T hT (by omega) eq
    have hcard : #S = #T := by
      by_contra hne
      exact hr (by omega) (hit.symm ▸ T.nodup)
    unfold val at he
    rw [hcard] at he
    exact Finset.val_injective (multiset_eq_of_valid hv S.val (fun _ h => hs h) T hT
      (by simpa using hcard) (by simpa using add_right_cancel he))
  have inj : Set.InjOn val (B : Set (Finset (ZMod N))) := by
    intro S hs T hT he
    rcases le_total #S #T with h|h
    · exact compare S T hs hT h he
    · exact (compare T S hT hs h he.symm).symm
  have := card_le_card sub
  rwa [card_image_of_injOn inj,card] at this

/-- Remove the common support of any two triples and use its size to
bound the number of original translates giving the same reduced pair. -/
lemma intersection_bound (hodd : N%2=1) (ha : #A=10) (p : ZMod N × ZMod N)
    (hne : p.1 ≠ p.2) :
    let D := fun j => ((A.powersetCard j) ×ˢ (A.powersetCard j)).filter fun w =>
      Disjoint w.1 w.2 ∧ 2*p.1+(∑ x ∈ w.1, x) = 2*p.2+∑ x ∈ w.2, x;
    #(((A.powersetCard 3).image fun P => 2*p.1+∑ x ∈ P, x) ∩
      ((A.powersetCard 3).image fun P => 2*p.2+∑ x ∈ P, x)) ≤
      28 * #(D 1) + 6 * #(D 2) + #(D 3) := by
  classical
  intro D
  let rest (w : Finset (ZMod N) × Finset (ZMod N)) := A \ (w.1 ∪ w.2)
  let code (j : ℕ) := (D j).sigma (α := fun _ => Finset (ZMod N))
    (fun w => (rest w).powersetCard (3-j))
  let raw (j : ℕ) := (code j).image fun e => 2*p.1 + ∑ x ∈ e.1.1 ∪ e.2, x
  have bound (j : ℕ) : #(raw j) ≤ (10-2*j).choose (3-j) * #(D j) := by
    refine card_image_le.trans ?_
    unfold code
    rw [card_sigma,mul_comm _ (#(D j))]
    apply le_of_eq
    calc
      _ = ∑ _w ∈ D j, (10-2*j).choose (3-j) := by
        refine sum_congr rfl fun w hw => ?_
        obtain ⟨hpair,hdis,_⟩ := mem_filter.mp hw
        obtain ⟨hu,hv⟩ := mem_product.mp hpair
        obtain ⟨hu,hcu⟩ := mem_powersetCard.mp hu
        obtain ⟨hv,hcv⟩ := mem_powersetCard.mp hv
        unfold rest
        rw [card_powersetCard,card_sdiff_of_subset (union_subset hu hv),
          card_union_of_disjoint hdis,hcu,hcv,ha,two_mul]
      _ = _ := by simp
  have sub : ((A.powersetCard 3).image fun P => 2*p.1+∑ x ∈ P, x) ∩
      ((A.powersetCard 3).image fun P => 2*p.2+∑ x ∈ P, x) ⊆ (raw 1 ∪ raw 2) ∪ raw 3 := by
    intro z hz
    obtain ⟨hs,ht⟩ := mem_inter.mp hz
    obtain ⟨S,hs,es⟩ := mem_image.mp hs
    obtain ⟨T,ht,et⟩ := mem_image.mp ht
    obtain ⟨hs,hcs⟩ := mem_powersetCard.mp hs
    obtain ⟨ht,hct⟩ := mem_powersetCard.mp ht
    let j := #(S \ T)
    have htj : #(T \ S) = j := by
      have hl := card_sdiff_add_card_inter S T
      have hr := card_sdiff_add_card_inter T S
      rw [inter_comm] at hr
      unfold j; omega
    have hc : j + #(S ∩ T) = 3 := (card_sdiff_add_card_inter S T).trans hcs
    have hj : 0 < j := by
      by_contra! h
      have hst : S ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero h))
      have hsame := eq_of_subset_of_card_le hst (by omega)
      rw [hsame] at es
      have hh : 2*p.1=2*p.2 := add_right_cancel (es.trans et.symm)
      have hu : IsUnit (2:ZMod N) := by
        exact (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
      exact hne (hu.mul_left_cancel hh)
    have hsum : 2*p.1 + (∑ x ∈ S \ T, x) = 2*p.2 + ∑ x ∈ T \ S, x := by
      apply add_right_cancel (b := ∑ x ∈ S ∩ T, x)
      have sl := sum_sdiff (f := id) (inter_subset_left (s₁ := S) (s₂ := T))
      have sr := sum_sdiff (f := id) (inter_subset_right (s₁ := S) (s₂ := T))
      rw [show S \ (S ∩ T) = S \ T by ext; simp] at sl
      rw [show T \ (S ∩ T) = T \ S by ext; simp] at sr
      simp only [id_eq] at sl sr
      rw [add_assoc,sl,add_assoc,sr,es,et]
    have pair : (S \ T,T \ S) ∈ D j := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨sdiff_subset.trans hs,rfl⟩,mem_powersetCard.mpr ⟨sdiff_subset.trans ht,htj⟩⟩,?_,hsum⟩
      exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
    have common : S ∩ T ∈ (rest (S \ T,T \ S)).powersetCard (3-j) := by
      refine mem_powersetCard.mpr ⟨?_,by omega⟩
      intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hs h1,by simp [h1,h2]⟩
    have hit : z ∈ raw j := by
      refine mem_image.mpr ⟨⟨(S \ T,T \ S),S ∩ T⟩,mem_sigma.mpr ⟨pair,common⟩,?_⟩
      change 2*p.1 + (∑ x ∈ (S \ T) ∪ (S ∩ T), x) = z
      rw [show (S \ T) ∪ (S ∩ T) = S by ext; simp; tauto]
      exact es
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with h|h|h
    · rw [h] at hit; exact mem_union_left _ (mem_union_left _ hit)
    · rw [h] at hit; exact mem_union_left _ (mem_union_right _ hit)
    · rw [h] at hit; exact mem_union_right _ hit
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have h1 := bound 1
  have h2 := bound 2
  have h3 := bound 3
  norm_num [Nat.choose] at h1 h2 h3
  have := card_union_le (raw 1) (raw 2)
  omega

/-- A restriction useful for the two residual counts: two disjoint-sided
representations of the same difference are either identical or cross.
This holds even if their sizes differ. -/
lemma cross_pair (hv : IsValidMod A) {S T U V : Finset (ZMod N)}
    (hs : S ⊆ A) (ht : T ⊆ A) (hu : U ⊆ A) (hw : V ⊆ A)
    (hst : Disjoint S T) (huv : Disjoint U V) (h1 : #S = #T) (h2 : #U = #V)
    (h : (∑ x ∈ S, x) - ∑ x ∈ T, x = (∑ x ∈ U, x) - ∑ x ∈ V, x)
    (hn : Disjoint S V) : S = U ∧ T = V := by
  have eq : T.val + U.val = (S ∪ V).val := by
    refine multiset_eq_of_valid hv _ ?_ _ (union_subset hs hw) ?_ ?_
    · intro x hx
      exact (Multiset.mem_add.mp hx).elim (fun h => ht h) (fun h => hu h)
    · rw [Multiset.card_add,card_val,card_val,card_union_of_disjoint hn,h1,h2,add_comm]
    · rw [Multiset.sum_add,finset_val_sum,finset_val_sum,sum_union hn]
      linear_combination -h
  have he (x : ZMod N) : x ∈ T ∨ x ∈ U ↔ x ∈ S ∨ x ∈ V := by
    simpa using congrArg (fun P : Multiset (ZMod N) => x ∈ P) eq
  have sub : S ⊆ U := by
    intro x hx
    exact ((he x).mpr (Or.inl hx)).resolve_left (disjoint_left.mp hst hx)
  have sub' : T ⊆ V := by
    intro x hx
    exact ((he x).mp (Or.inl hx)).resolve_left (disjoint_left.mp hst.symm hx)
  refine ⟨le_antisymm sub ?_,le_antisymm sub' ?_⟩
  · intro x hx
    exact ((he x).mp (Or.inr hx)).resolve_right (disjoint_left.mp huv hx)
  · intro x hx
    exact ((he x).mpr (Or.inr hx)).resolve_right (disjoint_left.mp huv.symm hx)

/-- Many singleton differences force one common affine doubling shift. -/
def H1 : Prop := ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 10 → IsValidMod A →
    72 < ∑ p ∈ A.offDiag,
      #(((A.powersetCard 1) ×ˢ (A.powersetCard 1)).filter fun w => Disjoint w.1 w.2 ∧
        2*p.1 + (∑ x ∈ w.1, x) = 2*p.2 + ∑ x ∈ w.2, x) →
    ∃ t : ZMod N, ∀ x ∈ A, ∃ y ∈ A, y+y=x+t

/-- The combined weight of disjoint pairs and disjoint triples. -/
def H2 : Prop := ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 10 → IsValidMod A →
    let D (j : ℕ) := ∑ p ∈ A.offDiag,
      #(((A.powersetCard j) ×ˢ (A.powersetCard j)).filter fun w => Disjoint w.1 w.2 ∧
        2*p.1 + (∑ x ∈ w.1, x) = 2*p.2 + ∑ x ∈ w.2, x)
    6*D 2 + D 3 ≤ 564

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1.H2 := by
  intro inverse budget N hodd A ha hv high
  let D (j : ℕ) (p : ZMod N × ZMod N) := #(((A.powersetCard j) ×ˢ (A.powersetCard j)).filter
    fun w => Disjoint w.1 w.2 ∧ 2*p.1+(∑ x ∈ w.1, x) = 2*p.2+∑ x ∈ w.2, x)
  have cap : 6*(∑ p ∈ A.offDiag, D 2 p) + (∑ p ∈ A.offDiag, D 3 p) ≤ 564 :=
    budget N hodd A ha hv
  have many : 2580 < ∑ p ∈ A.offDiag, (28*D 1 p + 6*D 2 p + D 3 p) :=
    high.trans_le (sum_le_sum fun p hp => intersection_bound hodd ha p (mem_offDiag.mp hp).2.2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at many
  have large : 72 < ∑ p ∈ A.offDiag, D 1 p := by omega
  obtain ⟨t,ht⟩ := inverse N hodd A ha hv large
  exact affine_five hv ha t ht

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1_H2_R1
