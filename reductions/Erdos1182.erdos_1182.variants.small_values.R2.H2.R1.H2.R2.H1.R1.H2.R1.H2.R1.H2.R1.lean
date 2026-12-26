import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Separate cores with weights at most two into the two prescribed core sizes
and the larger sizes. If a fiber has at least three vertices, these vertices
have identical neighborhoods. Their common neighborhood is independent and
has size three through seven. Relabel into the triple, its neighborhood and
the remaining vertices. The last part has independence at most four, and
maximality forces each neighbor of the triple to have an independent
dominating support in this last part. The third hypothesis is a separate
finite problem on this block structure. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 13 ≤ n → n ≤ 14 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  ∃ q∈([0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  ∀ n : ℕ, 15 ≤ n → n ≤ 18 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  False

def H3 : Prop :=
  ∀ (d:Nat),3≤d→d≤7→
  let V := Fin 3 ⊕ (Fin d ⊕ Fin (15-d))
  ∀ Q : SimpleGraph V,
  Maximal (fun D:SimpleGraph V=>D.CliqueFree 3) Q →
  (∀ A:Finset V,Q.IsIndepSet (A:Set V)→A.card≤7) →
  (∀ i j:Fin 3,¬Q.Adj (Sum.inl i) (Sum.inl j)) →
  (∀ i:Fin 3,∀ j:Fin d,Q.Adj (Sum.inl i) (Sum.inr (Sum.inl j))) →
  (∀ i:Fin 3,∀ j:Fin (15-d),¬Q.Adj (Sum.inl i) (Sum.inr (Sum.inr j))) →
  (∀ i j:Fin d,¬Q.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))) →
  (∀ A:Finset (Fin (15-d)),
    (∀ i∈A,∀ j∈A,¬Q.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)))→A.card≤4) →
  (∀ i:Fin d,∀ x:Fin (15-d),¬Q.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr x)) →
    ∃ y:Fin (15-d),Q.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr y)) ∧
      Q.Adj (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inr y))) →
  ∃ e:Fin 10↪V,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (e i) (e j)


theorem packed_maximal_common :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := by
  have maximal_common (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y):∃ z,P.Adj x z ∧ P.Adj y z:=by
    classical
    obtain ⟨s,hx,hy,hX,hY⟩:=P.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
    have hs:s.card=1:=by
      have h:=hX.card_eq
      rw [card_insert_of_notMem hx] at h
      omega
    obtain ⟨z,hz⟩:=card_pos.mp (show 0<s.card by omega)
    refine ⟨z,hX.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz)),hY.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hy (he.symm ▸ hz))⟩
  exact @maximal_common

theorem packed_countAdj_cross :
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := by
  intro countAdj
  have countAdj_cross (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)):
      (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v:=by
    classical
    calc
      _ = ∑ u∈A,∑ v∈B,if P.Adj u v then (1:Nat) else 0:=by
        apply Finset.sum_congr rfl
        intro u hu
        simp [countAdj,Finset.sum_boole]
      _ = ∑ v∈B,∑ u∈A,if P.Adj u v then (1:Nat) else 0:=Finset.sum_comm
      _ = _:=by
        apply Finset.sum_congr rfl
        intro v hv
        calc
          _=∑ u∈A,if P.Adj v u then (1:Nat) else 0:=by
            apply Finset.sum_congr rfl;intro u hu
            by_cases h:P.Adj u v
            · simp [h,h.symm]
            · have h':¬P.Adj v u:=fun ha=>h ha.symm
              simp [h,h']
          _=_:=by simp [countAdj,Finset.sum_boole]
  exact @countAdj_cross

theorem seven_degree_bounds (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (v:Fin 18):3≤P.degree v∧P.degree v≤7:=by
  classical
  have hU (v:Fin 18):P.degree v≤7:=by
    have hI:P.IsIndepSet (P.neighborFinset v:Set (Fin 18)):=by
      simpa only [coe_neighborFinset] using P.isIndepSet_neighborSet_of_triangleFree hm.1 v
    simpa only [card_neighborFinset_eq_degree] using hα _ hI
  let S:=P.neighborFinset v
  let X:=univ\insert v S
  have hvS:v∉S:=by simp [S]
  have hSc:S.card=P.degree v:=card_neighborFinset_eq_degree P v
  have hX:X.card=17-S.card:=by
    unfold X;rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hvS,card_univ];simp
  have hpos (x:Fin 18) (hx:x∈X):1≤(S.filter (P.Adj x)).card:=by
    have H:x∉insert v S:=(mem_sdiff.mp hx).2
    have H':x≠v∧¬P.Adj v x:=by simpa [mem_insert,S,mem_neighborFinset] using H
    obtain ⟨w,hvw,hxw⟩:=packed_maximal_common P hm H'.1.symm H'.2
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨(P.mem_neighborFinset _ _).mpr hvw,hxw⟩⟩
  have hsum:X.card≤∑ x∈X,(S.filter (P.Adj x)).card:=by
    calc
      _=∑ x∈X,(1:Nat):=by simp
      _≤_:=sum_le_sum hpos
  have hbudget:(∑ x∈X,(S.filter (P.Adj x)).card)≤6*S.card:=by
    rw [packed_countAdj_cross P X S]
    calc
      _≤∑ w∈S,(6:Nat):=?_
      _=_:=by simp [Nat.mul_comm]
    apply sum_le_sum
    intro w hw
    have hv:P.Adj w v:=((P.mem_neighborFinset _ _).mp hw).symm
    have hs:insert v (X.filter (P.Adj w))⊆P.neighborFinset w:=by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact (P.mem_neighborFinset _ _).mpr hv
      · exact (P.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    have hvX:v∉X.filter (P.Adj w):=fun h=>(mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
    have H:=card_le_card hs
    rw [card_insert_of_notMem hvX,card_neighborFinset_eq_degree] at H
    have h7:=hU w
    change (X.filter (P.Adj w)).card≤6
    omega
  exact ⟨by omega,hU v⟩

set_option maxHeartbeats 3000000 in
theorem sevenTripleTransport (hlocal:H3)
    (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (T:Finset (Fin 18)) (hT:T.card=3)
    (hrow:∀ x∈T,∀ y∈T,∀ z,P.Adj x z↔P.Adj y z):
    ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (e i) (e j):=by
  classical
  obtain ⟨u,hu⟩:=card_pos.mp (show 0<T.card by omega)
  let N:=P.neighborFinset u
  let d:=N.card
  let X:=univ\(T∪N)
  have hd:3≤d∧d≤7:=by simpa [d,N,card_neighborFinset_eq_degree] using seven_degree_bounds P hm hα u
  have hTN:Disjoint T N:=by
    apply Finset.disjoint_left.mpr
    intro x hx hxN
    have hux:P.Adj u x:=(P.mem_neighborFinset _ _).mp hxN
    exact P.irrefl ((hrow u hu x hx x).mp hux)
  have hX:X.card=15-d:=by
    rw [show X=univ\(T∪N) from rfl,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hTN,hT,card_univ]
    change 18-(3+d)=15-d
    omega
  let t:Fin 3≃T:=Fintype.equivOfCardEq (by simp [hT])
  let s:Fin d≃N:=Fintype.equivOfCardEq (by simp [d])
  let x:Fin (15-d)≃X:=Fintype.equivOfCardEq (by simp [hX])
  let V:=Fin 3⊕(Fin d⊕Fin (15-d))
  let E0:V→Fin 18:=Sum.elim (fun i=>(t i).val) (Sum.elim (fun i=>(s i).val) (fun i=>(x i).val))
  have hxT (i:Fin (15-d)): (x i).val∉T:=fun h=>(mem_sdiff.mp (x i).property).2 (mem_union_left _ h)
  have hxN (i:Fin (15-d)): (x i).val∉N:=fun h=>(mem_sdiff.mp (x i).property).2 (mem_union_right _ h)
  have hEi:Function.Injective E0:=by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (t.injective (Subtype.ext hab))
    · rcases b with b|b
      · change (t a).val=(s b).val at hab
        exact (Finset.disjoint_left.mp hTN (t a).property (hab.symm ▸ (s b).property)).elim
      · change (t a).val=(x b).val at hab
        exact (hxT b (hab ▸ (t a).property)).elim
    · rcases a with a|a
      · change (s a).val=(t b).val at hab
        exact (Finset.disjoint_left.mp hTN (t b).property (hab ▸ (s a).property)).elim
      · change (x a).val=(t b).val at hab
        exact (hxT a (hab.symm ▸ (t b).property)).elim
    · rcases a with a|a <;> rcases b with b|b
      · exact congrArg (Sum.inr∘Sum.inl) (s.injective (Subtype.ext hab))
      · change (s a).val=(x b).val at hab
        exact (hxN b (hab ▸ (s a).property)).elim
      · change (x a).val=(s b).val at hab
        exact (hxN a (hab.symm ▸ (s b).property)).elim
      · exact congrArg (Sum.inr∘Sum.inr) (x.injective (Subtype.ext hab))
  have hEs:Function.Surjective E0:=by
    intro v
    by_cases hT':v∈T
    · exact ⟨Sum.inl (t.symm ⟨v,hT'⟩),by simp [E0]⟩
    by_cases hN':v∈N
    · exact ⟨Sum.inr (Sum.inl (s.symm ⟨v,hN'⟩)),by simp [E0]⟩
    have hX':v∈X:=mem_sdiff.mpr ⟨mem_univ _,by simp [hT',hN']⟩
    exact ⟨Sum.inr (Sum.inr (x.symm ⟨v,hX'⟩)),by simp [E0]⟩
  let E:V≃Fin 18:=Equiv.ofBijective E0 ⟨hEi,hEs⟩
  let Q:=P.comap E.toEmbedding
  have hQt:Q.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=P) E.toEmbedding).isContained hm.1
  have hQcommon (i j:V) (hne:i≠j) (hn:¬Q.Adj i j):∃ z,Q.Adj i z∧Q.Adj j z:=by
    obtain ⟨z,hz,hz'⟩:=packed_maximal_common P hm (E.injective.ne hne) hn
    refine ⟨E.symm z,?_,?_⟩
    all_goals change P.Adj _ (E (E.symm z));simpa
  have hQmax:Maximal (fun D:SimpleGraph V=>D.CliqueFree 3) Q:=by
    refine ⟨hQt,?_⟩
    intro D hD hle i j hij
    by_contra hn
    obtain ⟨z,hiz,hjz⟩:=hQcommon i j hij.ne hn
    exact D.isIndepSet_neighborSet_of_triangleFree hD z (hle hiz).symm (hle hjz).symm hij.ne hij
  have hQα (A:Finset V) (hA:Q.IsIndepSet (A:Set V)):A.card≤7:=by
    have hI:P.IsIndepSet (A.map E.toEmbedding:Set (Fin 18)):=by
      intro a ha b hb hne had
      obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hb
      exact hA hi hj (fun h=>hne (congrArg E h)) had
    simpa using hα _ hI
  have hTT (i j:Fin 3):¬Q.Adj (Sum.inl i) (Sum.inl j):=by
    intro had
    have h:P.Adj (t i).val (t j).val:=had
    exact P.irrefl ((hrow _ (t i).property _ (t j).property _).mp h)
  have hTN' (i:Fin 3) (j:Fin d):Q.Adj (Sum.inl i) (Sum.inr (Sum.inl j)):=by
    change P.Adj (t i).val (s j).val
    exact (hrow u hu _ (t i).property _).mp ((P.mem_neighborFinset _ _).mp (s j).property)
  have hTX (i:Fin 3) (j:Fin (15-d)):¬Q.Adj (Sum.inl i) (Sum.inr (Sum.inr j)):=by
    intro had
    have h:P.Adj (t i).val (x j).val:=had
    exact hxN j ((P.mem_neighborFinset _ _).mpr ((hrow u hu _ (t i).property _).mpr h))
  have hNN (i j:Fin d):¬Q.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)):=by
    intro had
    change P.Adj (s i).val (s j).val at had
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 u ((P.mem_neighborFinset _ _).mp (s i).property) ((P.mem_neighborFinset _ _).mp (s j).property) had.ne had
  have hXα (A:Finset (Fin (15-d)))
      (hA:∀ i∈A,∀ j∈A,¬Q.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))):A.card≤4:=by
    let a:Fin 3↪V:=⟨Sum.inl,Sum.inl_injective⟩
    let b:Fin (15-d)↪V:=⟨Sum.inr∘Sum.inr,Sum.inr_injective.comp Sum.inr_injective⟩
    let B:Finset V:=(univ:Finset (Fin 3)).map a
    let C:Finset V:=A.map b
    have hdis:Disjoint B C:=by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i,_,rfl⟩:=mem_map.mp hz
      obtain ⟨j,_,he⟩:=mem_map.mp hz'
      change Sum.inr (Sum.inr j)=(Sum.inl i:V) at he
      cases he
    have hI:Q.IsIndepSet ((B∪C:Finset V):Set V):=by
      intro i hi j hj hne had
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · obtain ⟨u,_,rfl⟩:=mem_map.mp hi
        obtain ⟨v,_,rfl⟩:=mem_map.mp hj
        exact hTT u v had
      · obtain ⟨u,_,rfl⟩:=mem_map.mp hi
        obtain ⟨v,_,rfl⟩:=mem_map.mp hj
        exact hTX u v had
      · obtain ⟨u,_,rfl⟩:=mem_map.mp hi
        obtain ⟨v,_,rfl⟩:=mem_map.mp hj
        exact hTX v u had.symm
      · obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
        obtain ⟨v,hv,rfl⟩:=mem_map.mp hj
        exact hA u hu v hv had
    have H:=hQα _ hI
    rw [card_union_of_disjoint hdis,show B=univ.map a from rfl,show C=A.map b from rfl,card_map,card_map,card_univ,Fintype.card_fin] at H
    omega
  have hNX (i:Fin d) (j:Fin (15-d)) (hn:¬Q.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))):
      ∃ y:Fin (15-d),Q.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr y))∧Q.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr y)):=by
    have hne:(Sum.inr (Sum.inl i):V)≠Sum.inr (Sum.inr j):=by simp
    obtain ⟨z,hiz,hjz⟩:=hQcommon _ _ hne hn
    rcases z with z|z
    · exact (hTX z j hjz.symm).elim
    rcases z with z|z
    · exact (hNN i z hiz).elim
    exact ⟨z,hiz,hjz⟩
  obtain ⟨e,he⟩:=hlocal d hd.1 hd.2 Q hQmax hQα hTT hTN' hTX hNN hXα hNX
  exact ⟨e.trans E.toEmbedding,he⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 n hlo hhi Q hQ htf f hsurj hfib hα h7 P hm hn hPα hP7
  by_cases hf2:∀ z,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2
  · by_cases h:n≤14
    · exact h1 n hlo h Q hQ htf f hsurj hf2 hα h7 hm hn hPα hP7
    · exact (h2 n (by omega) hhi Q hQ htf f hsurj hf2 hα h7 hm hn hPα hP7).elim
  · push_neg at hf2
    obtain ⟨z,hz⟩:=hf2
    obtain ⟨T,hsub,hT⟩:=exists_subset_card_eq (show 3≤((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card by omega)
    have hrow (x:Fin 18) (hx:x∈T) (y:Fin 18) (hy:y∈T) (u:Fin 18):P.Adj x u↔P.Adj y u:=by
      have hx':f x=z:=(mem_filter.mp (hsub hx)).2
      have hy':f y=z:=(mem_filter.mp (hsub hy)).2
      change Q.Adj (f x) (f u)↔Q.Adj (f y) (f u)
      rw [hx',hy']
    exact (hn (sevenTripleTransport h3 P hm hPα T hT hrow)).elim
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
