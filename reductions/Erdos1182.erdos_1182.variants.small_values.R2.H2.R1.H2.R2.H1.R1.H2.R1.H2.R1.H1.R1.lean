import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! The smaller weighted twin-free core can be treated by a completely finite
subproblem: normalize positive weights one through three, whose sum is 18,
to a sorted list. For sizes six through nine only twelve lists can occur.
The finite hypothesis asks for an embedding for one labeled blow-up per
weighted core, rather than all surjections. Equal fiber sizes transport
that embedding to any blow-up. The remaining core sizes ten and eleven
contain the two prescribed isomorphism types; size twelve is isolated as
a separate exclusion problem. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 10 ≤ n → n ≤ 11 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  ∃ q∈([0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 12 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) →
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
  ∀ W : List ℕ, W∈([[3,3,3,3,3,3],[3,3,3,3,2,2,2],[3,3,3,3,3,2,1],[3,3,2,2,2,2,2,2],[3,3,3,2,2,2,2,1],[3,3,3,3,2,2,1,1],[3,3,3,3,3,1,1,1],[2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,1],[3,3,2,2,2,2,2,1,1],[3,3,3,2,2,2,1,1,1],[3,3,3,3,2,1,1,1,1]]:List (List ℕ)) →
  ∀ Q : SimpleGraph (Fin W.length),
  Maximal (fun D : SimpleGraph (Fin W.length) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  (∀ A : Finset (Fin W.length), Q.IsIndepSet (A:Set (Fin W.length)) →
    (∑ i∈A,W[i.val]?.getD 0)≤7) →
  ∃ b : Fin 18 → Fin W.length,
    (∀ i,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=W[i.val]?.getD 0) ∧
    (∃ e : Fin 10 ↪ Fin 18, ∀ i j,i<j →
      (618970019714747783169716278:ℕ).testBit (i.val*10+j.val)=false →
      ¬(Q.comap b).Adj (e i) (e j))

theorem weight_counts {n:Nat} (w:Fin n→Nat) (hw:∀ i,1≤w i ∧ w i≤3) :
    let c (k:Nat):Nat:=((univ:Finset (Fin n)).filter fun i=>w i=k).card
    c 1 + c 2 + c 3 = n ∧ c 1 + 2*c 2 + 3*c 3 = ∑ i:Fin n,w i:=by
  classical
  intro c
  let T:Finset Nat:={1,2,3}
  have hT:∀ i∈(univ:Finset (Fin n)),w i∈T:=by
    intro i _
    have H:=hw i
    simp [T]
    omega
  have h1:=card_eq_sum_card_fiberwise (f:=w) (s:=(univ:Finset (Fin n))) (t:=T) hT
  have h2:=sum_fiberwise_of_maps_to' (s:=(univ:Finset (Fin n))) (t:=T) hT id
  have h2':(∑ k∈T,c k*k)=∑ i:Fin n,w i:=by
    simpa [c,Nat.mul_comm] using h2
  constructor
  · simpa [T,c,Nat.add_assoc] using h1.symm
  · simpa [T,Nat.add_assoc,Nat.mul_comm] using h2'

theorem weight_match {n:Nat} (w:Fin n→Nat) (W:List Nat)
    (hw:∀ i,1≤w i∧w i≤3)
    (hW:∀ i:Fin W.length,1≤W[i.val]?.getD 0∧W[i.val]?.getD 0≤3)
    (h:∀ k:Nat,1≤k→k≤3→
      ((univ:Finset (Fin n)).filter fun i=>w i=k).card=
      ((univ:Finset (Fin W.length)).filter fun i=>W[i.val]?.getD 0=k).card):
    ∃ e:Fin n≃Fin W.length,∀ i,w i=W[(e i).val]?.getD 0:=by
  classical
  have hh (k:Nat):
      ((univ:Finset (Fin n)).filter fun i=>w i=k).card=
      ((univ:Finset (Fin W.length)).filter fun i=>W[i.val]?.getD 0=k).card:=by
    by_cases hk:1≤k∧k≤3
    · exact h k hk.1 hk.2
    · have h0:((univ:Finset (Fin n)).filter fun i=>w i=k)=∅:=by
        ext i
        simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        intro he
        exact hk (he ▸ hw i)
      have h1:((univ:Finset (Fin W.length)).filter fun i=>W[i.val]?.getD 0=k)=∅:=by
        ext i
        simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        intro he
        exact hk (he ▸ hW i)
      simp only [h0,h1,card_empty]
  let E (k:Nat):{i:Fin n // w i=k}≃{i:Fin W.length // W[i.val]?.getD 0=k}:=Fintype.equivOfCardEq (by
    simpa [Fintype.card_subtype] using hh k)
  exact ⟨Equiv.ofFiberEquiv E,fun i=>(Equiv.ofFiberEquiv_map E i).symm⟩

set_option maxHeartbeats 3000000 in
theorem small_count_cases (n a b c:Nat) (hlo:6≤n) (hhi:n≤9)
    (h1:a+b+c=n) (h2:a+2*b+3*c=18):
    (n=6∧a=0∧b=0∧c=6) ∨
      (n=7∧a=0∧b=3∧c=4) ∨
      (n=7∧a=1∧b=1∧c=5) ∨
      (n=8∧a=0∧b=6∧c=2) ∨
      (n=8∧a=1∧b=4∧c=3) ∨
      (n=8∧a=2∧b=2∧c=4) ∨
      (n=8∧a=3∧b=0∧c=5) ∨
      (n=9∧a=0∧b=9∧c=0) ∨
      (n=9∧a=1∧b=7∧c=1) ∨
      (n=9∧a=2∧b=5∧c=2) ∨
      (n=9∧a=3∧b=3∧c=3) ∨
      (n=9∧a=4∧b=1∧c=4):=by
  have hc:c≤6:=by omega
  interval_cases n <;> interval_cases c <;> norm_num at * <;> omega

set_option maxHeartbeats 3000000 in
theorem normalize_small (n:Nat) (hlo:6≤n) (hhi:n≤9)
    (w:Fin n→Nat) (hw:∀ i,1≤w i∧w i≤3)
    (hsum:∑ i:Fin n,w i=18):
    ∃ W∈([[3,3,3,3,3,3],[3,3,3,3,2,2,2],[3,3,3,3,3,2,1],[3,3,2,2,2,2,2,2],[3,3,3,2,2,2,2,1],[3,3,3,3,2,2,1,1],[3,3,3,3,3,1,1,1],[2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,1],[3,3,2,2,2,2,2,1,1],[3,3,3,2,2,2,1,1,1],[3,3,3,3,2,1,1,1,1]]:List (List ℕ)),∃ e:Fin n≃Fin W.length,∀ i,w i=W[(e i).val]?.getD 0:=by
  classical
  let c (k:Nat):Nat:=((univ:Finset (Fin n)).filter fun i=>w i=k).card
  obtain ⟨h1,h2⟩:=weight_counts w hw
  change c 1+c 2+c 3=n at h1
  change c 1+2*c 2+3*c 3=∑ i:Fin n,w i at h2
  rw [hsum] at h2
  have H:=small_count_cases n (c 1) (c 2) (c 3) hlo hhi h1 h2
  rcases H with ⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩|⟨hn,h11,h12,h13⟩
  · refine ⟨[3,3,3,3,3,3],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,3,2,2,2],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,3,3,2,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,2,2,2,2,2,2],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,2,2,2,2,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,3,2,2,1,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,3,3,1,1,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[2,2,2,2,2,2,2,2,2],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,2,2,2,2,2,2,2,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,2,2,2,2,2,1,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,2,2,2,1,1,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide
  · refine ⟨[3,3,3,3,2,1,1,1,1],by decide,weight_match w _ hw (by decide) ?_⟩
    intro k hk1 hk2
    have hk:k=1∨k=2∨k=3:=by omega
    rcases hk with rfl|rfl|rfl
    · change c 1=_
      rw [h11];decide
    · change c 2=_
      rw [h12];decide
    · change c 3=_
      rw [h13];decide

theorem finite_small_embed (n:Nat) (W:List Nat) (h3:H3)
    (hW:W∈([[3,3,3,3,3,3],[3,3,3,3,2,2,2],[3,3,3,3,3,2,1],[3,3,2,2,2,2,2,2],[3,3,3,2,2,2,2,1],[3,3,3,3,2,2,1,1],[3,3,3,3,3,1,1,1],[2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,1],[3,3,2,2,2,2,2,1,1],[3,3,3,2,2,2,1,1,1],[3,3,3,3,2,1,1,1,1]]:List (List ℕ)))
    (Q:SimpleGraph (Fin n)) (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
    (htwin:∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)
    (f:Fin 18→Fin n)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→
      (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7)
    (E:Fin n≃Fin W.length)
    (hE:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=W[(E i).val]?.getD 0):
    ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
  classical
  let V:=Q.comap E.symm.toEmbedding
  let g:Fin 18→Fin W.length:=E∘f
  have hVt:V.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) E.symm.toEmbedding).isContained hm.1
  have hVm:Maximal (fun D:SimpleGraph (Fin W.length)=>D.CliqueFree 3) V:=by
    refine ⟨hVt,?_⟩
    intro D hD hle i j hij
    by_contra hn
    have hne:E.symm i≠E.symm j:=E.symm.injective.ne hij.ne
    obtain ⟨S,hi,hj,hI,hJ⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
    have hS:S.card=1:=by have H:=hI.card_eq;rw [card_insert_of_notMem hi] at H;omega
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
    have hix:Q.Adj (E.symm i) x:=hI.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hi (he.symm ▸ hx))
    have hjx:Q.Adj (E.symm j) x:=hJ.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hj (he.symm ▸ hx))
    have hi':V.Adj i (E x):=by change Q.Adj (E.symm i) (E.symm (E x));simpa
    have hj':V.Adj j (E x):=by change Q.Adj (E.symm j) (E.symm (E x));simpa
    exact D.isIndepSet_neighborSet_of_triangleFree hD (E x) (hle hi').symm (hle hj').symm hij.ne hij
  have hVtw (i j:Fin W.length) (h:∀ k,V.Adj i k↔V.Adj j k):i=j:=by
    apply E.symm.injective
    apply htwin
    intro k
    have H:=h (E k)
    change Q.Adj (E.symm i) (E.symm (E k))↔Q.Adj (E.symm j) (E.symm (E k)) at H
    simpa using H
  have hf' (i:Fin W.length):
      ((univ:Finset (Fin 18)).filter (fun x=>g x=i)).card=
      ((univ:Finset (Fin 18)).filter (fun x=>f x=E.symm i)).card:=by
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,g,Function.comp_apply]
    exact E.apply_eq_iff_eq_symm_apply
  have hg (i:Fin W.length):
      ((univ:Finset (Fin 18)).filter (fun x=>g x=i)).card=W[i.val]?.getD 0:=by
    rw [hf',hE,E.apply_symm_apply]
  have hVα (A:Finset (Fin W.length)) (hA:V.IsIndepSet (A:Set (Fin W.length))):
      (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>g x=i)).card)≤7:=by
    have hI:Q.IsIndepSet (A.map E.symm.toEmbedding:Set (Fin n)):=by
      intro i hi j hj hne had
      obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
      obtain ⟨v,hv,rfl⟩:=mem_map.mp hj
      exact hA hu hv (fun he=>hne (congrArg E.symm he)) had
    simpa only [sum_map,Equiv.toEmbedding_apply,hf'] using hα _ hI
  have hVαw (A:Finset (Fin W.length)) (hA:V.IsIndepSet (A:Set (Fin W.length))):
      (∑ i∈A,W[i.val]?.getD 0)≤7:=by simpa only [hg] using hVα A hA
  obtain ⟨b,hb,u,hu⟩:=h3 W hW V hVm hVtw hVαw
  let F0 (i:Fin W.length):{x:Fin 18 // b x=i}≃{x:Fin 18 // g x=i}:=Fintype.equivOfCardEq (by
    simpa [Fintype.card_subtype,hb,hg])
  let F:=Equiv.ofFiberEquiv F0
  have hF (x:Fin 18):g (F x)=b x:=Equiv.ofFiberEquiv_map F0 x
  refine ⟨⟨F∘u,F.injective.comp u.injective⟩,?_⟩
  intro i j hij hbit had
  apply hu i j hij hbit
  change V.Adj (b (u i)) (b (u j))
  rw [←hF,←hF]
  change Q.Adj (E.symm (E (f (F (u i))))) (E.symm (E (f (F (u j)))))
  simpa using had

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 n hlo hhi Q hQ htf f hsurj hfib hα h7 P hm hn hPα hP7
  have h10:10≤n:=by
    by_contra! h
    let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
    have hw (i:Fin n):1≤w i∧w i≤3:=by
      obtain ⟨x,hx⟩:=hsurj i
      exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hfib i⟩
    have hh:(∑ i:Fin n,w i)=18:=by
      simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
    obtain ⟨W,hW,E,hE⟩:=normalize_small n hlo (by omega) w hw hh
    exact hn (finite_small_embed n W h3 hW Q hQ htf f hα E hE)
  by_cases h:n≤11
  · exact h1 n h10 h Q hQ htf f hsurj hfib hα h7 hm hn hPα hP7
  · exact (h2 n (by omega) hhi Q hQ htf f hsurj hfib hα h7 hm hn hPα hP7).elim
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
