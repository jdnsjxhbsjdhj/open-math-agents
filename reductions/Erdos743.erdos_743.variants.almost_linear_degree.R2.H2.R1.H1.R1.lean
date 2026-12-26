import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1

-- Credit: @bigdegenenergy

/-!
Decompose the bare-path chest preparation hypothesis `R2.H2.R1.H1`
(Stages A through F of Theorem 10 of Allen, Böttcher, Clemens, Hladký, Piguet and Taraz,
arXiv:2106.11720v3) into four orthogonal stages:
1. `H1`: Stage A undirected almost-perfect core packing into `K_n` excising `m₀` ten-vertex
   bare-path interiors from each tree in `J 0 ∪ J 1 ∪ J 2` and two non-adjacent leaves from
   each tree in `K`, leaving an `hA`-typical leftover graph `H` and uncovered sets `A k`.
2. `H2`: Weighted random orientation concentration on an undirected graph `H`
   (finite-space Hoeffding bound for weighted in-degrees, weighted common in-neighborhoods,
   and common out-neighborhoods in test sets).
3. `H3`: Deterministic parity correction (Stage B) assigning the `2 * |K|` leaves of `K`
   along an asymmetric orientation `D` to realize any even-cardinality parity set `O` with
   distinct edges, distinct leaves per tree, and bounded destination load.
4. `H4`: Pure graph-theoretic bare-path absorption and six-color chest formation (Stages C-F)
   on a parity-matched `hA`-typical leftover graph `R`, independent of the guest trees.

`main` proves the full Stage B orientation-to-parity wiring, `hA`-typicality stability under
bounded-degree edge deletion, and deterministic partial-core surgery assembling the final
embedding `(C, f, L, U, a, b, sl)`.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1

open Filter Finset SimpleGraph Real Function
open Set (InjOn range)
open scoped Classical

/-- Stage A: undirected almost-perfect core packing with three bare-path reserves `J 0, J 1, J 2`
and parity leaf reserve `K`. -/
def H1 : Prop :=
  ∃μ:ℝ,0<μ∧μ≤1∧∀q>(0:ℝ),∃p∈Set.Ioo 0 q,∀(hA:ℕ)(ε:ℝ),0<ε→∃c>(0:ℝ),∀ᶠ n:ℕ in atTop,
  let S:=Set.Icc 2 n;let V:=Fin n;∀(T:∀k,SimpleGraph (Fin k))(J:Fin 3→Finset ℕ)(K:Finset ℕ),
  let J0:=J 0∪J 1∪J 2;∀(bp:∀k:J0,Fin (n/1000)×Fin 12→Fin k)(L P:∀k:K,Fin 2→Fin k),
  (∀k∈S,(T k).IsTree∧((T k).maxDegree:ℝ)≤c*n/log n)→(∀i j,i≠j→Disjoint (J i) (J j))→
  (∀i,J i⊆Icc ((n+3)/4) (n/2)∧#(J i)=n/3000∧Disjoint (J i) K)→
  (∀k:J0,Injective (bp k)∧∀t(j:Fin 10),(T k).neighborFinset (bp k (t,j.succ.castSucc))={bp k (t,j.castSucc.castSucc),bp k (t,j.succ.succ)})→
  K⊆Icc 3 (3*n/4)→4*n≤3*(2*#K)→(∀k:K,L k 0≠L k 1∧P k 0≠L k 1∧∀b z,(T k).Adj (L k b) z↔z=P k b)→
  ∃(m₀:ℕ)(hm:m₀≤n/1000)(f:∀k,Fin k→V)(H:SimpleGraph V)(A:ℕ→Finset V)(Δ M:ℕ)(t:ℝ),
  let F {α}[Fintype α](Q:α→Prop):=#(univ.filter Q);let b(k:J0)(r:Fin m₀) j:=bp k (⟨r.1,by omega⟩,j);
  let C k:={x:Fin k|(∀h:k∈J0,∀r(j:Fin 10),x≠b ⟨k,h⟩ r ⟨j.1+1,by omega⟩)∧∀h:k∈K,∀s,x≠L ⟨k,h⟩ s};
  let E k x y:=∃a d,a∈C k∧d∈C k∧(T k).Adj a d∧f k a=x∧f k d=y;let pK(s:K×Fin 2):=f s.1 (P s.1 s.2);
  let u k r:=f k.1 (b k r 0);let v k r:=f k.1 (b k r 11);let eJ k x:=F (fun r=>u k r=x)+F (fun r=>v k r=x);
  let nr(x y:ℝ):=|x-y|+((max 2 hA:ℕ):ℝ)*(Δ+2*M+1:ℕ)≤ε*y;
  (∀k∈S,InjOn (f k) (C k))∧(∀k∈S,∀l∈S,k<l→∀x y,E k x y→¬E l x y)∧(∀k∈S,∀x y,H.Adj x y→¬E k x y)∧
  (∀k∈S,∀x∈C k,f k x∉A k)∧#H.edgeFinset=2*#K+11*#J0*m₀∧1≤Δ∧1≤M∧0≤t∧t≤(μ*p)^2*n/400∧
  ((n+n^2+#K^2*n^2:ℕ):ℝ)*2*exp (-2*t^2/((Δ:ℝ)^2*n))<1∧(∀x,F (fun s=>pK s=x)≤Δ)∧
  ((#K/M+2*Δ+2:ℕ):ℝ)+t≤(1-ε)*p^2*μ^2*n/4∧
  (∀X:Finset V,1≤#X→#X≤2→nr (F fun s=>∀x∈X,H.Adj (pK s) x∧x∈A s.1) ((p*μ)^#X*(2*#K)))∧
  (∀(X:Finset V)(Y:Finset ℕ),Y⊆J0∪K→#X+#Y≤ max 4 hA→nr (F fun z=>(∀x∈X,H.Adj x z)∧∀k∈Y,z∈A k) (p^#X*μ^#Y*n))∧
  (∀i(X:Finset V),#X≤hA→nr (F fun k:J i=>∀x∈X,x∈A k.1) (μ^#X*#(J i)))∧
  (∀i x(Y:Finset V),#Y≤hA→nr (∑k:J0,if k.1∈J i∧∀y∈Y,y∈A k.1 then eJ k x else 0:ℕ) (μ^#Y*(2*#(J i)*m₀:ℝ)/n))∧
  (∀x y,x≠y→(∑k:J0,(F fun r=>s(u k r,v k r)=s(x,y):ℝ))≤ε*p^2*n)

/-- Weighted random orientation concentration on an undirected graph `H`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (H : SimpleGraph (Fin n)) (W : ℝ)
    (w₁ : Fin n → Fin n → ℝ) (w₂ : Fin n → Fin n → Fin n → ℝ)
    (L : I → Finset (Fin n)) (t : ℝ),
    1 ≤ W → 0 ≤ t →
    (∀ v u, 0 ≤ w₁ v u ∧ w₁ v u ≤ W) →
    (∀ x y u, 0 ≤ w₂ x y u ∧ w₂ x y u ≤ W) →
    ((n + n ^ 2 + Fintype.card I * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v, v ∈ D u → u ∉ D v) ∧
      (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v) ∧
      (∀ v, |(∑ u ∈ H.neighborFinset v, if v ∈ D u then w₁ v u else 0) -
        (∑ u ∈ H.neighborFinset v, w₁ v u) / 2| < t) ∧
      (∀ x y, x ≠ y → |(∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then w₂ x y u else 0) -
        (∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y, w₂ x y u) / 4| < t) ∧
      (∀ i x y, x ≠ y → |((D x ∩ D y ∩ L i).card : ℝ) -
        ((H.neighborFinset x ∩ H.neighborFinset y ∩ L i).card : ℝ) / 4| < t)

/-- Deterministic parity correction assigning `2 * |ι|` leaves along an asymmetric orientation `D`
to match any even-cardinality target parity set `O` (Stage B). -/
def H3 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n))
    (par : ι × Fin 2 → Fin n)
    (A : ι → Finset (Fin n))
    (O : Finset (Fin n))
    (α : ℝ) (Δ M : ℕ),
    (∀ u v, v ∈ D u → u ∉ D v) →
    4 * n ≤ 3 * (2 * Fintype.card ι) →
    Even O.card →
    0 < α → 1 ≤ M →
    10 ≤ α * (2 * Fintype.card ι : ℝ) →
    (∀ u : Fin n, (univ.filter fun s : ι × Fin 2 => par s = u).card ≤ Δ) →
    5 * Δ + 2 ≤ 2 * Fintype.card ι - n →
    (∀ v : Fin n, α * (2 * Fintype.card ι : ℝ) ≤
      ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ)) →
    (∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card ι : ℝ)) →
    (∀ s₁ s₂ : ι × Fin 2, s₁.1 ≠ s₂.1 → par s₁ ≠ par s₂ →
      Fintype.card ι / M + 2 * Δ + 2 <
      (D (par s₁) ∩ D (par s₂) ∩ (A s₁.1 ∩ A s₂.1)).card) →
    ∃ w : ι × Fin 2 → Fin n,
      (∀ s, w s ∈ D (par s) ∧ w s ∈ A s.1) ∧
      (∀ k : ι, w (k, 0) ≠ w (k, 1)) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → s(par s₁, w s₁) ≠ s(par s₂, w s₂)) ∧
      (∀ v : Fin n, Odd (univ.filter fun s : ι × Fin 2 => w s = v).card ↔ v ∈ O) ∧
      (∀ v : Fin n, (univ.filter fun s : ι × Fin 2 => w s = v).card ≤ 2 * M + 1)

/-- Stages C through F: pure graph-theoretic bare-path absorption and divisible typical
six-color chest formation on a parity-matched `hA`-typical leftover graph `R`. -/
def H4 : Prop :=
∀μA:ℝ,0<μA→μA≤1→∃α μ:ℝ,0<α∧α≤1∧0<μ∧μ≤1/2∧∀p₀>(0:ℝ),∃qA>0,∀pA∈Set.Ioo 0 qA,
∃p∈Set.Ioo 0 p₀,∀h ε,0<ε→∃hA εA,0<εA∧∀ᶠ n:ℕ in atTop,let V:=Fin n;let F:=Finset;let G:=SimpleGraph V;
∀u m₀(R:G),let P:=Fin u;let ι:=Fin 3×P;let B:=Fin m₀;∀(A:ι→F V)(ep:ι→B×Fin 2→V),
let N {β}[Fintype β](Q:β→Prop):=#(univ.filter Q);let eJ k x:=N (fun q=>ep k q=x);let nr(e x y:ℝ):=|x-y|≤e*y;
u=n/3000→#R.edgeFinset=33*u*m₀→(∀k,Injective (ep k)∧∀q,ep k q∉A k)→(∀x,Even (R.degree x+∑k,eJ k x))→
(∀(X:F V)(Y:F ι),#X+#Y≤hA→nr εA (N fun z=>(∀x∈X,R.Adj x z)∧∀k∈Y,z∈A k) (pA^#X*μA^#Y*n))→
(∀i(X:F V),#X≤hA→nr εA (N fun s:P=>∀x∈X,x∈A (i,s)) (μA^#X*u)∧∀x,nr εA (∑s:P,if ∀y∈X,y∈A (i,s) then eJ (i,s) x else 0:ℕ) (μA^#X*(2*u*m₀:ℝ)/n))→
(∀x y,x≠y→(∑k,(N fun r=>s(ep k (r,0),ep k (r,1))=s(x,y):ℝ))≤εA*pA^2*n)→
∃m,let M:=Fin m;∃(ϕ:Fin 2→M↪V)(L:G)(U:Fin 3→M→P→Prop)(si:(s:P)→{v//U 0 v s}↪B)(sq:ι→B×Fin 12→V),
let q:=p*m/u;let g b c x y:=L.Adj (ϕ b x) (ϕ c y);let rV:=![g 0 0,g 1 1,fun x y=>x≠y∧g 0 1 x y,fun x y=>y≠x∧g 0 1 y x];
let sl k r:=k.1=0∧r∈range (si k.2);let aV k(z:B×Fin 12):=¬(sl k z.1∧z.2.1∈Icc 5 6);
let E:=ι×B×Fin 11;let aE(z:E):=¬(sl z.1 z.2.1∧z.2.2.1∈Icc 4 6);let ed(z:E):=s(sq z.1 (z.2.1,z.2.2.castSucc),sq z.1 (z.2.1,z.2.2.succ));
n/4≤ m∧nr ε u (α*m)∧(∀x y,ϕ 0 x≠ϕ 1 y)∧L≤R∧
(∀k,(∀r,sq k (r,0)=ep k (r,0)∧sq k (r,11)=ep k (r,1))∧(∀z,aV k z→0<z.2.1→z.2.1<11→sq k z∈A k)∧InjOn (sq k) {z|aV k z})∧
(∀z,aE z→ed z∈(R\L).edgeSet)∧InjOn ed {z|aE z}∧(∀s v,sq (0,s) (si s v,4)=ϕ 0 v.1∧sq (0,s) (si s v,7)=ϕ 1 v.1)∧
(∀s v(b:Fin 2),U b.succ v s→ϕ b v∈A (0,s)∧∀z,aV (0,s) z→sq (0,s) z≠ϕ b v)∧
(∀v,N (rV 0 v)=N (U 0 v)+N (rV 2 v)∧N (rV 1 v)=N (U 0 v)+N (rV 3 v))∧(∑v,N (rV 2 v))=∑v,N (U 0 v)∧
(∀(s:Fin 4→F M)(t:Fin 3→F P),(∑i,#(s i))+(∑j,#(t j))≤h→Disjoint (t 0) (t 1∪t 2)→nr ε (N fun w=>(∀i,∀x∈s i,rV i w x)∧∀j,∀r∈t j,U j w r) ((2*p)^(#(s 0)+#(s 1))*p^(#(s 2)+#(s 3))*q^#(t 0)*μ^(#(t 1)+#(t 2))*m))∧
(∀s:Fin 3→F M,(∑i,#(s i))≤h→Disjoint (s 0) (s 1∪s 2)→nr ε (N fun r=>∀j,∀v∈s j,U j v r) (q^#(s 0)*μ^(#(s 1)+#(s 2))*u))

section Helpers

private lemma even_card_filter_odd {α : Type*} [Fintype α] (g : α → ℕ)
    (h : Even (∑ a : α, g a)) : Even (univ.filter fun a : α => Odd (g a)).card := by
  have hmod : (∑ a : α, g a) % 2 = (univ.filter fun a : α => Odd (g a)).card % 2 := by
    have h1 : (∑ a : α, g a) % 2 = (∑ a : α, g a % 2) % 2 := Finset.sum_nat_mod univ 2 g
    have h2 : ∑ a : α, g a % 2 = (univ.filter fun a : α => Odd (g a)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases Nat.even_or_odd (g a) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hno : ¬ Odd (g a) := by rw [Nat.not_odd_iff_even]; exact ⟨k, hk⟩
        rw [if_neg hno, hk]; omega
      · have ho : Odd (g a) := ⟨k, hk⟩
        rw [if_pos ho, hk]; omega
    rw [h1, h2]
  rw [Nat.even_iff] at h ⊢
  omega

private lemma weighted_sum_slots_one {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (hcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (v : Fin n) :
    ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset v,
        if v ∈ D u then
          ((univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card : ℝ)
        else 0 := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset v,
        if v ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card
        else 0 := by
    have hite : ∀ u, (if v ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card
        else 0) =
        (if v ∈ D u then univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1 else ∅).card :=
      fun u => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hvD, hvA⟩
        have hadj : H.Adj v (par s) := ((hcover (par s) v).mp (Or.inl hvD)).symm
        refine ⟨par s, hadj, ?_⟩
        simp [hvD, hvA]
      · rintro ⟨u, _, hu⟩
        split_ifs at hu with hvD
        · simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨hu.1 ▸ hvD, hu.2⟩
        · simp at hu
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      split_ifs at hs₁ hs₂
      all_goals simp only [mem_filter, mem_univ, true_and, notMem_empty] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma weighted_sum_slots_one_undir {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (v : Fin n) :
    ((univ.filter fun s : ι × Fin 2 => H.Adj (par s) v ∧ v ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset v,
        ((univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card : ℝ) := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 => H.Adj (par s) v ∧ v ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset v,
        (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, hvA⟩
        exact ⟨par s, hadj.symm, rfl, hvA⟩
      · rintro ⟨u, hadj, rfl, hvA⟩
        exact ⟨hadj.symm, hvA⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  rfl

private lemma weighted_sum_slots_two {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (hcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (x y : Fin n) :
    ((univ.filter fun s : ι × Fin 2 =>
      x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          ((univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ)
        else 0 := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card
        else 0 := by
    have hite : ∀ u, (if x ∈ D u ∧ y ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card
        else 0) =
        (if x ∈ D u ∧ y ∈ D u then
          univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1 else ∅).card :=
      fun u => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxD, hyD, hxA, hyA⟩
        have hadjx : H.Adj x (par s) := ((hcover (par s) x).mp (Or.inl hxD)).symm
        have hadjy : H.Adj y (par s) := ((hcover (par s) y).mp (Or.inl hyD)).symm
        refine ⟨par s, ⟨hadjx, hadjy⟩, ?_⟩
        simp [hxD, hyD, hxA, hyA]
      · rintro ⟨u, _, hu⟩
        split_ifs at hu with hxyD
        · simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨hu.1 ▸ hxyD.1, hu.1 ▸ hxyD.2, hu.2.1, hu.2.2⟩
        · simp at hu
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      split_ifs at hs₁ hs₂
      all_goals simp only [mem_filter, mem_univ, true_and, notMem_empty] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma weighted_sum_slots_two_undir {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (x y : Fin n) :
    ((univ.filter fun s : ι × Fin 2 =>
      H.Adj (par s) x ∧ H.Adj (par s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        ((univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 =>
        H.Adj (par s) x ∧ H.Adj (par s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hx, hy, hxA, hyA⟩
        exact ⟨par s, ⟨hx.symm, hy.symm⟩, rfl, hxA, hyA⟩
      · rintro ⟨u, ⟨hx, hy⟩, rfl, hxA, hyA⟩
        exact ⟨hx.symm, hy.symm, hxA, hyA⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  rfl

private lemma stable_sub_near {h r y ε B : ℝ} (hB : |h - y| + B ≤ ε * y)
    (hle : r ≤ h) (hge : h ≤ r + B) : |r - y| ≤ ε * y := by
  have h1 := le_abs_self (h - y)
  have h2 := neg_le_abs (h - y)
  apply abs_le.mpr
  constructor <;> linarith

private lemma filter_card_eq_card {α : Type*} [Fintype α]
    {P : α → Prop} {inst : DecidablePred P} {s : Finset α} (h : ∀ a, P a ↔ a ∈ s) :
    (@Finset.filter α P inst univ).card = s.card := by
  have heq : @Finset.filter α P inst univ = s := by ext a; simp [h]
  rw [heq]

private lemma deleted_graph_props {n : ℕ} (H R : SimpleGraph (Fin n))
    (E : Finset (Sym2 (Fin n))) (hE : E ⊆ H.edgeFinset)
    (hR : ∀ u v, R.Adj u v ↔ H.Adj u v ∧ s(u, v) ∉ E) :
    let inc (x : Fin n) : Finset (Fin n) := univ.filter fun y => s(x, y) ∈ E
    R.edgeFinset.card + E.card = H.edgeFinset.card ∧
    (∀ x, R.degree x + (inc x).card = H.degree x) ∧
    (∀ (X : Finset (Fin n)) (P : Fin n → Prop),
      (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z).card ≤
        (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z).card ∧
      (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z).card ≤
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z).card + ∑ x ∈ X, (inc x).card) := by
  intro inc
  have hR_edges : R.edgeFinset = H.edgeFinset \ E := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simp [hR, SimpleGraph.mem_edgeFinset, Finset.mem_sdiff]
  have hcard_e : R.edgeFinset.card + E.card = H.edgeFinset.card := by
    rw [hR_edges, Finset.card_sdiff_add_card_eq_card hE]
  have hinc_sub : ∀ x, inc x ⊆ H.neighborFinset x := by
    intro x y hy
    simp only [inc, mem_filter, mem_univ, true_and] at hy
    have hmem := hE hy
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact (SimpleGraph.mem_neighborFinset H x y).mpr hmem
  have hR_nb : ∀ x, R.neighborFinset x = H.neighborFinset x \ inc x := by
    intro x; ext y
    simp [hR, inc, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff]
  refine ⟨hcard_e, ?_, ?_⟩
  · intro x
    rw [← R.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hR_nb x,
      Finset.card_sdiff_add_card_eq_card (hinc_sub x)]
  · intro X P
    have hsub : (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z) ⊆
        (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨fun x hx => ((hR x z).mp (hz.1 x hx)).1, hz.2⟩
    have hdiff : (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z) \
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z) ⊆ X.biUnion inc := by
      intro z hz
      simp only [Finset.mem_sdiff, mem_filter, mem_univ, true_and, mem_biUnion, inc] at hz ⊢
      by_contra hnone
      push Not at hnone
      exact hz.2 ⟨fun x hx => (hR x z).mpr ⟨hz.1.1 x hx, hnone x hx⟩, hz.1.2⟩
    refine ⟨Finset.card_le_card hsub, ?_⟩
    have h1 := Finset.card_le_card_sdiff_add_card
      (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z)
      (t := univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z)
    have h2 := (Finset.card_le_card hdiff).trans Finset.card_biUnion_le
    omega

private lemma inc_card_of_oriented_edges {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (hasym : ∀ u v, v ∈ D u → u ∉ D v)
    (par w : ι × Fin 2 → Fin n)
    (hmem : ∀ s, w s ∈ D (par s))
    (huniq : ∀ s₁ s₂, s₁ ≠ s₂ → s(par s₁, w s₁) ≠ s(par s₂, w s₂)) :
    let E : Finset (Sym2 (Fin n)) := univ.image fun s => s(par s, w s)
    E.card = 2 * Fintype.card ι ∧
    ∀ x : Fin n, (univ.filter fun y : Fin n => s(x, y) ∈ E).card =
      (univ.filter fun s : ι × Fin 2 => par s = x).card +
      (univ.filter fun s : ι × Fin 2 => w s = x).card := by
  intro E
  have hinj_e : Injective (fun s : ι × Fin 2 => s(par s, w s)) := by
    intro s₁ s₂ heq
    by_contra hne
    exact huniq s₁ s₂ hne heq
  have hEcard : E.card = 2 * Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj_e, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  refine ⟨hEcard, fun x => ?_⟩
  let P := univ.filter fun s : ι × Fin 2 => par s = x
  let Q := univ.filter fun s : ι × Fin 2 => w s = x
  let outE := P.image w
  let inE := Q.image par
  have hdisj_oi : Disjoint outE inE := by
    rw [Finset.disjoint_left]
    intro y hyO hyI
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp hyO
    obtain ⟨s₂, hs₂, hpar2⟩ := mem_image.mp hyI
    have h1 : w s₁ ∈ D x := (mem_filter.mp hs₁).2 ▸ hmem s₁
    have h2 : x ∈ D (w s₁) := by
      have hw2 : w s₂ = x := (mem_filter.mp hs₂).2
      have := hmem s₂
      rwa [hw2, hpar2] at this
    exact hasym x (w s₁) h1 h2
  have hunion : (univ.filter fun y : Fin n => s(x, y) ∈ E) = outE ∪ inE := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, outE, inE, mem_image, P, Q, E]
    constructor
    · rintro ⟨s, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨s, h1, h2⟩
      · exact Or.inr ⟨s, h2, h1⟩
    · rintro (⟨s, h1, h2⟩ | ⟨s, h1, h2⟩)
      · exact ⟨s, by rw [h1, h2]⟩
      · exact ⟨s, by rw [h1, h2, Sym2.eq_swap]⟩
  have hinj_out : InjOn w (P : Set (ι × Fin 2)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    apply hinj_e
    have hp1 : par s₁ = x := (mem_filter.mp hs₁).2
    have hp2 : par s₂ = x := (mem_filter.mp hs₂).2
    dsimp only
    rw [hp1, hp2, heq]
  have hinj_in : InjOn par (Q : Set (ι × Fin 2)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    apply hinj_e
    have hw1 : w s₁ = x := (mem_filter.mp hs₁).2
    have hw2 : w s₂ = x := (mem_filter.mp hs₂).2
    dsimp only
    rw [hw1, hw2, heq]
  rw [hunion, Finset.card_union_of_disjoint hdisj_oi,
    Finset.card_image_of_injOn hinj_out, Finset.card_image_of_injOn hinj_in]

private lemma stage_B_orient_bounds {n hA Δ M : ℕ} {K : Finset ℕ} {μ p ε' t : ℝ}
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (pK : K × Fin 2 → Fin n) (A : ℕ → Finset (Fin n))
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hε'_hun : ε' ≤ 1 / 100) (ht_up : t ≤ (μ * p) ^ 2 * (n : ℝ) / 400)
    (hKcard : 4 * n ≤ 3 * (2 * K.card))
    (hpairMargin : ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) + t ≤ (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) / 4)
    (hDcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (hDw₁ : ∀ v, |(∑ u ∈ H.neighborFinset v, if v ∈ D u then
        ((univ.filter fun s : K × Fin 2 => pK s = u ∧ v ∈ A s.1.1).card : ℝ) else 0) -
        (∑ u ∈ H.neighborFinset v,
          ((univ.filter fun s : K × Fin 2 => pK s = u ∧ v ∈ A s.1.1).card : ℝ)) / 2| < t)
    (hDw₂ : ∀ x y, x ≠ y → |(∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y, if x ∈ D u ∧ y ∈ D u then
        ((univ.filter fun s : K × Fin 2 => pK s = u ∧ x ∈ A s.1.1 ∧ y ∈ A s.1.1).card : ℝ) else 0) -
        (∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
          ((univ.filter fun s : K × Fin 2 => pK s = u ∧ x ∈ A s.1.1 ∧ y ∈ A s.1.1).card : ℝ)) / 4| < t)
    (hDL : ∀ (pair : K × K) (x y : Fin n), x ≠ y →
      |((D x ∩ D y ∩ (A pair.1.1 ∩ A pair.2.1)).card : ℝ) -
        ((H.neighborFinset x ∩ H.neighborFinset y ∩ (A pair.1.1 ∩ A pair.2.1)).card : ℝ) / 4| < t)
    (hKslot : ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |((univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1.1).card : ℝ) -
        (p * μ) ^ X.card * (2 * K.card : ℝ)| + ((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ) ≤
        ε' * ((p * μ) ^ X.card * (2 * K.card : ℝ)))
    (hHqr : ∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ K → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card : ℝ) -
        p ^ X.card * μ ^ Y.card * (n : ℝ)| + ((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ) ≤
        ε' * (p ^ X.card * μ ^ Y.card * (n : ℝ))) :
    let α : ℝ := (98 / 100 : ℝ) * (μ * p / 2)
    (∀ v : Fin n, α * (2 * Fintype.card K : ℝ) ≤
      ((univ.filter fun s : K × Fin 2 => v ∈ D (pK s) ∧ v ∈ A s.1.1).card : ℝ)) ∧
    (∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : K × Fin 2 =>
        x ∈ D (pK s) ∧ y ∈ D (pK s) ∧ x ∈ A s.1.1 ∧ y ∈ A s.1.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card K : ℝ)) ∧
    (∀ s₁ s₂ : K × Fin 2, s₁.1 ≠ s₂.1 → pK s₁ ≠ pK s₂ →
      Fintype.card K / M + 2 * Δ + 2 <
      (D (pK s₁) ∩ D (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1)).card) := by
  intro α
  let AK (k : K) : Finset (Fin n) := A k.1
  have hBpos : (0 : ℝ) ≤ ((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ) := by positivity
  have hn_le_2K : (n : ℝ) ≤ (2 * K.card : ℝ) := by
    have : n ≤ 2 * K.card := by omega
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hrew := weighted_sum_slots_one H D hDcover pK AK v
    have hund := weighted_sum_slots_one_undir H pK AK v
    have hconc := (abs_lt.mp (hDw₁ v)).1
    have hslot := hKslot {v} (by simp) (by simp)
    simp only [Finset.card_singleton, pow_one, mem_singleton, forall_eq] at hslot
    have hlo : (99 / 100 : ℝ) * (μ * p * (2 * K.card : ℝ)) ≤
        ((univ.filter fun s : K × Fin 2 => H.Adj (pK s) v ∧ v ∈ AK s.1).card : ℝ) := by
      have h1 := (abs_le.mp (show |((univ.filter fun s : K × Fin 2 =>
        H.Adj (pK s) v ∧ v ∈ AK s.1).card : ℝ) - (p * μ) * (2 * K.card : ℝ)| ≤
        ε' * ((p * μ) * (2 * K.card : ℝ)) by linarith only [hslot, hBpos])).1
      have hpmK : 0 ≤ (p * μ) * (2 * K.card : ℝ) := by positivity
      have heps : (1 - ε') * (p * μ * (2 * K.card : ℝ)) ≥ (99 / 100 : ℝ) * (p * μ * (2 * K.card : ℝ)) := by
        nlinarith only [hε'_hun, hpmK]
      linarith only [h1, heps]
    have ht_small : t ≤ (1 / 200 : ℝ) * (μ * p * (2 * K.card : ℝ)) := by
      have hmp1 : μ * p ≤ 1 / 2 := by nlinarith only [hμ, hμ1, hp0, hp_half]
      have hmp0 : 0 ≤ μ * p := by positivity
      have hmp2 : (μ * p) ^ 2 ≤ (1 / 2 : ℝ) * (μ * p) := by nlinarith only [hmp0, hmp1]
      have h1 : (μ * p) ^ 2 * (n : ℝ) ≤ (1 / 2 : ℝ) * (μ * p * (2 * K.card : ℝ)) := by
        nlinarith only [hmp2, hn_le_2K, hmp0]
      have hpmK0 : 0 ≤ μ * p * (2 * K.card : ℝ) := by positivity
      linarith only [ht_up, h1, hpmK0]
    simp only [Fintype.card_coe]
    dsimp only [α]
    rw [← hrew, ← hund] at hconc
    linarith only [hconc, hlo, ht_small]
  · intro x y hxy
    have hrew := weighted_sum_slots_two H D hDcover pK AK x y
    have hund := weighted_sum_slots_two_undir H pK AK x y
    have hconc := (abs_lt.mp (hDw₂ x y hxy)).2
    have hslot := hKslot {x, y} (by rw [Finset.card_pair hxy]; omega) (by rw [Finset.card_pair hxy])
    rw [Finset.card_pair hxy, filter_card_eq_card
      (s := univ.filter fun s : K × Fin 2 => H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ AK s.1 ∧ y ∈ AK s.1)
      (fun s => by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_filter, mem_univ,
          true_and, AK]; tauto)] at hslot
    have hhi : ((univ.filter fun s : K × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ AK s.1 ∧ y ∈ AK s.1).card : ℝ) ≤
        (101 / 100 : ℝ) * ((μ * p) ^ 2 * (2 * K.card : ℝ)) := by
      have h1 := (abs_le.mp (show |((univ.filter fun s : K × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ AK s.1 ∧ y ∈ AK s.1).card : ℝ) -
        (p * μ) ^ 2 * (2 * K.card : ℝ)| ≤
        ε' * ((p * μ) ^ 2 * (2 * K.card : ℝ)) by linarith only [hslot, hBpos])).2
      have hpmK : 0 ≤ (p * μ) ^ 2 * (2 * K.card : ℝ) := by positivity
      have heq : (p * μ) ^ 2 = (μ * p) ^ 2 := by ring
      rw [heq] at h1 hpmK
      nlinarith only [h1, hε'_hun, hpmK]
    have ht_small : t ≤ (1 / 100 : ℝ) * ((μ * p / 2) ^ 2 * (2 * K.card : ℝ)) := by
      have hmp0 : 0 ≤ (μ * p) ^ 2 := by positivity
      nlinarith only [ht_up, hn_le_2K, hmp0]
    have hpmK' : 0 ≤ (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by positivity
    have hdiv4 : (101 / 100 : ℝ) * ((μ * p) ^ 2 * (2 * K.card : ℝ)) / 4 =
        (101 / 100 : ℝ) * (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by ring
    have hrhs : (11 / 10 : ℝ) * ((98 / 100 : ℝ) * (μ * p / 2)) ^ 2 * (2 * K.card : ℝ) =
        (11 / 10 * (98 / 100) ^ 2 : ℝ) * (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by ring
    simp only [Fintype.card_coe]
    dsimp only [α]
    rw [← hrew, ← hund] at hconc
    rw [hrhs]
    linarith only [hconc, hhi, ht_small, hpmK', hdiv4]
  · intro s₁ s₂ hneK hneP
    have hconc := (abs_lt.mp (hDL (s₁.1, s₂.1) (pK s₁) (pK s₂) hneP)).1
    have hneK' : s₁.1.1 ≠ s₂.1.1 := fun h => hneK (Subtype.ext h)
    have hYsub : ({s₁.1.1, s₂.1.1} : Finset ℕ) ⊆ K := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact s₁.1.2
      · exact s₂.1.2
    have hqr := hHqr {pK s₁, pK s₂} {s₁.1.1, s₂.1.1} hYsub
      (by rw [Finset.card_pair hneP]) (by rw [Finset.card_pair hneK'])
    rw [Finset.card_pair hneP, Finset.card_pair hneK', filter_card_eq_card
      (s := H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1))
      (fun z => by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_inter,
          SimpleGraph.mem_neighborFinset])] at hqr
    have hlo : (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) ≤
        ((H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1)).card : ℝ) := by
      have h1 := (abs_le.mp (show |((H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩
        (A s₁.1.1 ∩ A s₂.1.1)).card : ℝ) - p ^ 2 * μ ^ 2 * (n : ℝ)| ≤
        ε' * (p ^ 2 * μ ^ 2 * (n : ℝ)) by linarith only [hqr, hBpos])).1
      linarith only [h1]
    simp only [Fintype.card_coe]
    have hstrict : ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) <
        ((D (pK s₁) ∩ D (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1)).card : ℝ) := by
      linarith only [hconc, hlo, hpairMargin]
    exact_mod_cast hstrict

private lemma chest_partial_packing_assembly {n m u m₀ : ℕ}
    (T : ∀ k, SimpleGraph (Fin k)) (J : Fin 3 → Finset ℕ) (K : Finset ℕ)
    (hJdisj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hJsub : ∀ i, J i ⊆ Icc ((n + 3) / 4) (n / 2) ∧ #(J i) = u ∧ Disjoint (J i) K)
    (_hKsub : K ⊆ Icc 3 (3 * n / 4))
    (hn5 : 5 ≤ n)
    (eJ : ∀ i : Fin 3, Fin u ≃ J i)
    (bp : ∀ k : ↥(J 0 ∪ J 1 ∪ J 2), Fin m₀ × Fin 12 → Fin k)
    (L_K P_K : ∀ k : K, Fin 2 → Fin k)
    (C₀ : ∀ k, Set (Fin k))
    (core : ∀ k, Fin k → Fin n)
    (H_A R L : SimpleGraph (Fin n))
    (A : ℕ → Finset (Fin n))
    (w : K × Fin 2 → Fin n)
    (ϕ : Fin 2 → Fin m ↪ Fin n)
    (U : Fin 3 → Fin m → Fin u → Prop)
    (si : (s : Fin u) → {v : Fin m // U 0 v s} ↪ Fin m₀)
    (sq : Fin 3 × Fin u → Fin m₀ × Fin 12 → Fin n)
    (hbp : ∀ k : ↥(J 0 ∪ J 1 ∪ J 2), Injective (bp k) ∧
      ∀ t (j : Fin 10), (T k).neighborFinset (bp k (t, j.succ.castSucc)) =
        {bp k (t, j.castSucc.castSucc), bp k (t, j.succ.succ)})
    (hKleaf : ∀ k : K, L_K k 0 ≠ L_K k 1 ∧ P_K k 0 ≠ L_K k 1 ∧
      ∀ b z, (T k).Adj (L_K k b) z ↔ z = P_K k b)
    (hC₀ : ∀ k ∈ Set.Icc 2 n, ∀ x : Fin k, x ∈ C₀ k ↔
      (∀ hJ : k ∈ J 0 ∪ J 1 ∪ J 2, ∀ (r : Fin m₀) (j : Fin 10),
        x ≠ bp ⟨k, hJ⟩ (r, ⟨j.1 + 1, by omega⟩)) ∧
      (∀ hK : k ∈ K, ∀ s, x ≠ L_K ⟨k, hK⟩ s))
    (hcore_inj : ∀ k ∈ Set.Icc 2 n, InjOn (core k) (C₀ k))
    (hcore_disj : ∀ k ∈ Set.Icc 2 n, ∀ l ∈ Set.Icc 2 n, k < l →
      ∀ x y, (∃ a d, a ∈ C₀ k ∧ d ∈ C₀ k ∧ (T k).Adj a d ∧ core k a = x ∧ core k d = y) →
      ¬ (∃ a d, a ∈ C₀ l ∧ d ∈ C₀ l ∧ (T l).Adj a d ∧ core l a = x ∧ core l d = y))
    (hH_free : ∀ k ∈ Set.Icc 2 n, ∀ x y, H_A.Adj x y →
      ¬ (∃ a d, a ∈ C₀ k ∧ d ∈ C₀ k ∧ (T k).Adj a d ∧ core k a = x ∧ core k d = y))
    (hA : ∀ k ∈ Set.Icc 2 n, ∀ x ∈ C₀ k, core k x ∉ A k)
    (hw_mem : ∀ s : K × Fin 2, H_A.Adj (core s.1 (P_K s.1 s.2)) (w s) ∧ w s ∈ A s.1)
    (hw_tree : ∀ k : K, w (k, 0) ≠ w (k, 1))
    (hw_uniq : ∀ s₁ s₂ : K × Fin 2, s₁ ≠ s₂ →
      s(core s₁.1 (P_K s₁.1 s₁.2), w s₁) ≠ s(core s₂.1 (P_K s₂.1 s₂.2), w s₂))
    (hR_sub : ∀ x y, R.Adj x y → H_A.Adj x y ∧
      ∀ s : K × Fin 2, s(x, y) ≠ s(core s.1 (P_K s.1 s.2), w s))
    (hL_sub : L ≤ R)
    (hsq_ep : ∀ (i : Fin 3) (s : Fin u) (r : Fin m₀),
      let kJ : ↥(J 0 ∪ J 1 ∪ J 2) := ⟨(eJ i s).1, by
        have hk := (eJ i s).2
        fin_cases i
        · exact mem_union_left _ (mem_union_left _ hk)
        · exact mem_union_left _ (mem_union_right _ hk)
        · exact mem_union_right _ hk⟩
      sq (i, s) (r, 0) = core kJ.1 (bp kJ (r, 0)) ∧ sq (i, s) (r, 11) = core kJ.1 (bp kJ (r, 11)))
    (hsq_mem : ∀ p (z : Fin m₀ × Fin 12),
      ¬ (p.1 = 0 ∧ z.1 ∈ range (si p.2) ∧ z.2.1 ∈ Icc 5 6) →
      0 < z.2.1 → z.2.1 < 11 → sq p z ∈ A (eJ p.1 p.2).1)
    (hsq_inj : ∀ p, InjOn (sq p) {z | ¬ (p.1 = 0 ∧ z.1 ∈ range (si p.2) ∧ z.2.1 ∈ Icc 5 6)})
    (hsq_edge : ∀ z : (Fin 3 × Fin u) × Fin m₀ × Fin 11,
      ¬ (z.1.1 = 0 ∧ z.2.1 ∈ range (si z.1.2) ∧ z.2.2.1 ∈ Icc 4 6) →
      s(sq z.1 (z.2.1, z.2.2.castSucc), sq z.1 (z.2.1, z.2.2.succ)) ∈ (R \ L).edgeSet)
    (hsq_uniq : InjOn (fun z : (Fin 3 × Fin u) × Fin m₀ × Fin 11 =>
      s(sq z.1 (z.2.1, z.2.2.castSucc), sq z.1 (z.2.1, z.2.2.succ)))
      {z | ¬ (z.1.1 = 0 ∧ z.2.1 ∈ range (si z.1.2) ∧ z.2.2.1 ∈ Icc 4 6)})
    (hanchor : ∀ s v, sq (0, s) (si s v, 4) = ϕ 0 v.1 ∧ sq (0, s) (si s v, 7) = ϕ 1 v.1)
    (hfresh : ∀ s v (b : Fin 2), U b.succ v s →
      ϕ b v ∈ A (eJ 0 s).1 ∧
      ∀ z, ¬ ((0 : Fin 3) = 0 ∧ z.1 ∈ range (si s) ∧ z.2.1 ∈ Icc 5 6) → sq (0, s) z ≠ ϕ b v) :
    let S := Set.Icc 2 n
    ∃ (idx : Fin u ↪ S) (C : (k : S) → Set (Fin k)) (f : (k : S) → C k ↪ Fin n)
      (a b : (s : Fin u) → {v // U 0 v s} → C (idx s))
      (sl : (s : Fin u) → {v // U 0 v s} × Bool ≃ {w // w ∉ C (idx s)}),
    let H (k : S) := ((T k).induce (C k)).map (f k)
    (∀ k : S, k ∉ range idx → ∀ x, x ∈ C k) ∧
    (∀ s v, let x := (sl s (v, false)).1; let y := (sl s (v, true)).1;
      f (idx s) (a s v) = ϕ 0 v.1 ∧ f (idx s) (b s v) = ϕ 1 v.1 ∧
      (T (idx s)).neighborFinset x ⊆ {(a s v).1, y} ∧
      (T (idx s)).neighborFinset y ⊆ {x, (b s v).1}) ∧
    (∀ k l : S, k.1 < l.1 → Disjoint (H k).edgeSet (H l).edgeSet) ∧
    (∀ k x y, L.Adj x y → ¬ (H k).Adj x y) ∧
    (∀ s v y, (U 1 v s → f (idx s) y ≠ ϕ 0 v) ∧ (U 2 v s → f (idx s) y ≠ ϕ 1 v)) := by
  let S := Set.Icc 2 n
  let Jall := J 0 ∪ J 1 ∪ J 2
  have hJ_memS : ∀ (i : Fin 3) (k : ℕ), k ∈ J i → k ∈ S := by
    intro i k hk
    have hI := mem_Icc.mp ((hJsub i).1 hk)
    exact ⟨by omega, by omega⟩
  have hJall_disjK : Disjoint Jall K := by
    rw [Finset.disjoint_left]
    intro k hk hK
    simp only [Jall, mem_union] at hk
    rcases hk with (h0 | h1) | h2
    · exact Finset.disjoint_left.mp (hJsub 0).2.2 h0 hK
    · exact Finset.disjoint_left.mp (hJsub 1).2.2 h1 hK
    · exact Finset.disjoint_left.mp (hJsub 2).2.2 h2 hK
  let toJall : Fin 3 × Fin u → Jall := fun ⟨i, s⟩ => ⟨(eJ i s).1, by
    have hk := (eJ i s).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hk)
    · exact mem_union_left _ (mem_union_right _ hk)
    · exact mem_union_right _ hk⟩
  have htoJall_inj : Injective toJall := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    have hval : (eJ i₁ s₁).1 = (eJ i₂ s₂).1 := congrArg Subtype.val heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hJdisj i₁ i₂ hne) (eJ i₁ s₁).2 (hval ▸ (eJ i₂ s₂).2)
    subst hi
    exact Prod.ext rfl ((eJ i₁).injective (Subtype.ext hval))
  have htoJall_surj : Surjective toJall := by
    rintro ⟨k, hk⟩
    simp only [Jall, mem_union] at hk
    rcases hk with (h0 | h1) | h2
    · exact ⟨(0, (eJ 0).symm ⟨k, h0⟩), Subtype.ext (by simp [toJall])⟩
    · exact ⟨(1, (eJ 1).symm ⟨k, h1⟩), Subtype.ext (by simp [toJall])⟩
    · exact ⟨(2, (eJ 2).symm ⟨k, h2⟩), Subtype.ext (by simp [toJall])⟩
  let eqJall : Fin 3 × Fin u ≃ Jall := Equiv.ofBijective toJall ⟨htoJall_inj, htoJall_surj⟩
  have heqJall_val : ∀ k : Jall, (eJ (eqJall.symm k).1 (eqJall.symm k).2).1 = k.1 := fun k => by
    have h := eqJall.apply_symm_apply k
    exact congrArg Subtype.val h
  let idx : Fin u ↪ S :=
    ⟨fun s => ⟨(eJ 0 s).1, hJ_memS 0 _ (eJ 0 s).2⟩, fun s₁ s₂ heq =>
      (eJ 0).injective (Subtype.ext (congrArg (Subtype.val : S → ℕ) heq))⟩
  let bp0 (s : Fin u) := bp (toJall (0, s))
  let C (k : S) : Set (Fin k.1) :=
    {x : Fin k.1 | ∀ (s : Fin u) (h : idx s = k) (v : {v : Fin m // U 0 v s}),
      (h.symm ▸ x : Fin (idx s).1) ≠ bp0 s (si s v, ⟨5, by omega⟩) ∧
      (h.symm ▸ x : Fin (idx s).1) ≠ bp0 s (si s v, ⟨6, by omega⟩)}
  have hC_idx : ∀ (s : Fin u) (x : Fin (idx s).1),
      x ∈ C (idx s) ↔ ∀ v : {v : Fin m // U 0 v s},
        x ≠ bp0 s (si s v, ⟨5, by omega⟩) ∧ x ≠ bp0 s (si s v, ⟨6, by omega⟩) := by
    intro s x
    constructor
    · intro hx v; exact hx s rfl v
    · intro hx s' h v
      have hs : s' = s := idx.injective h
      subst hs
      exact hx v
  have hC_nonidx : ∀ (k : S), k ∉ range idx → ∀ x, x ∈ C k := by
    intro k hk x s h; exact False.elim (hk ⟨s, h⟩)
  have hP_ne_L : ∀ (k : K) (b s : Fin 2), P_K k b ≠ L_K k s := by
    intro k b s heq
    have hadj : (T k).Adj (L_K k b) (P_K k b) := ((hKleaf k).2.2 b (P_K k b)).mpr rfl
    rw [heq] at hadj
    fin_cases b <;> fin_cases s
    · exact (T k).ne_of_adj hadj rfl
    · exact (hKleaf k).2.1 (((hKleaf k).2.2 0 (L_K k 1)).mp hadj).symm
    · exact (hKleaf k).2.1 (((hKleaf k).2.2 0 (L_K k 1)).mp hadj.symm).symm
    · exact (T k).ne_of_adj hadj rfl
  have hbp_adj : ∀ (k : Jall) (r : Fin m₀) (j : Fin 10) (y : Fin k.1),
      (T k.1).Adj (bp k (r, j.succ.castSucc)) y ↔
        y = bp k (r, j.castSucc.castSucc) ∨ y = bp k (r, j.succ.succ) := by
    intro k r j y
    rw [← SimpleGraph.mem_neighborFinset, (hbp k).2 r j, mem_insert, mem_singleton]
  have hnotC₀ : ∀ (k : S) (x : Fin k.1), x ∉ C₀ k.1 →
      (∃ (hJ : k.1 ∈ Jall) (r : Fin m₀) (j : Fin 10), x = bp ⟨k.1, hJ⟩ (r, ⟨j.1 + 1, by omega⟩)) ∨
      (∃ (hK : k.1 ∈ K) (b : Fin 2), x = L_K ⟨k.1, hK⟩ b) := by
    intro k x hx
    rw [hC₀ k.1 k.2] at hx
    by_cases h1 : ∀ hJ : k.1 ∈ Jall, ∀ (r : Fin m₀) (j : Fin 10),
        x ≠ bp ⟨k.1, hJ⟩ (r, ⟨j.1 + 1, by omega⟩)
    · right
      have h2 : ¬ ∀ hK : k.1 ∈ K, ∀ s, x ≠ L_K ⟨k.1, hK⟩ s := fun h2 => hx ⟨h1, h2⟩
      push Not at h2
      exact h2
    · left
      push Not at h1
      exact h1
  let g (k : S) (x : Fin k.1) : Fin n :=
    if hx : x ∈ C₀ k.1 then core k.1 x
    else if hJ : k.1 ∈ Jall then
      have hex : ∃ q : Fin m₀ × Fin 10, x = bp ⟨k.1, hJ⟩ (q.1, ⟨q.2.1 + 1, by omega⟩) := by
        rcases hnotC₀ k x hx with ⟨_, r, j, hxeq⟩ | ⟨hK, _⟩
        · exact ⟨(r, j), hxeq⟩
        · exact False.elim (Finset.disjoint_left.mp hJall_disjK hJ hK)
      let q := Classical.choose hex
      sq (eqJall.symm ⟨k.1, hJ⟩) (q.1, ⟨q.2.1 + 1, by omega⟩)
    else
      have hK : k.1 ∈ K := by
        rcases hnotC₀ k x hx with ⟨hJ', _⟩ | ⟨hK', _⟩
        · exact False.elim (hJ hJ')
        · exact hK'
      if x = L_K ⟨k.1, hK⟩ 0 then w (⟨k.1, hK⟩, 0) else w (⟨k.1, hK⟩, 1)
  have hg_core : ∀ (k : S) (x : Fin k.1), x ∈ C₀ k.1 → g k x = core k.1 x := by
    intro k x hx; simp [g, hx]
  have hg_K : ∀ (k : S) (hK : k.1 ∈ K) (b : Fin 2), g k (L_K ⟨k.1, hK⟩ b) = w (⟨k.1, hK⟩, b) := by
    intro k hK b
    have hnc : L_K ⟨k.1, hK⟩ b ∉ C₀ k.1 := by
      rw [hC₀ k.1 k.2]; intro h; exact h.2 hK b rfl
    have hnJ : k.1 ∉ Jall := fun hJ => Finset.disjoint_left.mp hJall_disjK hJ hK
    dsimp only [g]
    rw [dif_neg hnc, dif_neg hnJ]
    fin_cases b
    · simp
    · simp [Ne.symm (hKleaf ⟨k.1, hK⟩).1]
  have hg_bp : ∀ (k : S) (hJ : k.1 ∈ Jall) (r : Fin m₀) (j : Fin 12),
      g k (bp ⟨k.1, hJ⟩ (r, j)) = sq (eqJall.symm ⟨k.1, hJ⟩) (r, j) := by
    intro k hJ r j
    have heq_p : toJall (eqJall.symm ⟨k.1, hJ⟩) = ⟨k.1, hJ⟩ := eqJall.apply_symm_apply ⟨k.1, hJ⟩
    by_cases h0 : j.1 = 0
    · have hj : j = 0 := Fin.ext h0; subst hj
      have hmem : bp ⟨k.1, hJ⟩ (r, 0) ∈ C₀ k.1 := by
        rw [hC₀ k.1 k.2]
        refine ⟨fun _ r' j' heq => ?_, fun hK => False.elim (Finset.disjoint_left.mp hJall_disjK hJ hK)⟩
        have := (hbp ⟨k.1, hJ⟩).1 heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
      rw [hg_core k _ hmem]
      rcases hpeq : eqJall.symm ⟨k.1, hJ⟩ with ⟨i, s⟩
      rw [hpeq] at heq_p
      have h0eq := (hsq_ep i s r).1
      have hcong : ∀ kJ : Jall, kJ = ⟨k.1, hJ⟩ →
          core kJ.1 (bp kJ (r, 0)) = core k.1 (bp ⟨k.1, hJ⟩ (r, 0)) := by
        rintro _ rfl; rfl
      exact (hcong _ heq_p).symm.trans h0eq.symm
    · by_cases h11 : j.1 = 11
      · have hj : j = 11 := Fin.ext h11; subst hj
        have hmem : bp ⟨k.1, hJ⟩ (r, 11) ∈ C₀ k.1 := by
          rw [hC₀ k.1 k.2]
          refine ⟨fun _ r' j' heq => ?_, fun hK => False.elim (Finset.disjoint_left.mp hJall_disjK hJ hK)⟩
          have := (hbp ⟨k.1, hJ⟩).1 heq
          simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
        rw [hg_core k _ hmem]
        rcases hpeq : eqJall.symm ⟨k.1, hJ⟩ with ⟨i, s⟩
        rw [hpeq] at heq_p
        have h11eq := (hsq_ep i s r).2
        have hcong : ∀ kJ : Jall, kJ = ⟨k.1, hJ⟩ →
            core kJ.1 (bp kJ (r, 11)) = core k.1 (bp ⟨k.1, hJ⟩ (r, 11)) := by
          rintro _ rfl; rfl
        exact (hcong _ heq_p).symm.trans h11eq.symm
      · have hnot : bp ⟨k.1, hJ⟩ (r, j) ∉ C₀ k.1 := by
          rw [hC₀ k.1 k.2]; intro h
          exact h.1 hJ r ⟨j.1 - 1, by omega⟩
            (congrArg (bp ⟨k.1, hJ⟩) (Prod.ext rfl (Fin.ext (by dsimp; omega))))
        dsimp only [g]
        rw [dif_neg hnot, dif_pos hJ]
        have hq_eq : ∀ hex : ∃ q : Fin m₀ × Fin 10,
            bp ⟨k.1, hJ⟩ (r, j) = bp ⟨k.1, hJ⟩ (q.1, ⟨q.2.1 + 1, by omega⟩),
            ((Classical.choose hex).1, (⟨(Classical.choose hex).2.1 + 1, by omega⟩ : Fin 12)) = (r, j) :=
          fun hex => ((hbp ⟨k.1, hJ⟩).1 (Classical.choose_spec hex)).symm
        exact congrArg (sq (eqJall.symm ⟨k.1, hJ⟩)) (hq_eq _)
  have hactV_of_C : ∀ (k : S) (hJ : k.1 ∈ Jall) (r : Fin m₀) (j : Fin 12),
      bp ⟨k.1, hJ⟩ (r, j) ∈ C k →
      ¬ ((eqJall.symm ⟨k.1, hJ⟩).1 = 0 ∧ r ∈ range (si (eqJall.symm ⟨k.1, hJ⟩).2) ∧ j.1 ∈ Icc 5 6) := by
    intro k hJ r j hmem
    generalize hp : eqJall.symm ⟨k.1, hJ⟩ = p
    rcases p with ⟨i, s⟩
    rintro ⟨hp0, ⟨v, hv⟩, hj56⟩
    dsimp only at hp0 hv
    subst hp0; subst hv
    have hk_eq : k = idx s := by
      apply Subtype.ext
      have h1 := congrArg Subtype.val (eqJall.apply_symm_apply ⟨k.1, hJ⟩)
      rw [hp] at h1
      exact h1.symm
    subst hk_eq
    rw [hC_idx] at hmem
    have ⟨h5, h6⟩ := hmem v
    have hI := mem_Icc.mp hj56
    have hj_cases : j.1 = 5 ∨ j.1 = 6 := by omega
    rcases hj_cases with h5' | h6'
    · exact h5 (congrArg (bp (toJall (0, s))) (Prod.ext rfl (Fin.ext h5')))
    · exact h6 (congrArg (bp (toJall (0, s))) (Prod.ext rfl (Fin.ext h6')))
  have hg_injOn : ∀ (k : S), InjOn (g k) (C k) := by
    intro k x₁ hx₁ x₂ hx₂ heq
    by_cases hc₁ : x₁ ∈ C₀ k.1 <;> by_cases hc₂ : x₂ ∈ C₀ k.1
    · rw [hg_core k x₁ hc₁, hg_core k x₂ hc₂] at heq
      exact hcore_inj k.1 k.2 hc₁ hc₂ heq
    · rw [hg_core k x₁ hc₁] at heq
      rcases hnotC₀ k x₂ hc₂ with ⟨hJ, r, j, rfl⟩ | ⟨hK, b, rfl⟩
      · have hact := hactV_of_C k hJ r ⟨j.1 + 1, by omega⟩ hx₂
        rw [hg_bp k hJ r ⟨j.1 + 1, by omega⟩] at heq
        have hmemA := hsq_mem (eqJall.symm ⟨k.1, hJ⟩) (r, ⟨j.1 + 1, by omega⟩) hact
          (by dsimp; omega) (by dsimp; omega)
        rw [heqJall_val ⟨k.1, hJ⟩] at hmemA
        exact False.elim (hA k.1 k.2 x₁ hc₁ (heq ▸ hmemA))
      · rw [hg_K k hK b] at heq
        exact False.elim (hA k.1 k.2 x₁ hc₁ (heq ▸ (hw_mem (⟨k.1, hK⟩, b)).2))
    · rw [hg_core k x₂ hc₂] at heq
      rcases hnotC₀ k x₁ hc₁ with ⟨hJ, r, j, rfl⟩ | ⟨hK, b, rfl⟩
      · have hact := hactV_of_C k hJ r ⟨j.1 + 1, by omega⟩ hx₁
        rw [hg_bp k hJ r ⟨j.1 + 1, by omega⟩] at heq
        have hmemA := hsq_mem (eqJall.symm ⟨k.1, hJ⟩) (r, ⟨j.1 + 1, by omega⟩) hact
          (by dsimp; omega) (by dsimp; omega)
        rw [heqJall_val ⟨k.1, hJ⟩] at hmemA
        exact False.elim (hA k.1 k.2 x₂ hc₂ (heq.symm ▸ hmemA))
      · rw [hg_K k hK b] at heq
        exact False.elim (hA k.1 k.2 x₂ hc₂ (heq.symm ▸ (hw_mem (⟨k.1, hK⟩, b)).2))
    · rcases hnotC₀ k x₁ hc₁ with ⟨hJ₁, r₁, j₁, rfl⟩ | ⟨hK₁, b₁, rfl⟩ <;>
      rcases hnotC₀ k x₂ hc₂ with ⟨hJ₂, r₂, j₂, rfl⟩ | ⟨hK₂, b₂, rfl⟩
      · have hact₁ := hactV_of_C k hJ₁ r₁ ⟨j₁.1 + 1, by omega⟩ hx₁
        have hact₂ := hactV_of_C k hJ₂ r₂ ⟨j₂.1 + 1, by omega⟩ hx₂
        rw [hg_bp k hJ₁, hg_bp k hJ₂] at heq
        have hp_eq := hsq_inj (eqJall.symm ⟨k.1, hJ₁⟩) hact₁ hact₂ heq
        rw [hp_eq]
      · exact False.elim (Finset.disjoint_left.mp hJall_disjK hJ₁ hK₂)
      · exact False.elim (Finset.disjoint_left.mp hJall_disjK hJ₂ hK₁)
      · rw [hg_K k hK₁ b₁, hg_K k hK₂ b₂] at heq
        fin_cases b₁ <;> fin_cases b₂
        · rfl
        · exact False.elim (hw_tree ⟨k.1, hK₁⟩ heq)
        · exact False.elim (hw_tree ⟨k.1, hK₁⟩ heq.symm)
        · rfl
  let f (k : S) : C k ↪ Fin n :=
    ⟨fun x => g k x.1, fun x₁ x₂ heq => Subtype.ext (hg_injOn k x₁.2 x₂.2 heq)⟩
  let a (s : Fin u) (v : {v // U 0 v s}) : C (idx s) :=
    ⟨bp0 s (si s v, ⟨4, by omega⟩), by
      rw [hC_idx]
      intro v'
      constructor
      · intro heq; have h := (hbp (toJall (0, s))).1 heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
      · intro heq; have h := (hbp (toJall (0, s))).1 heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega⟩
  let b (s : Fin u) (v : {v // U 0 v s}) : C (idx s) :=
    ⟨bp0 s (si s v, ⟨7, by omega⟩), by
      rw [hC_idx]
      intro v'
      constructor
      · intro heq; have h := (hbp (toJall (0, s))).1 heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
      · intro heq; have h := (hbp (toJall (0, s))).1 heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega⟩
  let slFn (s : Fin u) (q : {v // U 0 v s} × Bool) : {x : Fin (idx s).1 // x ∉ C (idx s)} :=
    ⟨if q.2 then bp0 s (si s q.1, ⟨6, by omega⟩) else bp0 s (si s q.1, ⟨5, by omega⟩), by
      rcases q with ⟨v, b⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [hC_idx] <;> intro h
      · exact (h v).1 rfl
      · exact (h v).2 rfl⟩
  have hsl_bij : ∀ s : Fin u, Bijective (slFn s) := by
    intro s
    constructor
    · rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ heq
      have hval := congrArg Subtype.val heq
      dsimp only [slFn] at hval
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval
      · have h := (hbp (toJall (0, s))).1 hval
        simp only [Prod.mk.injEq] at h
        exact Prod.ext ((si s).injective h.1) rfl
      · have h := (hbp (toJall (0, s))).1 hval
        simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
      · have h := (hbp (toJall (0, s))).1 hval
        simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
      · have h := (hbp (toJall (0, s))).1 hval
        simp only [Prod.mk.injEq] at h
        exact Prod.ext ((si s).injective h.1) rfl
    · rintro ⟨x, hx⟩
      rw [hC_idx] at hx
      push Not at hx
      obtain ⟨v, hv⟩ := hx
      by_cases h5 : x = bp0 s (si s v, ⟨5, by omega⟩)
      · exact ⟨(v, false), Subtype.ext (by simp [slFn, h5])⟩
      · exact ⟨(v, true), Subtype.ext (by simp [slFn, hv h5])⟩
  let sl (s : Fin u) : {v // U 0 v s} × Bool ≃ {x : Fin (idx s).1 // x ∉ C (idx s)} :=
    Equiv.ofBijective (slFn s) (hsl_bij s)
  let H (k : S) := ((T k).induce (C k)).map (f k)
  have classify : ∀ (k : S) (x y : Fin n), (H k).Adj x y →
      (∃ a₁ d₁, a₁ ∈ C₀ k.1 ∧ d₁ ∈ C₀ k.1 ∧ (T k.1).Adj a₁ d₁ ∧ core k.1 a₁ = x ∧ core k.1 d₁ = y) ∨
      (∃ (hK : k.1 ∈ K) (b : Fin 2), s(x, y) = s(core k.1 (P_K ⟨k.1, hK⟩ b), w (⟨k.1, hK⟩, b))) ∨
      (∃ (z : (Fin 3 × Fin u) × Fin m₀ × Fin 11),
        (toJall z.1).1 = k.1 ∧
        ¬ (z.1.1 = 0 ∧ z.2.1 ∈ range (si z.1.2) ∧ z.2.2.1 ∈ Icc 4 6) ∧
        s(x, y) = s(sq z.1 (z.2.1, z.2.2.castSucc), sq z.1 (z.2.1, z.2.2.succ))) := by
    intro k x y hadj
    obtain ⟨w₁, w₂, hw_adj, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hadj
    by_cases hc₁ : w₁.1 ∈ C₀ k.1
    · by_cases hc₂ : w₂.1 ∈ C₀ k.1
      · left
        exact ⟨w₁.1, w₂.1, hc₁, hc₂, hw_adj, (hg_core k w₁.1 hc₁).symm, (hg_core k w₂.1 hc₂).symm⟩
      · rcases hnotC₀ k w₂.1 hc₂ with ⟨hJ, r, j, hw₂eq⟩ | ⟨hK, b, hw₂eq⟩
        · right; right
          let p := eqJall.symm ⟨k.1, hJ⟩
          have hpval : (toJall p).1 = k.1 := congrArg Subtype.val (eqJall.apply_symm_apply ⟨k.1, hJ⟩)
          have hact2 := hactV_of_C k hJ r ⟨j.1 + 1, by omega⟩ (hw₂eq ▸ w₂.2)
          have hnb := (hbp_adj ⟨k.1, hJ⟩ r j w₁.1).mp (hw₂eq ▸ hw_adj.symm)
          rcases hnb with hw₁eq | hw₁eq
          · refine ⟨(p, r, j.castSucc), hpval, ?_, ?_⟩
            · intro ⟨hp0, hrg, hj46⟩
              have hI := mem_Icc.mp hj46
              by_cases h6 : j.1 = 6
              · have hact1 := hactV_of_C k hJ r ⟨6, by omega⟩
                  (by convert w₁.2 using 1; rw [hw₁eq]; exact congrArg (bp ⟨k.1, hJ⟩) (Prod.ext rfl (Fin.ext h6.symm)))
                exact hact1 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
              · exact hact2 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp at hI ⊢; omega, by dsimp at hI ⊢; omega⟩⟩
            · change s(g k w₁.1, g k w₂.1) = _
              rw [hw₁eq, hw₂eq, hg_bp k hJ, hg_bp k hJ]
              rfl
          · refine ⟨(p, r, j.succ), hpval, ?_, ?_⟩
            · intro ⟨hp0, hrg, hj46⟩
              have hI := mem_Icc.mp hj46
              by_cases h3 : j.1 = 3
              · have hact1 := hactV_of_C k hJ r ⟨5, by omega⟩
                  (by convert w₁.2 using 1; rw [hw₁eq]; exact congrArg (bp ⟨k.1, hJ⟩) (Prod.ext rfl (Fin.ext (by dsimp; omega))))
                exact hact1 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
              · exact hact2 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp at hI ⊢; omega, by dsimp at hI ⊢; omega⟩⟩
            · change s(g k w₁.1, g k w₂.1) = _
              rw [hw₁eq, hw₂eq, hg_bp k hJ, hg_bp k hJ, Sym2.eq_swap]
              rfl
        · right; left
          have hw₁eq : w₁.1 = P_K ⟨k.1, hK⟩ b := ((hKleaf ⟨k.1, hK⟩).2.2 b w₁.1).mp (hw₂eq ▸ hw_adj.symm)
          refine ⟨hK, b, ?_⟩
          change s(g k w₁.1, g k w₂.1) = _
          rw [hg_core k w₁.1 hc₁, hw₁eq, hw₂eq, hg_K k hK b]
    · rcases hnotC₀ k w₁.1 hc₁ with ⟨hJ, r, j, hw₁eq⟩ | ⟨hK, b, hw₁eq⟩
      · right; right
        let p := eqJall.symm ⟨k.1, hJ⟩
        have hpval : (toJall p).1 = k.1 := congrArg Subtype.val (eqJall.apply_symm_apply ⟨k.1, hJ⟩)
        have hact1 := hactV_of_C k hJ r ⟨j.1 + 1, by omega⟩ (hw₁eq ▸ w₁.2)
        have hnb := (hbp_adj ⟨k.1, hJ⟩ r j w₂.1).mp (hw₁eq ▸ hw_adj)
        rcases hnb with hw₂eq | hw₂eq
        · refine ⟨(p, r, j.castSucc), hpval, ?_, ?_⟩
          · intro ⟨hp0, hrg, hj46⟩
            have hI := mem_Icc.mp hj46
            by_cases h6 : j.1 = 6
            · have hact2 := hactV_of_C k hJ r ⟨6, by omega⟩
                (by convert w₂.2 using 1; rw [hw₂eq]; exact congrArg (bp ⟨k.1, hJ⟩) (Prod.ext rfl (Fin.ext h6.symm)))
              exact hact2 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
            · exact hact1 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp at hI ⊢; omega, by dsimp at hI ⊢; omega⟩⟩
          · change s(g k w₁.1, g k w₂.1) = _
            rw [hw₁eq, hw₂eq, hg_bp k hJ, hg_bp k hJ, Sym2.eq_swap]
            rfl
        · refine ⟨(p, r, j.succ), hpval, ?_, ?_⟩
          · intro ⟨hp0, hrg, hj46⟩
            have hI := mem_Icc.mp hj46
            by_cases h3 : j.1 = 3
            · have hact2 := hactV_of_C k hJ r ⟨5, by omega⟩
                (by convert w₂.2 using 1; rw [hw₂eq]; exact congrArg (bp ⟨k.1, hJ⟩) (Prod.ext rfl (Fin.ext (by dsimp; omega))))
              exact hact2 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
            · exact hact1 ⟨hp0, hrg, mem_Icc.mpr ⟨by dsimp at hI ⊢; omega, by dsimp at hI ⊢; omega⟩⟩
          · change s(g k w₁.1, g k w₂.1) = _
            rw [hw₁eq, hw₂eq, hg_bp k hJ, hg_bp k hJ]
            rfl
      · right; left
        have hw₂eq : w₂.1 = P_K ⟨k.1, hK⟩ b := ((hKleaf ⟨k.1, hK⟩).2.2 b w₂.1).mp (hw₁eq ▸ hw_adj)
        have hc₂ : w₂.1 ∈ C₀ k.1 := by
          rw [hC₀ k.1 k.2]
          exact ⟨fun hJ => False.elim (Finset.disjoint_left.mp hJall_disjK hJ hK),
            fun _ s => hw₂eq ▸ hP_ne_L ⟨k.1, hK⟩ b s⟩
        refine ⟨hK, b, ?_⟩
        change s(g k w₁.1, g k w₂.1) = _
        rw [hg_core k w₂.1 hc₂, hw₂eq, hw₁eq, hg_K k hK b, Sym2.eq_swap]
  have hedge_R_notL : ∀ z : (Fin 3 × Fin u) × Fin m₀ × Fin 11,
      ¬ (z.1.1 = 0 ∧ z.2.1 ∈ range (si z.1.2) ∧ z.2.2.1 ∈ Icc 4 6) →
      R.Adj (sq z.1 (z.2.1, z.2.2.castSucc)) (sq z.1 (z.2.1, z.2.2.succ)) ∧
      ¬ L.Adj (sq z.1 (z.2.1, z.2.2.castSucc)) (sq z.1 (z.2.1, z.2.2.succ)) := by
    intro z hact
    have hmem := hsq_edge z hact
    simpa only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj] using hmem
  have hsymm_idx : ∀ s : Fin u, eqJall.symm ⟨(idx s).1, (toJall (0, s)).2⟩ = (0, s) := fun s =>
    eqJall.symm_apply_apply (0, s)
  refine ⟨idx, C, f, a, b, sl, hC_nonidx, ?_, ?_, ?_, ?_⟩
  · intro s v
    have ha_val : f (idx s) (a s v) = ϕ 0 v.1 := by
      change g (idx s) (bp ⟨(idx s).1, (toJall (0, s)).2⟩ (si s v, ⟨4, by omega⟩)) = ϕ 0 v.1
      have h1 := hg_bp (idx s) (toJall (0, s)).2 (si s v) ⟨4, by omega⟩
      rw [hsymm_idx s] at h1
      exact h1.trans (hanchor s v).1
    have hb_val : f (idx s) (b s v) = ϕ 1 v.1 := by
      change g (idx s) (bp ⟨(idx s).1, (toJall (0, s)).2⟩ (si s v, ⟨7, by omega⟩)) = ϕ 1 v.1
      have h1 := hg_bp (idx s) (toJall (0, s)).2 (si s v) ⟨7, by omega⟩
      rw [hsymm_idx s] at h1
      exact h1.trans (hanchor s v).2
    refine ⟨ha_val, hb_val, ?_, ?_⟩
    · change (T (idx s)).neighborFinset (bp0 s (si s v, ⟨5, by omega⟩)) ⊆
        {bp0 s (si s v, ⟨4, by omega⟩), bp0 s (si s v, ⟨6, by omega⟩)}
      have hnb := (hbp (toJall (0, s))).2 (si s v) ⟨4, by omega⟩
      exact hnb.subset
    · change (T (idx s)).neighborFinset (bp0 s (si s v, ⟨6, by omega⟩)) ⊆
        {bp0 s (si s v, ⟨5, by omega⟩), bp0 s (si s v, ⟨7, by omega⟩)}
      have hnb := (hbp (toJall (0, s))).2 (si s v) ⟨5, by omega⟩
      exact hnb.subset
  · intro k l hkl
    rw [Set.disjoint_left]
    intro e hek hel
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases classify k x y hek with hkc | ⟨hKk, bk, hkK⟩ | ⟨zk, hpk, hactk, hkbp⟩
      · rcases classify l x y hel with hlc | ⟨hKl, bl, hlK⟩ | ⟨zl, hpl, hactl, hlbp⟩
        · exact hcore_disj k.1 k.2 l.1 l.2 hkl x y hkc hlc
        · have hHA : H_A.Adj x y := by
            have := (hw_mem (⟨l.1, hKl⟩, bl)).1
            rcases Sym2.eq_iff.mp hlK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · exact this.symm
          exact hH_free k.1 k.2 x y hHA hkc
        · have hR : R.Adj x y := by
            have := (hedge_R_notL zl hactl).1
            rcases Sym2.eq_iff.mp hlbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · exact this.symm
          exact hH_free k.1 k.2 x y (hR_sub x y hR).1 hkc
      · rcases classify l x y hel with hlc | ⟨hKl, bl, hlK⟩ | ⟨zl, hpl, hactl, hlbp⟩
        · have hHA : H_A.Adj x y := by
            have := (hw_mem (⟨k.1, hKk⟩, bk)).1
            rcases Sym2.eq_iff.mp hkK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · exact this.symm
          exact hH_free l.1 l.2 x y hHA hlc
        · have hne : ((⟨k.1, hKk⟩ : K), bk) ≠ ((⟨l.1, hKl⟩ : K), bl) := by
            intro h; have h1 : k.1 = l.1 := congrArg (fun q : K × Fin 2 => q.1.1) h; omega
          exact hw_uniq _ _ hne (hkK.symm.trans hlK)
        · have hR : R.Adj x y := by
            have := (hedge_R_notL zl hactl).1
            rcases Sym2.eq_iff.mp hlbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · exact this.symm
          exact (hR_sub x y hR).2 (⟨k.1, hKk⟩, bk) hkK
      · rcases classify l x y hel with hlc | ⟨hKl, bl, hlK⟩ | ⟨zl, hpl, hactl, hlbp⟩
        · have hR : R.Adj x y := by
            have := (hedge_R_notL zk hactk).1
            rcases Sym2.eq_iff.mp hkbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · exact this.symm
          exact hH_free l.1 l.2 x y (hR_sub x y hR).1 hlc
        · have hR : R.Adj x y := by
            have := (hedge_R_notL zk hactk).1
            rcases Sym2.eq_iff.mp hkbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · exact this.symm
          exact (hR_sub x y hR).2 (⟨l.1, hKl⟩, bl) hlK
        · have hzeq : zk = zl := hsq_uniq hactk hactl (hkbp.symm.trans hlbp)
          rw [hzeq] at hpk; omega
  · intro k x y hL hadj
    have hR : R.Adj x y := hL_sub hL
    rcases classify k x y hadj with hc | ⟨hK, bk, hKeq⟩ | ⟨z, _, hact, hbpeq⟩
    · exact hH_free k.1 k.2 x y (hR_sub x y hR).1 hc
    · exact (hR_sub x y hR).2 (⟨k.1, hK⟩, bk) hKeq
    · have hnotL := (hedge_R_notL z hact).2
      rcases Sym2.eq_iff.mp hbpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnotL (h1 ▸ h2 ▸ hL)
      · exact hnotL (h1 ▸ h2 ▸ hL.symm)
  · intro s v y
    constructor
    · intro hU1 heq
      have ⟨hmemA, hnotP⟩ := hfresh s v 0 hU1
      change g (idx s) y.1 = ϕ 0 v at heq
      by_cases hc : y.1 ∈ C₀ (idx s).1
      · rw [hg_core (idx s) y.1 hc] at heq
        exact hA (idx s).1 (idx s).2 y.1 hc (heq ▸ hmemA)
      · rcases hnotC₀ (idx s) y.1 hc with ⟨hJ, r, j, hyeq⟩ | ⟨hK, _⟩
        · have hact := hactV_of_C (idx s) hJ r ⟨j.1 + 1, by omega⟩ (hyeq ▸ y.2)
          rw [hsymm_idx s] at hact
          have hv := hg_bp (idx s) hJ r ⟨j.1 + 1, by omega⟩
          rw [hsymm_idx s] at hv
          rw [hyeq, hv] at heq
          exact hnotP (r, ⟨j.1 + 1, by omega⟩) hact heq
        · exact Finset.disjoint_left.mp (hJsub 0).2.2 (eJ 0 s).2 hK
    · intro hU2 heq
      have ⟨hmemA, hnotP⟩ := hfresh s v 1 hU2
      change g (idx s) y.1 = ϕ 1 v at heq
      by_cases hc : y.1 ∈ C₀ (idx s).1
      · rw [hg_core (idx s) y.1 hc] at heq
        exact hA (idx s).1 (idx s).2 y.1 hc (heq ▸ hmemA)
      · rcases hnotC₀ (idx s) y.1 hc with ⟨hJ, r, j, hyeq⟩ | ⟨hK, _⟩
        · have hact := hactV_of_C (idx s) hJ r ⟨j.1 + 1, by omega⟩ (hyeq ▸ y.2)
          rw [hsymm_idx s] at hact
          have hv := hg_bp (idx s) hJ r ⟨j.1 + 1, by omega⟩
          rw [hsymm_idx s] at hv
          rw [hyeq, hv] at heq
          exact hnotP (r, ⟨j.1 + 1, by omega⟩) hact heq
        · exact Finset.disjoint_left.mp (hJsub 0).2.2 (eJ 0 s).2 hK

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1.H1 := by
  rintro ⟨μA, hμA, hμA1, stageA⟩ orient parityFix stageCF
  obtain ⟨α, μ, hα0, hα1, hμ0, hμ1, stageCF_p0⟩ := stageCF μA hμA hμA1
  refine ⟨α, μ, hα0, hα1, hμ0, hμ1, fun p₀ hp₀ => ?_⟩
  obtain ⟨qA, hqA, stageCF_pA⟩ := stageCF_p0 p₀ hp₀
  obtain ⟨pA, hpA, stageA_pA⟩ := stageA (min qA (1 / 2)) (lt_min hqA (by norm_num))
  have hpAq : pA ∈ Set.Ioo 0 qA := ⟨hpA.1, lt_of_lt_of_le hpA.2 (min_le_left _ _)⟩
  have hpA_half : pA < 1 / 2 := lt_of_lt_of_le hpA.2 (min_le_right _ _)
  obtain ⟨p, hp, stageCF_he⟩ := stageCF_pA pA hpAq
  refine ⟨p, hp, fun h ε hε => ?_⟩
  obtain ⟨hA, εA, hεA, stageCF_n⟩ := stageCF_he h ε hε
  let ε' : ℝ := min εA (1 / 100)
  have hε'_pos : 0 < ε' := lt_min hεA (by norm_num)
  have hε'_le : ε' ≤ εA := min_le_left _ _
  have hε'_hun : ε' ≤ 1 / 100 := min_le_right _ _
  obtain ⟨c, hc, stageA_n⟩ := stageA_pA hA ε' hε'_pos
  let αB : ℝ := (98 / 100 : ℝ) * (μA * pA / 2)
  have hαB_pos : 0 < αB := by have := hpA.1; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [stageA_n, stageCF_n, eventually_ge_atTop (max 3000 (Nat.ceil (10 / αB) + 1))]
    with n hbuild hcf hn
  have hn3000 : 3000 ≤ n := le_trans (le_max_left _ _) hn
  have hnα : (10 / αB) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (10 / αB) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  dsimp only
  intro T J K hT hJdisj hJall_hyp hK hKcard hKleaves
  let Jall : Finset ℕ := J 0 ∪ J 1 ∪ J 2
  have hJ_card : ∀ i : Fin 3, #(J i) = n / 3000 := fun i => (hJall_hyp i).2.1
  have hJall_card : #Jall = 3 * (n / 3000) := by
    have hd01 : Disjoint (J 0) (J 1) := hJdisj 0 1 (by decide)
    have hd012 : Disjoint (J 0 ∪ J 1) (J 2) :=
      Finset.disjoint_union_left.mpr ⟨hJdisj 0 2 (by decide), hJdisj 1 2 (by decide)⟩
    dsimp only [Jall]
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      hJ_card 0, hJ_card 1, hJ_card 2]
    omega
  have hJpaths_all : ∀ k : Jall, ∃ bp : Fin (n / 1000) × Fin 12 → Fin k,
      Injective bp ∧ ∀ t (j : Fin 10), (T k).neighborFinset (bp (t, j.succ.castSucc)) =
        {bp (t, j.castSucc.castSucc), bp (t, j.succ.succ)} := by
    intro k
    have hk := k.2
    simp only [Jall, mem_union] at hk
    rcases hk with (h0 | h1) | h2
    · exact (hJall_hyp 0).2.2.2 k.1 h0
    · exact (hJall_hyp 1).2.2.2 k.1 h1
    · exact (hJall_hyp 2).2.2.2 k.1 h2
  let bp : ∀ k : Jall, Fin (n / 1000) × Fin 12 → Fin k := fun k => Classical.choose (hJpaths_all k)
  have hbp_all : ∀ k : Jall, Injective (bp k) ∧
      ∀ t (j : Fin 10), (T k).neighborFinset (bp k (t, j.succ.castSucc)) =
        {bp k (t, j.castSucc.castSucc), bp k (t, j.succ.succ)} :=
    fun k => Classical.choose_spec (hJpaths_all k)
  have hKdata : ∀ k : K, ∃ (L P : Fin 2 → Fin k),
      L 0 ≠ L 1 ∧ P 0 ≠ L 1 ∧ ∀ b z, (T k).Adj (L b) z ↔ z = P b := by
    intro k
    obtain ⟨x, y, px, py, hxy, hpxy, hnx, hny⟩ := hKleaves k.1 k.2
    refine ⟨fun b => if b = 0 then x else y, fun b => if b = 0 then px else py, hxy, hpxy, ?_⟩
    intro b z
    fin_cases b
    · simpa [SimpleGraph.mem_neighborFinset] using
        (show z ∈ (T k).neighborFinset x ↔ z = px by rw [hnx, mem_singleton])
    · simpa [SimpleGraph.mem_neighborFinset] using
        (show z ∈ (T k).neighborFinset y ↔ z = py by rw [hny, mem_singleton])
  let LK : ∀ k : K, Fin 2 → Fin k := fun k => Classical.choose (hKdata k)
  let PK : ∀ k : K, Fin 2 → Fin k := fun k => Classical.choose (Classical.choose_spec (hKdata k))
  have hLP : ∀ k : K, LK k 0 ≠ LK k 1 ∧ PK k 0 ≠ LK k 1 ∧
      ∀ b z, (T k).Adj (LK k b) z ↔ z = PK k b :=
    fun k => Classical.choose_spec (Classical.choose_spec (hKdata k))
  obtain ⟨m₀, hm₀, core, H_A, A, Δ, M, t, hcore_inj, hcore_disj, hH_free, hA_out,
    hHedges, hΔ1, hM1, ht0, ht_up, hbudget, hparLoad, hpairMargin,
    hKslot, hHqrAll, hJAqr, hdemqr, hpairdem⟩ :=
    hbuild T J K bp LK PK hT hJdisj
      (fun i => ⟨(hJall_hyp i).1, (hJall_hyp i).2.1, (hJall_hyp i).2.2.1⟩)
      hbp_all hK hKcard hLP
  dsimp only at hcore_inj hcore_disj hH_free hA_out hparLoad hKslot hHqrAll hJAqr hdemqr hpairdem
  let u : ℕ := n / 3000
  have hu_pos : 0 < u := by dsimp [u]; omega
  let eJ : ∀ i : Fin 3, Fin u ≃ J i := fun i =>
    (Fin.castOrderIso (hJ_card i).symm).toEquiv.trans (J i).equivFin.symm
  let toJall : Fin 3 × Fin u → Jall := fun ⟨i, s⟩ => ⟨(eJ i s).1, by
    have hk := (eJ i s).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hk)
    · exact mem_union_left _ (mem_union_right _ hk)
    · exact mem_union_right _ hk⟩
  have htoJall_inj : Injective toJall := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    have hval : (eJ i₁ s₁).1 = (eJ i₂ s₂).1 := congrArg Subtype.val heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hJdisj i₁ i₂ hne) (eJ i₁ s₁).2 (hval ▸ (eJ i₂ s₂).2)
    subst hi
    exact Prod.ext rfl ((eJ i₁).injective (Subtype.ext hval))
  have htoJall_surj : Surjective toJall := by
    rintro ⟨k, hk⟩
    simp only [Jall, mem_union] at hk
    rcases hk with (h0 | h1) | h2
    · exact ⟨(0, (eJ 0).symm ⟨k, h0⟩), Subtype.ext (by simp [toJall])⟩
    · exact ⟨(1, (eJ 1).symm ⟨k, h1⟩), Subtype.ext (by simp [toJall])⟩
    · exact ⟨(2, (eJ 2).symm ⟨k, h2⟩), Subtype.ext (by simp [toJall])⟩
  let eqJall : Fin 3 × Fin u ≃ Jall := Equiv.ofBijective toJall ⟨htoJall_inj, htoJall_surj⟩
  let b (k : Jall) (r : Fin m₀) (j : Fin 12) : Fin k := bp k (⟨r.1, by omega⟩, j)
  let bp' (k : Jall) (q : Fin m₀ × Fin 12) : Fin k := b k q.1 q.2
  have hbp'_all : ∀ k : Jall, Injective (bp' k) ∧
      ∀ r (j : Fin 10), (T k).neighborFinset (bp' k (r, j.succ.castSucc)) =
        {bp' k (r, j.castSucc.castSucc), bp' k (r, j.succ.succ)} := by
    intro k
    refine ⟨?_, fun r j => (hbp_all k).2 ⟨r.1, by omega⟩ j⟩
    intro q₁ q₂ heq
    have h := (hbp_all k).1 heq
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  let C₀ (k : ℕ) : Set (Fin k) :=
    {x | (∀ h : k ∈ Jall, ∀ (r : Fin m₀) (j : Fin 10), x ≠ b ⟨k, h⟩ r ⟨j.1 + 1, by omega⟩) ∧
      ∀ h : k ∈ K, ∀ s, x ≠ LK ⟨k, h⟩ s}
  let pK (s : K × Fin 2) : Fin n := core s.1 (PK s.1 s.2)
  let ep (q : Fin 3 × Fin u) (z : Fin m₀ × Fin 2) : Fin n :=
    if z.2 = 0 then core (toJall q).1 (b (toJall q) z.1 0)
    else core (toJall q).1 (b (toJall q) z.1 11)
  have hep_card : ∀ (q : Fin 3 × Fin u) (x : Fin n),
      (univ.filter fun z : Fin m₀ × Fin 2 => ep q z = x).card =
      (univ.filter fun r : Fin m₀ => core (toJall q).1 (b (toJall q) r 0) = x).card +
      (univ.filter fun r : Fin m₀ => core (toJall q).1 (b (toJall q) r 11) = x).card := by
    intro q x
    simp_rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
    simp [ep]
  let AJ (q : Fin 3 × Fin u) : Finset (Fin n) := A (toJall q).1
  let AK (k : K) : Finset (Fin n) := A k.1
  let dem (x : Fin n) : ℕ :=
    ∑ q : Fin 3 × Fin u, (univ.filter fun z : Fin m₀ × Fin 2 => ep q z = x).card
  let w₁ (v x : Fin n) : ℝ :=
    ((univ.filter fun s : K × Fin 2 => pK s = x ∧ v ∈ AK s.1).card : ℝ)
  let w₂ (x y z : Fin n) : ℝ :=
    ((univ.filter fun s : K × Fin 2 => pK s = z ∧ x ∈ AK s.1 ∧ y ∈ AK s.1).card : ℝ)
  let Lpair (pair : K × K) : Finset (Fin n) := AK pair.1 ∩ AK pair.2
  have hparLoad' : ∀ x : Fin n, (univ.filter fun s : K × Fin 2 => pK s = x).card ≤ Δ := by
    intro x
    have h1 := hparLoad x
    rw [filter_card_eq_card (s := univ.filter fun s : K × Fin 2 => pK s = x)
      (fun s => by simp only [mem_filter, mem_univ, true_and, pK])] at h1
    exact h1
  have hw₁_bound : ∀ v x, 0 ≤ w₁ v x ∧ w₁ v x ≤ (Δ : ℝ) := by
    intro v x; dsimp only [w₁]; refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Finset.card_le_card (show (univ.filter fun s : K × Fin 2 =>
      pK s = x ∧ v ∈ AK s.1) ⊆ univ.filter fun s : K × Fin 2 => pK s = x from
      fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩)).trans (hparLoad' x)
  have hw₂_bound : ∀ x y z, 0 ≤ w₂ x y z ∧ w₂ x y z ≤ (Δ : ℝ) := by
    intro x y z; dsimp only [w₂]; refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Finset.card_le_card (show (univ.filter fun s : K × Fin 2 =>
      pK s = z ∧ x ∈ AK s.1 ∧ y ∈ AK s.1) ⊆ univ.filter fun s : K × Fin 2 => pK s = z from
      fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩)).trans (hparLoad' z)
  have hbudget' : ((n + n ^ 2 + Fintype.card (K × K) * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1 := by
    simpa [Fintype.card_prod, Fintype.card_coe, sq] using hbudget
  obtain ⟨D, hDasym, hDcover, hDw₁, hDw₂, hDL⟩ :=
    orient n (K × K) H_A (Δ : ℝ) w₁ w₂ Lpair t (by exact_mod_cast hΔ1) ht0
      hw₁_bound hw₂_bound hbudget'
  let dpar (x : Fin n) : ℕ := (univ.filter fun s : K × Fin 2 => pK s = x).card
  let O : Finset (Fin n) := univ.filter fun x : Fin n => Odd (H_A.degree x + dpar x + dem x)
  have hO_even : Even O.card := by
    apply even_card_filter_odd
    have hsum1 : ∑ x : Fin n, H_A.degree x = 2 * H_A.edgeFinset.card :=
      H_A.sum_degrees_eq_twice_card_edges
    have hsum2 : ∑ x : Fin n, dpar x = 2 * K.card := by
      have := Finset.card_eq_sum_card_fiberwise (f := pK) (s := (univ : Finset (K × Fin 2)))
        (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
      simpa [dpar, Fintype.card_prod, Fintype.card_coe, mul_comm] using this.symm
    have hsum3 : ∑ x : Fin n, dem x = 2 * (3 * u * m₀) := by
      dsimp only [dem]
      rw [Finset.sum_comm]
      have hinner : ∀ q : Fin 3 × Fin u,
          ∑ x : Fin n, (univ.filter fun z : Fin m₀ × Fin 2 => ep q z = x).card = 2 * m₀ := by
        intro q
        have hfib := Finset.card_eq_sum_card_fiberwise (f := ep q) (s := (univ : Finset (Fin m₀ × Fin 2)))
          (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
        simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hfib.symm
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      ring
    simp only [Finset.sum_add_distrib, hsum1, hsum2, hsum3]
    exact ⟨H_A.edgeFinset.card + K.card + 3 * u * m₀, by ring⟩
  have hn_le_2K : (n : ℝ) ≤ (2 * K.card : ℝ) := by
    have : n ≤ 2 * K.card := by omega
    exact_mod_cast this
  have hα10 : 10 ≤ αB * (2 * Fintype.card K : ℝ) := by
    have h1 : 10 ≤ αB * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hαB_pos).mp hnα
    simp only [Fintype.card_coe]
    nlinarith only [h1, hn_le_2K, hαB_pos]
  have hΔroom : 5 * Δ + 2 ≤ 2 * Fintype.card K - n := by
    have hp0 : 0 < pA := hpA.1
    have hpm : pA ^ 2 * μA ^ 2 ≤ 1 / 4 := by
      have h1 : pA ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hp0, hpA_half]
      have h2 : μA ^ 2 ≤ 1 := by nlinarith only [hμA, hμA1]
      nlinarith only [h1, h2, hp0]
    have h1e : 1 - ε' ≤ 1 := by linarith only [hε'_pos]
    have hup : ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpm0 : 0 ≤ pA ^ 2 * μA ^ 2 * (n : ℝ) := by positivity
      nlinarith only [hpairMargin, ht0, h1e, hpm, hn0, hpm0]
    have hnat : 16 * (2 * Δ + 2) ≤ n := by
      have hle : ((2 * Δ + 2 : ℕ) : ℝ) ≤ ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left (2 * Δ + 2) (K.card / M)
      have hreal : ((16 * (2 * Δ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hmul : ((16 * (2 * Δ + 2) : ℕ) : ℝ) = 16 * ((2 * Δ + 2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hmul]
        linarith only [hle, hup]
      exact_mod_cast hreal
    simp only [Fintype.card_coe]
    omega
  obtain ⟨hD_B1, hD_B2, hD_B3⟩ :=
    stage_B_orient_bounds (hA := hA) H_A D pK A hμA hμA1 hpA.1 hpA_half hε'_hun ht_up hKcard
      hpairMargin hDcover hDw₁ hDw₂ hDL
      (fun X hX1 hX2 => by
        have h1 := hKslot X hX1 hX2
        rw [filter_card_eq_card
          (s := univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H_A.Adj (pK s) x ∧ x ∈ A s.1)
          (fun s => by simp only [mem_filter, mem_univ, true_and, pK])] at h1
        exact h1)
      (fun X Y hYsub hX hY => by
        have h1 := hHqrAll X Y (hYsub.trans subset_union_right) (by omega)
        rw [filter_card_eq_card
          (s := univ.filter fun z => (∀ x ∈ X, H_A.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k)
          (fun z => by simp only [mem_filter, mem_univ, true_and])] at h1
        exact h1)
  obtain ⟨w, hw_memD, hw_tree, hw_uniq, hw_odd, hw_load⟩ :=
    parityFix n K D pK AK O αB Δ M hDasym
      (by simpa [Fintype.card_coe] using hKcard) hO_even hαB_pos hM1
      hα10 hparLoad' hΔroom hD_B1 hD_B2 hD_B3
  let EK : Finset (Sym2 (Fin n)) := univ.image fun s : K × Fin 2 => s(pK s, w s)
  have hEK_sub : EK ⊆ H_A.edgeFinset := by
    intro e he
    obtain ⟨s, _, rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (hDcover (pK s) (w s)).mp (Or.inl (hw_memD s).1)
  obtain ⟨hEK_card, hinc_eq⟩ := inc_card_of_oriented_edges D hDasym pK w
    (fun s => (hw_memD s).1) hw_uniq
  obtain ⟨R, hR_adj⟩ : ∃ R : SimpleGraph (Fin n), ∀ x y, R.Adj x y ↔ H_A.Adj x y ∧ s(x, y) ∉ EK :=
    ⟨{ Adj := fun x y => H_A.Adj x y ∧ s(x, y) ∉ EK
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
       loopless := ⟨fun _ h => H_A.ne_of_adj h.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  let inc (x : Fin n) : Finset (Fin n) := univ.filter fun y => s(x, y) ∈ EK
  obtain ⟨hRedge_sum, hRdeg_sum, hRfilt⟩ := deleted_graph_props H_A R EK hEK_sub hR_adj
  have hinc_le : ∀ x : Fin n, (inc x).card ≤ Δ + 2 * M + 1 := by
    intro x
    have h1 := hinc_eq x
    have h2 := hparLoad' x
    have h3 := hw_load x
    have h1' : (inc x).card = (univ.filter fun s : K × Fin 2 => pK s = x).card +
        (univ.filter fun s : K × Fin 2 => w s = x).card := h1
    omega
  have hRedges : R.edgeFinset.card = 33 * u * m₀ := by
    have hEK_card' : EK.card = 2 * K.card := by simpa [Fintype.card_coe] using hEK_card
    rw [hJall_card] at hHedges
    have hmul : 11 * (3 * (n / 3000)) * m₀ = 33 * u * m₀ := by dsimp [u]; ring
    omega
  have hRparity : ∀ x : Fin n, Even (R.degree x + dem x) := by
    intro x
    have hdeg : R.degree x + (inc x).card = H_A.degree x := hRdeg_sum x
    have hinc : (inc x).card = dpar x + (univ.filter fun s : K × Fin 2 => w s = x).card := hinc_eq x
    have hodd := hw_odd x
    have hmemO : x ∈ O ↔ Odd (H_A.degree x + dpar x + dem x) := by simp [O]
    rw [hmemO] at hodd
    have hdest_par : Even ((H_A.degree x + dpar x + dem x) +
        (univ.filter fun s : K × Fin 2 => w s = x).card) := by
      rw [Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hodd]
    have htot : H_A.degree x + dpar x + dem x +
        (univ.filter fun s : K × Fin 2 => w s = x).card =
        (R.degree x + dem x) + 2 * (inc x).card := by
      omega
    rw [htot, Nat.even_add] at hdest_par
    exact hdest_par.mpr (even_two_mul _)
  have hJall_disjK : Disjoint Jall K := by
    rw [Finset.disjoint_left]
    intro k hk hKk
    simp only [Jall, mem_union] at hk
    rcases hk with (h0 | h1) | h2
    · exact Finset.disjoint_left.mp (hJall_hyp 0).2.2.1 h0 hKk
    · exact Finset.disjoint_left.mp (hJall_hyp 1).2.2.1 h1 hKk
    · exact Finset.disjoint_left.mp (hJall_hyp 2).2.2.1 h2 hKk
  have hJall_memS : ∀ q : Fin 3 × Fin u, (toJall q).1 ∈ Set.Icc 2 n := by
    rintro ⟨i, s⟩
    have hk := mem_Icc.mp ((hJall_hyp i).1 (eJ i s).2)
    exact ⟨by dsimp [toJall]; omega, by dsimp [toJall]; omega⟩
  have hbp_core : ∀ (q : Fin 3 × Fin u) (r : Fin m₀),
      b (toJall q) r 0 ∈ C₀ (toJall q).1 ∧ b (toJall q) r 11 ∈ C₀ (toJall q).1 := by
    intro q r
    constructor
    · refine ⟨fun _ r' j' heq => ?_,
        fun hKk => False.elim (Finset.disjoint_left.mp hJall_disjK (toJall q).2 hKk)⟩
      have := (hbp_all (toJall q)).1 heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
    · refine ⟨fun _ r' j' heq => ?_,
        fun hKk => False.elim (Finset.disjoint_left.mp hJall_disjK (toJall q).2 hKk)⟩
      have := (hbp_all (toJall q)).1 heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
  have hep_ok : ∀ q : Fin 3 × Fin u, Injective (ep q) ∧ ∀ z, ep q z ∉ AJ q := by
    intro q
    constructor
    · rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ heq
      dsimp only [ep] at heq
      have ⟨h01, h111⟩ := hbp_core q r₁
      have ⟨h02, h112⟩ := hbp_core q r₂
      fin_cases b₁ <;> fin_cases b₂ <;> simp only at heq
      · have h1 := (hbp_all (toJall q)).1 (hcore_inj _ (hJall_memS q) h01 h02 heq)
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1
        exact Prod.ext (Fin.ext h1.1) rfl
      · have h1 := (hbp_all (toJall q)).1 (hcore_inj _ (hJall_memS q) h01 h112 heq)
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1; omega
      · have h1 := (hbp_all (toJall q)).1 (hcore_inj _ (hJall_memS q) h111 h02 heq)
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1; omega
      · have h1 := (hbp_all (toJall q)).1 (hcore_inj _ (hJall_memS q) h111 h112 heq)
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1
        exact Prod.ext (Fin.ext h1.1) rfl
    · rintro ⟨r, b'⟩
      have ⟨h0, h11⟩ := hbp_core q r
      fin_cases b'
      · exact hA_out _ (hJall_memS q) _ h0
      · exact hA_out _ (hJall_memS q) _ h11
  have hBpos : (0 : ℝ) ≤ ((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ) := by positivity
  have hR_qr : ∀ (X : Finset (Fin n)) (Y : Finset (Fin 3 × Fin u)), #X + #Y ≤ hA →
      |((univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card : ℝ) -
        pA ^ #X * μA ^ #Y * (n : ℝ)| ≤ εA * (pA ^ #X * μA ^ #Y * (n : ℝ)) := by
    intro X Y hXY
    let Y' : Finset ℕ := Y.image fun q => (toJall q).1
    have hY'card : Y'.card = Y.card :=
      Finset.card_image_of_injective Y (fun q₁ q₂ h => htoJall_inj (Subtype.ext h))
    have hY'sub : Y' ⊆ Jall ∪ K := by
      intro k hk; obtain ⟨q, _, rfl⟩ := mem_image.mp hk; exact mem_union_left _ (toJall q).2
    have hqr := hHqrAll X Y' hY'sub (by omega)
    rw [hY'card, filter_card_eq_card
      (s := univ.filter fun z => (∀ x ∈ X, H_A.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q)
      (fun z => by
        simp only [mem_filter, mem_univ, true_and, Y', mem_image, AJ]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun q hq => h2 (toJall q).1 ⟨q, hq, rfl⟩⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => by obtain ⟨q, hq, rfl⟩ := hk; exact h2 q hq⟩)] at hqr
    have ⟨hle, hge⟩ := hRfilt X (fun z => ∀ q ∈ Y, z ∈ AJ q)
    have hle' : (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card ≤
        (univ.filter fun z => (∀ x ∈ X, H_A.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card := by
      convert hle
    have hge' : (univ.filter fun z => (∀ x ∈ X, H_A.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card ≤
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card + ∑ x ∈ X, (inc x).card := by
      convert hge
    have hsum_le : ∑ x ∈ X, (inc x).card ≤ max 2 hA * (Δ + 2 * M + 1) := by
      calc ∑ x ∈ X, (inc x).card ≤ ∑ _x ∈ X, (Δ + 2 * M + 1) :=
            Finset.sum_le_sum fun x _ => hinc_le x
        _ = X.card * (Δ + 2 * M + 1) := by simp
        _ ≤ max 2 hA * (Δ + 2 * M + 1) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 0 ≤ pA ^ X.card * μA ^ Y.card * (n : ℝ) := by have := hpA.1; positivity
    apply stable_sub_near (h := ((univ.filter fun z => (∀ x ∈ X, H_A.Adj x z) ∧
      ∀ q ∈ Y, z ∈ AJ q).card : ℝ)) (B := (((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ)))
    · exact hqr.trans (mul_le_mul_of_nonneg_right hε'_le hpos)
    · exact_mod_cast hle'
    · have hnat : (univ.filter fun z => (∀ x ∈ X, H_A.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card ≤
          (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ q ∈ Y, z ∈ AJ q).card +
          max 2 hA * (Δ + 2 * M + 1) := hge'.trans (Nat.add_le_add_left hsum_le _)
      exact_mod_cast hnat
  have hJA_dem_est : ∀ (i : Fin 3) (X : Finset (Fin n)), #X ≤ hA →
      |((univ.filter fun s : Fin u => ∀ x ∈ X, x ∈ AJ (i, s)).card : ℝ) -
        μA ^ #X * (u : ℝ)| ≤ εA * (μA ^ #X * (u : ℝ)) ∧
      ∀ x : Fin n, |((∑ s : Fin u, if ∀ y ∈ X, y ∈ AJ (i, s) then
          (univ.filter fun z : Fin m₀ × Fin 2 => ep (i, s) z = x).card else 0 : ℕ) : ℝ) -
        μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)| ≤ εA * (μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)) := by
    intro i X hX
    constructor
    · have h1 := hJAqr i X hX
      have hcard_eq : (univ.filter fun s : Fin u => ∀ x ∈ X, x ∈ AJ (i, s)).card =
          (univ.filter fun k : J i => ∀ x ∈ X, x ∈ A k.1).card := by
        refine Finset.card_bij (fun s _ => eJ i s) ?_ ?_ ?_
        · intro s hs; simp only [mem_filter, mem_univ, true_and, AJ, toJall] at hs ⊢; exact hs
        · intro s₁ _ s₂ _ heq; exact (eJ i).injective heq
        · intro k hk; refine ⟨(eJ i).symm k, ?_, (eJ i).apply_symm_apply k⟩
          simp only [mem_filter, mem_univ, true_and, AJ, toJall, Equiv.apply_symm_apply] at hk ⊢
          exact hk
      rw [filter_card_eq_card (s := univ.filter fun k : J i => ∀ x ∈ X, x ∈ A k.1)
        (fun k => by simp only [mem_filter, mem_univ, true_and]), ← hcard_eq, hJ_card i] at h1
      have hpos : 0 ≤ μA ^ #X * (u : ℝ) := by positivity
      have h2 : ε' * (μA ^ #X * (u : ℝ)) ≤ εA * (μA ^ #X * (u : ℝ)) :=
        mul_le_mul_of_nonneg_right hε'_le hpos
      linarith only [h1, hBpos, h2]
    · intro x
      have h1 := hdemqr i x X hX
      have hsum_eq : (∑ s : Fin u, if ∀ y ∈ X, y ∈ AJ (i, s) then
            (univ.filter fun z : Fin m₀ × Fin 2 => ep (i, s) z = x).card else 0) =
          ∑ k : Jall, if k.1 ∈ J i ∧ ∀ y ∈ X, y ∈ A k.1 then
            ((univ.filter fun r : Fin m₀ => core k.1 (b k r 0) = x).card +
             (univ.filter fun r : Fin m₀ => core k.1 (b k r 11) = x).card) else 0 := by
        rw [← Fintype.sum_equiv eqJall
          (fun q : Fin 3 × Fin u => if (toJall q).1 ∈ J i ∧ ∀ y ∈ X, y ∈ AJ q then
            ((univ.filter fun r : Fin m₀ => core (toJall q).1 (b (toJall q) r 0) = x).card +
             (univ.filter fun r : Fin m₀ => core (toJall q).1 (b (toJall q) r 11) = x).card) else 0)
          _ (fun q => rfl)]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hmemi : (toJall (i, s)).1 ∈ J i := (eJ i s).2
          simp only [hmemi, true_and, hep_card]
        · intro i' _ hne
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : (toJall (i', s)).1 ∉ J i :=
            Finset.disjoint_left.mp (hJdisj i' i hne) (eJ i' s).2
          simp [hnot]
        · intro hi; exact absurd (mem_univ i) hi
      have h1' : |((∑ s : Fin u, if ∀ y ∈ X, y ∈ AJ (i, s) then
            (univ.filter fun z : Fin m₀ × Fin 2 => ep (i, s) z = x).card else 0 : ℕ) : ℝ) -
          μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)| + ((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ) ≤
          ε' * (μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)) := by
        rw [hJ_card i] at h1
        rw [hsum_eq]
        convert h1 using 1
        refine congrArg (fun z : ℕ => |(z : ℝ) - μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)| +
          ((max 2 hA : ℕ) : ℝ) * (Δ + 2 * M + 1 : ℕ)) ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.1 ∈ J i ∧ ∀ y ∈ X, y ∈ A k.1
        · rw [if_pos hk, if_pos hk]
          exact congrArg₂ (· + ·) (filter_card_eq_card (fun _ => by simp [b]))
            (filter_card_eq_card (fun _ => by simp [b]))
        · rw [if_neg hk, if_neg hk]
      have hpos : 0 ≤ μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ) := by positivity
      have h2 : ε' * (μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)) ≤
          εA * (μA ^ #X * (2 * u * m₀ : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hε'_le hpos
      linarith only [h1', hBpos, h2]
  have hpair_est : ∀ x y : Fin n, x ≠ y →
      (∑ q : Fin 3 × Fin u, ((univ.filter fun r : Fin m₀ => s(ep q (r, 0), ep q (r, 1)) = s(x, y)).card : ℝ)) ≤
        εA * pA ^ 2 * (n : ℝ) := by
    intro x y hxy
    have h1 := hpairdem x y hxy
    have hsum_eq : (∑ q : Fin 3 × Fin u,
        ((univ.filter fun r : Fin m₀ => s(ep q (r, 0), ep q (r, 1)) = s(x, y)).card : ℝ)) =
        ∑ k : Jall, ((univ.filter fun r : Fin m₀ =>
          s(core k.1 (b k r 0), core k.1 (b k r 11)) = s(x, y)).card : ℝ) := by
      refine Fintype.sum_equiv eqJall _ _ fun q => ?_
      congr 1
    rw [hsum_eq]
    have h1' : (∑ k : Jall, ((univ.filter fun r : Fin m₀ =>
        s(core k.1 (b k r 0), core k.1 (b k r 11)) = s(x, y)).card : ℝ)) ≤ ε' * pA ^ 2 * (n : ℝ) := by
      convert h1
    have hpos : 0 ≤ pA ^ 2 * (n : ℝ) := by have := hpA.1; positivity
    have hmul : ε' * pA ^ 2 * (n : ℝ) ≤ εA * pA ^ 2 * (n : ℝ) := by
      have : ε' * (pA ^ 2 * (n : ℝ)) ≤ εA * (pA ^ 2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hε'_le hpos
      linarith
    exact h1'.trans hmul
  obtain ⟨m, ϕ, L, U, si, sq, hm_ge, hu_near, hdisj_ϕ, hL_sub, hsq_all,
    hsq_edge, hsq_uniq, hanchor, hfresh, hdiv, hdivE, htypV, htypU⟩ :=
    hcf u m₀ R AJ ep rfl hRedges hep_ok
      (fun x => by convert hRparity x)
      (fun X Y hXY => by convert hR_qr X Y hXY)
      (fun i X hX => ⟨by convert (hJA_dem_est i X hX).1, fun x => by convert (hJA_dem_est i X hX).2 x⟩)
      (fun x y hxy => by convert hpair_est x y hxy)
  have hu_near' : |(u : ℝ) - α * (m : ℝ)| ≤ ε * (m : ℝ) := by
    have h1 : |(u : ℝ) - α * (m : ℝ)| ≤ ε * (α * (m : ℝ)) := hu_near
    have h2 : ε * (α * (m : ℝ)) ≤ ε * (m : ℝ) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hεm : 0 ≤ ε * (m : ℝ) := by nlinarith only [hε, hm0]
      nlinarith only [hα1, hεm]
    exact h1.trans h2
  obtain ⟨idx, C, f, a, b_anc, sl, hfull, hslots, hpacked, hLfree, hUFresh⟩ :=
    chest_partial_packing_assembly T J K hJdisj
      (fun i => ⟨(hJall_hyp i).1, hJ_card i, (hJall_hyp i).2.2.1⟩)
      hK (by omega) eJ bp' LK PK C₀ core H_A R L A w ϕ U si sq
      hbp'_all hLP (fun _ _ _ => Iff.rfl) hcore_inj hcore_disj hH_free hA_out
      (fun s => ⟨(hDcover (pK s) (w s)).mp (Or.inl (hw_memD s).1), (hw_memD s).2⟩)
      hw_tree hw_uniq
      (fun x y hxy =>
        let hh := (hR_adj x y).mp hxy
        ⟨hh.1, fun s heq => hh.2 (mem_image.mpr ⟨s, mem_univ _, heq.symm⟩)⟩)
      hL_sub
      (fun i s r => by
        have ⟨h0, h11⟩ := (hsq_all (i, s)).1 r
        exact ⟨by simpa [ep] using h0, by simpa [ep] using h11⟩)
      (fun q z hact h0 h11 => (hsq_all q).2.1 z (fun ⟨⟨h1, h2⟩, h3⟩ => hact ⟨h1, h2, h3⟩) h0 h11)
      (fun q z₁ hz₁ z₂ hz₂ heq =>
        (hsq_all q).2.2 (fun ⟨⟨h1, h2⟩, h3⟩ => hz₁ ⟨h1, h2, h3⟩)
          (fun ⟨⟨h1, h2⟩, h3⟩ => hz₂ ⟨h1, h2, h3⟩) heq)
      (fun z hz => hsq_edge z (fun ⟨⟨h1, h2⟩, h3⟩ => hz ⟨h1, h2, h3⟩))
      (fun z₁ hz₁ z₂ hz₂ heq =>
        hsq_uniq (fun ⟨⟨h1, h2⟩, h3⟩ => hz₁ ⟨h1, h2, h3⟩)
          (fun ⟨⟨h1, h2⟩, h3⟩ => hz₂ ⟨h1, h2, h3⟩) heq)
      hanchor
      (fun s v b' hb =>
        let ⟨h1, h2⟩ := hfresh s v b' hb
        ⟨h1, fun z hz => h2 z (fun ⟨⟨ha, hb'⟩, hc⟩ => hz ⟨ha, hb', hc⟩)⟩)
  exact ⟨m, u, ϕ 0, ϕ 1, idx, C, f, L, U, a, b_anc, sl,
    hm_ge, hu_pos, hu_near', hdisj_ϕ, hfull, hslots, hpacked, hLfree, hUFresh,
    hdiv, hdivE, htypV, htypU⟩

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1
