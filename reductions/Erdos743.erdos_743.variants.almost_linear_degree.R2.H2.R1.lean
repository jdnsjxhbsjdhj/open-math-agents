import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2

-- Credit: @bigdegenenergy

/-!
Bare-path packing (Theorem 10 of Allen, Böttcher, Clemens, Hladký, Piguet and Taraz,
arXiv:2106.11720v3), split at the Stage F / Stage G boundary (the chest and diamond
core-decomposition boundary of Proposition 14 and Lemma 38).

* `H3` performs the deterministic combinatorial preparation of the input tree family:
  a partition of `J` into three equal disjoint reserves `J 0, J 1, J 2`, exact
  interior-neighborhood characterizations of the twelve-vertex bare paths, and
  explicit leaf-parent data for the parity family `K`.
* `H1` prepares the partial core packing, host vertex pairing `(ϕ₀, ϕ₁)`, leftover
  graph `L`, and six-color chest `(L.comap ϕ₀, L.comap ϕ₁, G, U 0, U 1, U 2)` on
  `(Fin m, Fin u)` (Stages A through F of arXiv:2106.11720v3), with omitted three-edge
  bare paths anchored at `(ϕ₀ v, ϕ₁ v)` and encoded via the bijection `sl`, satisfying
  exact divisibility and common-neighborhood typicality.
* `H2` is the pure graph-theoretic diamond core-decomposition theorem for a divisible
  typical six-color chest (Stage G, Proposition 14 / Lemma 38 of arXiv:2106.11720v3),
  independent of the guest trees.

`main` wires the three steps together via the deterministic surgery theorem
`packing_of_diamond_decomposition`.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1

open Filter Finset SimpleGraph
open scoped Classical

/-- Prepare the partial core packing, host vertex pairing, omitted three-edge bare-path
anchors, and the divisible typical six-color chest (Stages A through F). -/
def H1 : Prop :=
  ∃α μ:ℝ,0<α∧α≤1∧0<μ∧μ≤1/2∧∀p₀>(0:ℝ),∃p∈Set.Ioo 0 p₀,∀(h:ℕ)(ε:ℝ),0<ε→∃c>(0:ℝ),∀ᶠ n:ℕ in atTop,
  let S:=Set.Icc 2 n;∀(T:(k:ℕ)→SimpleGraph (Fin k))(J:Fin 3→Finset ℕ)(K:Finset ℕ),let nb k:=(T k).neighborFinset;
  (∀k∈S,(T k).IsTree∧((T k).maxDegree:ℝ)≤c*n/Real.log n)→(∀i j,i≠j→Disjoint (J i) (J j))→
  (∀i,J i⊆Icc ((n+3)/4) (n/2)∧#(J i)=n/3000∧Disjoint (J i) K∧∀k∈J i,∃bp:Fin (n/1000)×Fin 12→Fin k,
  Function.Injective bp∧∀t(j:Fin 10),nb k (bp (t,j.succ.castSucc))={bp (t,j.castSucc.castSucc),bp (t,j.succ.succ)})→
  K⊆Icc 3 (3*n/4)→4*n≤3*(2*#K)→(∀k∈K,∃x y px py:Fin k,x≠y∧px≠y∧nb k x={px}∧nb k y={py})→
  ∃(m u:ℕ)(ϕ₀ ϕ₁:Fin m↪Fin n)(idx:Fin u↪S)(C:(k:S)→Set (Fin k))(f:(k:S)→C k↪Fin n)(L:SimpleGraph (Fin n))
  (U:Fin 3→Fin m→Fin u→Prop)(a b:(s:Fin u)→{v//U 0 v s}→C (idx s))(sl:(s:Fin u)→{v//U 0 v s}×Bool≃{w//w∉C (idx s)}),
  let H(k:S):=((T k).induce (C k)).map (f k);let q:=p*m/u;let N {β}[Fintype β](P:β→Prop):=#(univ.filter P);
  let rV:=![fun x y=>L.Adj (ϕ₀ x) (ϕ₀ y),fun x y=>L.Adj (ϕ₁ x) (ϕ₁ y),
  fun x y=>x≠y∧L.Adj (ϕ₀ x) (ϕ₁ y),fun x y=>y≠x∧L.Adj (ϕ₀ y) (ϕ₁ x)];
  n/4 ≤ m ∧ 0<u∧|(u:ℝ)-α*m|≤ε*m∧(∀x y,ϕ₀ x≠ϕ₁ y)∧(∀k:S,k∉Set.range idx→∀w,w∈C k)∧
  (∀s v,let x:=(sl s (v,false)).1;let y:=(sl s (v,true)).1;f (idx s) (a s v)=ϕ₀ v.1∧
  f (idx s) (b s v)=ϕ₁ v.1∧nb (idx s) x⊆{(a s v).1,y}∧nb (idx s) y⊆{x,(b s v).1})∧
  (∀k l:S,k.1<l.1→Disjoint (H k).edgeSet (H l).edgeSet)∧(∀k x y,L.Adj x y→¬(H k).Adj x y)∧
  (∀s v y,(U 1 v s→f (idx s) y≠ϕ₀ v)∧(U 2 v s→f (idx s) y≠ϕ₁ v))∧
  (∀v,N (rV 0 v)=N (U 0 v)+N (rV 2 v)∧N (rV 1 v)=N (U 0 v)+N (rV 3 v))∧(∑v,N (rV 2 v))=∑v,N (U 0 v)∧
  (∀(s:Fin 4→Finset (Fin m))(t:Fin 3→Finset (Fin u)),(∑i,#(s i))+(∑j,#(t j))≤h→Disjoint (t 0) (t 1∪t 2)→
  let ev:=(2*p)^(#(s 0)+#(s 1))*p^(#(s 2)+#(s 3))*q^#(t 0)*μ^(#(t 1)+#(t 2))*m;
  |((N (fun w=>(∀i,∀x∈s i,rV i w x)∧(∀j,∀r∈t j,U j w r)):ℝ)-ev)|≤ε*ev)∧
  (∀s:Fin 3→Finset (Fin m),(∑i,#(s i))≤h→Disjoint (s 0) (s 1∪s 2)→
  let eu:=q^#(s 0)*μ^(#(s 1)+#(s 2))*u;|((N (fun r=>∀j,∀v∈s j,U j v r):ℝ)-eu)|≤ε*eu)

/-- Diamond core-decomposition of a divisible typical six-color chest (Stage G,
Proposition 14 / Lemma 38 of Allen et al., arXiv:2106.11720v3). -/
def H2 : Prop :=
  ∀α μ:ℝ,0<α→α≤1→0<μ→μ≤1/2→∃p₀>(0:ℝ),∀p∈Set.Ioo 0 p₀,∃(h:ℕ)(ε:ℝ),0<ε∧∀ᶠ m:ℕ in atTop,
  ∀(u:ℕ)(B R:SimpleGraph (Fin m))(G:Fin m→Fin m→Prop)(U:Fin 3→Fin m→Fin u→Prop),
  let N {β}[Fintype β](P:β→Prop):=#(univ.filter P);let q:=p*m/u;
  let rV:=![B.Adj,R.Adj,G,fun x y=>G y x];
  0<u→|(u:ℝ)-α*m|≤ε*m→(∀v,¬G v v)→(∀v s,U 0 v s→¬U 1 v s∧¬U 2 v s)→
  (∀v,N (rV 0 v)=N (U 0 v)+N (rV 2 v)∧N (rV 1 v)=N (U 0 v)+N (rV 3 v))→
  (∑v,N (rV 2 v))=∑v,N (U 0 v)→
  (∀(s:Fin 4→Finset (Fin m))(t:Fin 3→Finset (Fin u)),(∑i,#(s i))+(∑j,#(t j))≤h→
  Disjoint (t 0) (t 1∪t 2)→let ev:=(2*p)^(#(s 0)+#(s 1))*p^(#(s 2)+#(s 3))*q^#(t 0)*μ^(#(t 1)+#(t 2))*m;
  |((N (fun w=>(∀i,∀x∈s i,rV i w x)∧(∀j,∀r∈t j,U j w r)):ℝ)-ev)|≤ε*ev)→
  (∀s:Fin 3→Finset (Fin m),(∑i,#(s i))≤h→Disjoint (s 0) (s 1∪s 2)→
  let eu:=q^#(s 0)*μ^(#(s 1)+#(s 2))*u;|((N (fun r=>∀j,∀v∈s j,U j v r):ℝ)-eu)|≤ε*eu)→
  ∃v₁ v₂:{e:Fin m×Fin u//U 0 e.1 e.2}→Fin m,
    (∀e,B.Adj (v₁ e) e.1.1)∧(∀e,R.Adj (v₂ e) e.1.1)∧(∀e,G (v₁ e) (v₂ e))∧
    (∀e,U 1 (v₁ e) e.1.2)∧(∀e,U 2 (v₂ e) e.1.2)∧
    (∀e₁ e₂,s(v₁ e₁,e₁.1.1)=s(v₁ e₂,e₂.1.1)→e₁=e₂)∧
    (∀e₁ e₂,s(v₂ e₁,e₁.1.1)=s(v₂ e₂,e₂.1.1)→e₁=e₂)∧
    (∀e₁ e₂,v₁ e₁=v₁ e₂→v₂ e₁=v₂ e₂→e₁=e₂)∧
    (∀e₁ e₂,e₁.1.2=e₂.1.2→v₁ e₁=v₁ e₂→e₁=e₂)∧
    (∀e₁ e₂,e₁.1.2=e₂.1.2→v₂ e₁=v₂ e₂→e₁=e₂)

/-- Structural preparation for bare-path packing: partition of the bare-path family into
three disjoint reserves, exact interior-neighborhood characterization of all
twelve-vertex bare paths, and explicit leaf-parent data for the parity family. -/
def H3 : Prop :=
  ∀(n:ℕ)(T:(k:ℕ)→SimpleGraph (Fin k))(J K:Finset ℕ),
  1000≤n→(∀k∈Set.Icc 2 n,(T k).IsTree)→J⊆Icc ((n+3)/4) (n/2)→#J=n/1000→
  (∀k∈J,∃f:Fin (n/1000)×Fin 12→Fin k,Function.Injective f∧
    (∀t(j:Fin 11),(T k).Adj (f (t,j.castSucc)) (f (t,j.succ)))∧
    (∀t j,(T k).degree (f (t,j))=2))→
  K⊆Icc 3 (3*n/4)→Disjoint J K→4*n≤3*(2*#K)→
  (∀k∈K,∃x y:Fin k,x≠y∧(T k).degree x=1∧(T k).degree y=1∧¬(T k).Adj x y)→
  (∃Jp:Fin 3→Finset ℕ,(∀i j,i≠j→Disjoint (Jp i) (Jp j))∧∀i,Jp i⊆J∧#(Jp i)=n/3000)∧
  (∀k∈J,∃bp:Fin (n/1000)×Fin 12→Fin k,Function.Injective bp∧
    ∀t(j:Fin 10),(T k).neighborFinset (bp (t,j.succ.castSucc))={bp (t,j.castSucc.castSucc),bp (t,j.succ.succ)})∧
  (∀k∈K,∃x y px py:Fin k,x≠y∧px≠y∧(T k).neighborFinset x={px}∧(T k).neighborFinset y={py})

/-- Deterministic surgery theorem: a diamond core-decomposition completes every omitted
three-edge bare path into a full edge-disjoint vertex-injective tree packing. -/
theorem packing_of_diamond_decomposition {n m u : ℕ} {S : Set ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (ϕ₀ ϕ₁ : Fin m ↪ Fin n) (hdisj_ϕ : ∀ x y : Fin m, ϕ₀ x ≠ ϕ₁ y)
    (idx : Fin u ↪ S)
    (C : (k : S) → Set (Fin k))
    (f : (k : S) → C k ↪ Fin n)
    (L : SimpleGraph (Fin n)) (U : Fin 3 → Fin m → Fin u → Prop)
    (a b : (s : Fin u) → {v // U 0 v s} → C (idx s))
    (sl : (s : Fin u) → {v // U 0 v s} × Bool ≃ {w // w ∉ C (idx s)})
    (hfull : ∀ k : S, k ∉ Set.range idx → ∀ w : Fin k, w ∈ C k)
    (hslots : ∀ s v, f (idx s) (a s v) = ϕ₀ v.1 ∧ f (idx s) (b s v) = ϕ₁ v.1 ∧
      (T (idx s)).neighborFinset (sl s (v, false)).1 ⊆ {(a s v).1, (sl s (v, true)).1} ∧
      (T (idx s)).neighborFinset (sl s (v, true)).1 ⊆ {(sl s (v, false)).1, (b s v).1})
    (hpacked : ∀ k l : S, k.1 < l.1 →
      Disjoint (((T k).induce (C k)).map (f k)).edgeSet
               (((T l).induce (C l)).map (f l)).edgeSet)
    (hLfree : ∀ (k : S) x y, L.Adj x y → ¬ (((T k).induce (C k)).map (f k)).Adj x y)
    (hBlfresh : ∀ s v y, U 1 v s → f (idx s) y ≠ ϕ₀ v)
    (hPufresh : ∀ s v y, U 2 v s → f (idx s) y ≠ ϕ₁ v)
    (v₁ v₂ : {e : Fin m × Fin u // U 0 e.1 e.2} → Fin m)
    (hDB : ∀ e, L.Adj (ϕ₀ (v₁ e)) (ϕ₀ e.1.1))
    (hDR : ∀ e, L.Adj (ϕ₁ (v₂ e)) (ϕ₁ e.1.1))
    (hDG : ∀ e, v₁ e ≠ v₂ e ∧ L.Adj (ϕ₀ (v₁ e)) (ϕ₁ (v₂ e)))
    (hDBl : ∀ e, U 1 (v₁ e) e.1.2)
    (hDPu : ∀ e, U 2 (v₂ e) e.1.2)
    (hBdisj : ∀ e₁ e₂, s(v₁ e₁, e₁.1.1) = s(v₁ e₂, e₂.1.1) → e₁ = e₂)
    (hRdisj : ∀ e₁ e₂, s(v₂ e₁, e₁.1.1) = s(v₂ e₂, e₂.1.1) → e₁ = e₂)
    (hGdisj : ∀ e₁ e₂, v₁ e₁ = v₁ e₂ → v₂ e₁ = v₂ e₂ → e₁ = e₂)
    (hBldisj : ∀ e₁ e₂, e₁.1.2 = e₂.1.2 → v₁ e₁ = v₁ e₂ → e₁ = e₂)
    (hPudisj : ∀ e₁ e₂, e₁.1.2 = e₂.1.2 → v₂ e₁ = v₂ e₂ → e₁ = e₂) :
    Erdos743.IsPacking n S T := by
  classical
  let slotEdge (s : Fin u) (v : {v // U 0 v s}) :
      {e : Fin m × Fin u // U 0 e.1 e.2} := ⟨(v.1, s), v.2⟩
  let gIdx (s : Fin u) (w : Fin (idx s)) : Fin n :=
    if hw : w ∈ C (idx s) then
      f (idx s) ⟨w, hw⟩
    else
      match (sl s).symm ⟨w, hw⟩ with
      | (v, false) => ϕ₀ (v₁ (slotEdge s v))
      | (v, true) => ϕ₁ (v₂ (slotEdge s v))
  have hgIdx_core (s : Fin u) (w : C (idx s)) : gIdx s w.1 = f (idx s) w := by
    simp [gIdx, w.2]
  have hgIdx_x (s : Fin u) (v : {v // U 0 v s}) :
      gIdx s (sl s (v, false)).1 = ϕ₀ (v₁ (slotEdge s v)) := by
    have hnc : (sl s (v, false)).1 ∉ C (idx s) := (sl s (v, false)).2
    dsimp only [gIdx]
    rw [dif_neg hnc]
    have hinv : (sl s).symm ⟨(sl s (v, false)).1, hnc⟩ = (v, false) :=
      (sl s).symm_apply_apply (v, false)
    rw [hinv]
  have hgIdx_y (s : Fin u) (v : {v // U 0 v s}) :
      gIdx s (sl s (v, true)).1 = ϕ₁ (v₂ (slotEdge s v)) := by
    have hnc : (sl s (v, true)).1 ∉ C (idx s) := (sl s (v, true)).2
    dsimp only [gIdx]
    rw [dif_neg hnc]
    have hinv : (sl s).symm ⟨(sl s (v, true)).1, hnc⟩ = (v, true) :=
      (sl s).symm_apply_apply (v, true)
    rw [hinv]
  have hcover (s : Fin u) (w : Fin (idx s)) (hw : w ∉ C (idx s)) :
      (∃ v, w = (sl s (v, false)).1) ∨ (∃ v, w = (sl s (v, true)).1) := by
    rcases hp : (sl s).symm ⟨w, hw⟩ with ⟨v, b⟩
    have hback : sl s (v, b) = ⟨w, hw⟩ := by
      rw [← hp, Equiv.apply_symm_apply]
    cases b
    · exact Or.inl ⟨v, (congrArg Subtype.val hback).symm⟩
    · exact Or.inr ⟨v, (congrArg Subtype.val hback).symm⟩
  have hadj_x (s : Fin u) (v : {v // U 0 v s}) (w : Fin (idx s))
      (hw : (T (idx s)).Adj (sl s (v, false)).1 w) :
      w = (a s v).1 ∨ w = (sl s (v, true)).1 := by
    have hm : w ∈ (T (idx s)).neighborFinset (sl s (v, false)).1 :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
    have hmem := (hslots s v).2.2.1 hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hadj_y (s : Fin u) (v : {v // U 0 v s}) (w : Fin (idx s))
      (hw : (T (idx s)).Adj (sl s (v, true)).1 w) :
      w = (sl s (v, false)).1 ∨ w = (b s v).1 := by
    have hm : w ∈ (T (idx s)).neighborFinset (sl s (v, true)).1 :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
    have hmem := (hslots s v).2.2.2 hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hgIdx_inj (s : Fin u) : Function.Injective (gIdx s) := by
    intro w₁ w₂ heq
    by_cases h₁ : w₁ ∈ C (idx s) <;> by_cases h₂ : w₂ ∈ C (idx s)
    · rw [hgIdx_core s ⟨w₁, h₁⟩, hgIdx_core s ⟨w₂, h₂⟩] at heq
      exact congrArg Subtype.val ((f (idx s)).injective heq)
    · rcases hcover s w₂ h₂ with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [hgIdx_core s ⟨w₁, h₁⟩, hgIdx_x] at heq
        exact False.elim (hBlfresh s _ ⟨w₁, h₁⟩ (hDBl (slotEdge s v)) heq)
      · rw [hgIdx_core s ⟨w₁, h₁⟩, hgIdx_y] at heq
        exact False.elim (hPufresh s _ ⟨w₁, h₁⟩ (hDPu (slotEdge s v)) heq)
    · rcases hcover s w₁ h₁ with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [hgIdx_x, hgIdx_core s ⟨w₂, h₂⟩] at heq
        exact False.elim (hBlfresh s _ ⟨w₂, h₂⟩ (hDBl (slotEdge s v)) heq.symm)
      · rw [hgIdx_y, hgIdx_core s ⟨w₂, h₂⟩] at heq
        exact False.elim (hPufresh s _ ⟨w₂, h₂⟩ (hDPu (slotEdge s v)) heq.symm)
    · rcases hcover s w₁ h₁ with ⟨va, rfl⟩ | ⟨va, rfl⟩ <;>
      rcases hcover s w₂ h₂ with ⟨vb, rfl⟩ | ⟨vb, rfl⟩
      · rw [hgIdx_x, hgIdx_x] at heq
        have he : slotEdge s va = slotEdge s vb := hBldisj _ _ rfl (ϕ₀.injective heq)
        have hvab : va = vb := Subtype.ext (congrArg (fun z => z.1.1) he)
        rw [hvab]
      · rw [hgIdx_x, hgIdx_y] at heq
        exact False.elim (hdisj_ϕ _ _ heq)
      · rw [hgIdx_y, hgIdx_x] at heq
        exact False.elim (hdisj_ϕ _ _ heq.symm)
      · rw [hgIdx_y, hgIdx_y] at heq
        have he : slotEdge s va = slotEdge s vb := hPudisj _ _ rfl (ϕ₁.injective heq)
        have hvab : va = vb := Subtype.ext (congrArg (fun z => z.1.1) he)
        rw [hvab]
  let g (k : S) : Fin k → Fin n :=
    if hk : ∃ s : Fin u, idx s = k then
      fun w => gIdx (Classical.choose hk) ((Classical.choose_spec hk).symm ▸ w)
    else
      fun w => f k ⟨w, hfull k hk w⟩
  have hg_idx (s : Fin u) : g (idx s) = gIdx s := by
    funext w
    have hk : ∃ s' : Fin u, idx s' = idx s := ⟨s, rfl⟩
    dsimp only [g]
    rw [dif_pos hk]
    generalize_proofs hspec
    have hs : Classical.choose hk = s := idx.injective hspec.symm
    revert hspec
    rw [hs]
    intro _
    rfl
  have hg_nonidx (k : S) (hk : k ∉ Set.range idx) (w : Fin k) :
      g k w = f k ⟨w, hfull k hk w⟩ := by
    dsimp only [g]
    rw [dif_neg (show ¬ ∃ s, idx s = k from hk)]
  let old (k : S) := (((T k).induce (C k)).map (f k)).edgeSet
  let blueEdge (e : {e : Fin m × Fin u // U 0 e.1 e.2}) := s(ϕ₀ (v₁ e), ϕ₀ e.1.1)
  let redEdge (e : {e : Fin m × Fin u // U 0 e.1 e.2}) := s(ϕ₁ (v₂ e), ϕ₁ e.1.1)
  let greenEdge (e : {e : Fin m × Fin u // U 0 e.1 e.2}) := s(ϕ₀ (v₁ e), ϕ₁ (v₂ e))
  have classify (k : S) (e : Sym2 (Fin n)) (he : e ∈ ((T k).map (g k)).edgeSet) :
      e ∈ old k ∨ ∃ (s : Fin u) (v : {v // U 0 v s}), idx s = k ∧
        (e = blueEdge (slotEdge s v) ∨ e = redEdge (slotEdge s v) ∨
          e = greenEdge (slotEdge s v)) := by
    by_cases hk : ∃ s : Fin u, idx s = k
    · obtain ⟨s, rfl⟩ := hk
      rw [hg_idx s] at he
      induction e using Sym2.inductionOn with
      | _ u₁ u₂ =>
        obtain ⟨_, w₁, w₂, hadj, rfl, rfl⟩ := (map_adj' _ _ _ _).mp he
        by_cases h₁ : w₁ ∈ C (idx s)
        · by_cases h₂ : w₂ ∈ C (idx s)
          · left
            exact (map_adj _ _ _ _).mpr
              ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩, hadj, (hgIdx_core s ⟨w₁, h₁⟩).symm,
                (hgIdx_core s ⟨w₂, h₂⟩).symm⟩
          · rcases hcover s w₂ h₂ with ⟨v, rfl⟩ | ⟨v, rfl⟩
            · rcases hadj_x s v w₁ hadj.symm with hw1 | hw1
              · right
                refine ⟨s, v, rfl, Or.inl ?_⟩
                rw [hw1, hgIdx_x, hgIdx_core, (hslots s v).1]
                exact Sym2.eq_swap
              · exact False.elim ((sl s (v, true)).2 (hw1 ▸ h₁))
            · rcases hadj_y s v w₁ hadj.symm with hw1 | hw1
              · exact False.elim ((sl s (v, false)).2 (hw1 ▸ h₁))
              · right
                refine ⟨s, v, rfl, Or.inr (Or.inl ?_)⟩
                rw [hw1, hgIdx_y, hgIdx_core, (hslots s v).2.1]
                exact Sym2.eq_swap
        · rcases hcover s w₁ h₁ with ⟨v, rfl⟩ | ⟨v, rfl⟩
          · rcases hadj_x s v w₂ hadj with hw2 | hw2
            · right
              refine ⟨s, v, rfl, Or.inl ?_⟩
              rw [hw2, hgIdx_x, hgIdx_core, (hslots s v).1]
            · right
              refine ⟨s, v, rfl, Or.inr (Or.inr ?_)⟩
              rw [hw2, hgIdx_x, hgIdx_y]
          · rcases hadj_y s v w₂ hadj with hw2 | hw2
            · right
              refine ⟨s, v, rfl, Or.inr (Or.inr ?_)⟩
              rw [hw2, hgIdx_y, hgIdx_x]
              exact Sym2.eq_swap
            · right
              refine ⟨s, v, rfl, Or.inr (Or.inl ?_)⟩
              rw [hw2, hgIdx_y, hgIdx_core, (hslots s v).2.1]
    · left
      induction e using Sym2.inductionOn with
      | _ u₁ u₂ =>
        obtain ⟨_, w₁, w₂, hadj, rfl, rfl⟩ := (map_adj' _ _ _ _).mp he
        exact (map_adj _ _ _ _).mpr
          ⟨⟨w₁, hfull k hk w₁⟩, ⟨w₂, hfull k hk w₂⟩, hadj,
            (hg_nonidx k hk w₁).symm, (hg_nonidx k hk w₂).symm⟩
  have avoid_blue (k : S) (e : {e : Fin m × Fin u // U 0 e.1 e.2}) :
      blueEdge e ∉ old k := hLfree k _ _ (hDB e)
  have avoid_red (k : S) (e : {e : Fin m × Fin u // U 0 e.1 e.2}) :
      redEdge e ∉ old k := hLfree k _ _ (hDR e)
  have avoid_green (k : S) (e : {e : Fin m × Fin u // U 0 e.1 e.2}) :
      greenEdge e ∉ old k := hLfree k _ _ (hDG e).2
  refine ⟨g, ?_, ?_⟩
  · intro k
    by_cases hk : ∃ s : Fin u, idx s = k
    · obtain ⟨s, rfl⟩ := hk
      rw [hg_idx s]
      exact hgIdx_inj s
    · intro w₁ w₂ heq
      rw [hg_nonidx k hk w₁, hg_nonidx k hk w₂] at heq
      exact congrArg Subtype.val ((f k).injective heq)
  · intro k l hkl
    have hne : k ≠ l := fun h => (ne_of_lt hkl) (congrArg Subtype.val h)
    rw [Set.disjoint_left]
    intro e hek hel
    rcases classify k e hek with hk | ⟨sk, vk, rfl, hk⟩
    · rcases classify l e hel with hl | ⟨sl, vl, rfl, hl⟩
      · exact Set.disjoint_left.mp (hpacked k l hkl) hk hl
      · rcases hl with rfl | rfl | rfl
        · exact avoid_blue k _ hk
        · exact avoid_red k _ hk
        · exact avoid_green k _ hk
    · rcases classify l e hel with hl | ⟨sl, vl, rfl, hl⟩
      · rcases hk with rfl | rfl | rfl
        · exact avoid_blue l _ hl
        · exact avoid_red l _ hl
        · exact avoid_green l _ hl
      · rcases hk with rfl | rfl | rfl <;> rcases hl with h | h | h
        · have heq : s(v₁ (slotEdge sk vk), vk.1) = s(v₁ (slotEdge sl vl), vl.1) := by
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · dsimp only [slotEdge] at h1 h2
              rw [ϕ₀.injective h1, ϕ₀.injective h2]
            · dsimp only [slotEdge] at h1 h2
              rw [ϕ₀.injective h1, ϕ₀.injective h2, Sym2.eq_swap]
          have hse : slotEdge sk vk = slotEdge sl vl := hBdisj _ _ heq
          exact hne (congrArg idx (congrArg (fun z => z.1.2) hse))
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hdisj_ϕ _ _ h1
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hdisj_ϕ _ _ h2
          · exact hdisj_ϕ _ _ h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hdisj_ϕ _ _ h1.symm
        · have heq : s(v₂ (slotEdge sk vk), vk.1) = s(v₂ (slotEdge sl vl), vl.1) := by
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · dsimp only [slotEdge] at h1 h2
              rw [ϕ₁.injective h1, ϕ₁.injective h2]
            · dsimp only [slotEdge] at h1 h2
              rw [ϕ₁.injective h1, ϕ₁.injective h2, Sym2.eq_swap]
          have hse : slotEdge sk vk = slotEdge sl vl := hRdisj _ _ heq
          exact hne (congrArg idx (congrArg (fun z => z.1.2) hse))
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hdisj_ϕ _ _ h1.symm
          · exact hdisj_ϕ _ _ h2.symm
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hdisj_ϕ _ _ h2.symm
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hdisj_ϕ _ _ h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hse : slotEdge sk vk = slotEdge sl vl :=
              hGdisj _ _ (ϕ₀.injective h1) (ϕ₁.injective h2)
            exact hne (congrArg idx (congrArg (fun z => z.1.2) hse))
          · exact hdisj_ϕ _ _ h1

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2.H2 := by
  rintro ⟨α, μ, hα0, hα1, hμ0, hμ1, prepare⟩ decompose extract
  obtain ⟨p₀, hp₀, decompAt⟩ := decompose α μ hα0 hα1 hμ0 hμ1
  obtain ⟨p, hp, prepAt⟩ := prepare p₀ hp₀
  obtain ⟨h, ε, hε, decompN⟩ := decompAt p hp
  obtain ⟨c, hc, prepN⟩ := prepAt h ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp decompN
  refine ⟨c, hc, ?_⟩
  filter_upwards [prepN, eventually_ge_atTop (max 1000 (4 * M₀))] with n hprep hn
  intro T J K hT hJ hJcard hJpaths hK hJK hKcard _hlog hKleaves
  obtain ⟨⟨Jp, hJp_disj, hJp⟩, hJint, hKpar⟩ :=
    extract n T J K (le_trans (le_max_left _ _) hn)
      (fun k hk => (hT k hk).1) hJ hJcard hJpaths hK hJK hKcard hKleaves
  obtain ⟨m, u, ϕ₀, ϕ₁, idx, C, f, L, U, a, b, sl,
    hm_ge, hu_pos, hu_near, hdisj_ϕ, hfull, hslots, hpacked, hLfree,
    hFresh, hdiv, hdivE, htypV, htypU⟩ :=
    hprep T Jp K hT hJp_disj
      (fun i => ⟨(hJp i).1.trans hJ, (hJp i).2, Finset.disjoint_of_subset_left (hJp i).1 hJK,
        fun k hk => hJint k ((hJp i).1 hk)⟩)
      hK hKcard hKpar
  have hM_le : M₀ ≤ m := by
    have h4 : 4 * M₀ ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hUdisj : ∀ v s, U 0 v s → ¬ U 1 v s ∧ ¬ U 2 v s := by
    intro v s hvs
    exact ⟨fun h1 => (hFresh s v (a s ⟨v, hvs⟩)).1 h1 (hslots s ⟨v, hvs⟩).1,
      fun h2 => (hFresh s v (b s ⟨v, hvs⟩)).2 h2 (hslots s ⟨v, hvs⟩).2.1⟩
  obtain ⟨v₁, v₂, hDB, hDR, hDG, hDBl, hDPu, hBdisj, hRdisj, hGdisj, hBldisj, hPudisj⟩ :=
    hM₀ m hM_le u (L.comap ϕ₀) (L.comap ϕ₁) (fun x y => x ≠ y ∧ L.Adj (ϕ₀ x) (ϕ₁ y)) U
      hu_pos hu_near (fun v hv => hv.1 rfl) hUdisj hdiv hdivE htypV htypU
  exact packing_of_diamond_decomposition T ϕ₀ ϕ₁ hdisj_ϕ idx C f L U
    a b sl hfull hslots hpacked hLfree (fun s v y h => (hFresh s v y).1 h)
    (fun s v y h => (hFresh s v y).2 h) v₁ v₂ hDB hDR hDG hDBl hDPu
    hBdisj hRdisj hGdisj hBldisj hPudisj

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1
