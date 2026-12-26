import OMAReductions.R_arxiv_2504_16205_R1_H2_R1_H1_R2

-- Reduction arxiv-2504.16205.R1.H2.R1.H1.R2.H2.R1 of step arxiv-2504.16205.R1.H2.R1.H1.R2.H2
-- Credit: @detochenko

namespace OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2_H2_R1

open SimpleGraph

/-- A single cycle of pairs with a third matching of step s.
The steps 0, 1 and -1 have been removed. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r : ℕ) [NeZero r],
    3 ≤ r → Fintype.card V = 2*r →
    ∀ (L R : ZMod r → V) (s : ZMod r), s ≠ 0 → s ≠ 1 → s ≠ -1 →
      (∀ x, G.Adj (L x) (R x)) →
      (∀ x, G.Adj (L x) (R (x+1))) →
      (∀ x, G.Adj (L x) (R (x+s))) →
      (∀ v, ∃ x, L x = v ∨ R x = v) →
      ∀ y, ∃ w : G.Walk (L 0) (R y), w.IsPath ∧ ∀ v, v ∈ w.support

/-- Several cycles, each strictly longer in pairs than the number of cycles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r k : ℕ) [NeZero r],
    2 ≤ k → k < r → Fintype.card V = k*(2*r) →
    ∀ (l t : ℕ → ZMod r → V) (s : ZMod r),
      (∀ i < k, ∀ x, G.Adj (l i x) (t i x)) →
      (∀ i < k, ∀ x, G.Adj (l i x) (t i (x+1))) →
      (∀ i < k, ∀ x, G.Adj (l i x) (t (i+1) x)) →
      (∀ x, t k x = t 0 (x+s)) →
      (∀ v, ∃ i < k, ∃ x, l i x = v ∨ t i x = v) →
      ∀ j < k, ∀ y, ∃ w : G.Walk (l 0 0) (t j y), w.IsPath ∧ ∀ v, v ∈ w.support

/-- Only indices at and after the requested endpoint need the forward diagonal. -/
lemma ladder {V : Type} (G : SimpleGraph V) (L R : ℕ → V) (n i j : ℕ)
    (ij : i ≤ j) (jn : j < n) (rungs : ∀ k < n, G.Adj (L k) (R k))
    (up : ∀ k, j ≤ k → k+1 < n → G.Adj (L k) (R (k+1)))
    (down : ∀ k, k+1 < n → G.Adj (R k) (L (k+1))) :
    ∃ w : G.Walk (L i) (R j), w.support.length = 2*(n-i) ∧
      ∀ k, i ≤ k → k < n → L k ∈ w.support ∧ R k ∈ w.support := by
  by_cases last : i+1 = n
  · have e : j = i := by omega
    subst j
    refine ⟨.cons (rungs i jn) .nil, ?_, ?_⟩
    · simp only [Walk.support_cons, Walk.support_nil, List.length_cons, List.length_nil]
      omega
    intro k lo hi
    have : k = i := by omega
    subst k
    simp
  have hn : i+1 < n := by omega
  by_cases e : i = j
  · subst j
    obtain ⟨w, hw, all⟩ := ladder G L R n (i+1) (i+1) le_rfl hn rungs
      (fun k h => up k (by omega)) down
    refine ⟨.cons (up i le_rfl hn) (w.reverse.concat (down i hn).symm), ?_, ?_⟩
    · simp only [Walk.support_cons, Walk.support_concat, Walk.support_reverse,
        List.length_cons, List.length_append, List.length_reverse, List.length_nil, hw]
      omega
    intro k lo hi
    by_cases h : k = i
    · subst k
      simp
    · obtain ⟨a,b⟩ := all k (by omega) hi
      simp [a,b]
  · obtain ⟨w, hw, all⟩ := ladder G L R n (i+1) j (by omega) jn rungs up down
    refine ⟨.cons (rungs i (by omega)) (.cons (down i hn) w), ?_, ?_⟩
    · simp only [Walk.support_cons, List.length_cons, hw]
      omega
    intro k lo hi
    by_cases h : k = i
    · subst k
      simp
    · obtain ⟨a,b⟩ := all k (by omega) hi
      simp [a,b]
termination_by n-i

lemma simple {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (len : w.support.length = Fintype.card V)
    (all : ∀ v, v ∈ w.support) : w.IsPath := by
  classical
  have univ : w.support.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using all)
  have size : w.support.toFinset.card = w.support.length := by rw [univ, Finset.card_univ, len]
  rw [Walk.isPath_def]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (w.support : Multiset V))).mp size

lemma folded {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) [NeZero r]
    (card : Fintype.card V = 2*r) (L R : ZMod r → V)
    (diag : ∀ x, G.Adj (L x) (R x))
    (plus : ∀ x, G.Adj (L x) (R (x+1)))
    (minus : ∀ x, G.Adj (L x) (R (x + -1)))
    (all : ∀ v, ∃ x, L x = v ∨ R x = v) (y : ZMod r) :
    ∃ w : G.Walk (L 0) (R y), w.IsPath ∧ ∀ v, v ∈ w.support := by
  obtain ⟨w,len,cov⟩ := ladder G (fun i => L i) (fun i => R i) r 0 y.val
    (Nat.zero_le _) (ZMod.val_lt y) (fun k _ => diag k)
    (fun k _ _ => by simpa using plus k)
    (fun k _ => by simpa using (minus ((k : ZMod r)+1)).symm)
  have every (v : V) : v ∈ w.support := by
    obtain ⟨x,hx⟩ := all v
    have both := cov x.val (Nat.zero_le _) (ZMod.val_lt x)
    simp only [ZMod.natCast_zmod_val] at both
    rcases hx with rfl | rfl
    · exact both.1
    · exact both.2
  have path := simple w (by simpa [card] using len) every
  have ex : ∃ t : G.Walk (L (Nat.cast 0)) (R (Nat.cast y.val)),
      t.IsPath ∧ ∀ v, v ∈ t.support := ⟨w,path,every⟩
  rw [show (Nat.cast 0 : ZMod r) = 0 from Nat.cast_zero, show (Nat.cast y.val : ZMod r) = y from ZMod.natCast_zmod_val y] at ex
  exact ex

lemma largeOrder {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hc : S.card = 3) (ht : AddSubgroup.closure (S : Set (ZMod m)) = ⊤) :
    ∃ p ∈ S, 3 ≤ addOrderOf p := by
  by_contra! h
  let f : ZMod m →+ ZMod m := (2 : ℕ) • AddMonoidHom.id (ZMod m)
  have incl : AddSubgroup.closure (S : Set (ZMod m)) ≤ f.ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    have lo := addOrderOf_pos x
    have hi := h x hx
    have dvd : addOrderOf x ∣ 2 := by
      rcases (show addOrderOf x = 1 ∨ addOrderOf x = 2 by omega) with e | e <;> simp [e]
    change (2 : ℕ) • x = 0
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp dvd
  rw [ht] at incl
  have kill : (2 : ℕ) • (1 : ZMod m) = 0 := incl (show (1 : ZMod m) ∈ ⊤ from trivial)
  have dvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa [nsmul_eq_mul] using kill)
  have size := Finset.card_le_univ S
  rw [ZMod.card] at size
  have := Nat.le_of_dvd (by decide : 0 < 2) dvd
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16205.R1.H2.R1.H1.R2.lean
-- Adapted from @magnusbjorklof's short, with the opposite index inequality.
lemma longRows (one : H1) (many : H2) {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (a b c : ZMod m) (triple : S = {c,c+a,c+b})
    (gen : AddSubgroup.closure ({a,b} : Set (ZMod m)) = ⊤)
    (lo : 3 ≤ addOrderOf a) (hi : (AddSubgroup.zmultiples a).index < addOrderOf a) (ab : a ≠ b) (bn : b ≠ 0)
    (x y : ZMod m) :
    ∃ w : (SimpleGraph.fromRel fun a b : ZMod m × Fin 2 =>
        a.2 = 0 ∧ b.2 = 1 ∧ b.1 - a.1 ∈ S).Walk (x, 0) (y, 1),
        w.IsPath ∧ ∀ v, v ∈ w.support := by
  let r := addOrderOf a
  let k := (AddSubgroup.zmultiples a).index
  have : NeZero r := ⟨by unfold r; omega⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (AddSubgroup.zmultiples a).index_ne_zero_of_finite
  obtain ⟨size,f,s,fa,fs,cover⟩ := OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2.coords a b gen r k rfl rfl hk
  let G := SimpleGraph.fromRel fun a b : ZMod m × Fin 2 =>
    a.2 = 0 ∧ b.2 = 1 ∧ b.1 - a.1 ∈ S
  let l : ℕ → ZMod r → ZMod m × Fin 2 := fun i z => (x + (i • b + f z), 0)
  let t : ℕ → ZMod r → ZMod m × Fin 2 := fun i z => (x + (i • b + f z) + c, 1)
  have card : Fintype.card (ZMod m × Fin 2) = k*(2*r) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, size]
    ring
  have edge (i j : ℕ) (u v : ZMod r) (d : ZMod m) (hd : d ∈ S)
      (e : x + (j • b + f v) + c - (x + (i • b + f u)) = d) : G.Adj (l i u) (t j v) := by
    rw [SimpleGraph.fromRel_adj]
    refine ⟨by simp [l,t], Or.inl ⟨rfl,rfl,?_⟩⟩
    exact e.symm ▸ hd
  have h0 (i : ℕ) (_ : i < k) (u : ZMod r) : G.Adj (l i u) (t i u) :=
    edge i i u u c (by simp [triple]) (by abel)
  have h1 (i : ℕ) (_ : i < k) (u : ZMod r) : G.Adj (l i u) (t i (u+1)) :=
    edge i i u (u+1) (c+a) (by simp [triple]) (by rw [map_add, fa]; abel)
  have hv (i : ℕ) (_ : i < k) (u : ZMod r) : G.Adj (l i u) (t (i+1) u) :=
    edge i (i+1) u u (c+b) (by simp [triple]) (by rw [succ_nsmul]; abel)
  have wrap (u : ZMod r) : t k u = t 0 (u+s) := by
    simp only [t,map_add,fs,zero_smul,zero_add,add_comm (f u)]
  have right (v : ZMod m) : ∃ i < k, ∃ u, t i u = (v,1) := by
    obtain ⟨i,hi,u,hu⟩ := cover (v-c-x)
    exact ⟨i,hi,u,by simp only [t,hu,add_sub_cancel,sub_add_cancel]⟩
  have all (v : ZMod m × Fin 2) : ∃ i < k, ∃ u, l i u = v ∨ t i u = v := by
    obtain ⟨v,j⟩ := v
    fin_cases j
    · obtain ⟨i,hi,u,hu⟩ := cover (v-x)
      exact ⟨i,hi,u,Or.inl (by simp only [l,hu,add_sub_cancel]; rfl)⟩
    · obtain ⟨i,hi,u,hu⟩ := right v
      exact ⟨i,hi,u,Or.inr hu⟩
  obtain ⟨j,hj,u,hu⟩ := right y
  have path : ∃ w : G.Walk (l 0 0) (t j u), w.IsPath ∧ ∀ v, v ∈ w.support := by
    by_cases big : 2 ≤ k
    · exact many _ G r k big hi card l t s h0 h1 hv wrap all j hj u
    have ek : k = 1 := by omega
    have ej : j = 0 := by omega
    subst j
    rw [ek, one_mul] at card
    rw [ek, one_smul] at fs
    have cv (v) : ∃ z, l 0 z = v ∨ t 0 z = v := by
      obtain ⟨i,ii,z,hz⟩ := all v
      have : i = 0 := by omega
      exact ⟨z, this ▸ hz⟩
    have third (z) : G.Adj (l 0 z) (t 0 (z+s)) := by
      rw [← wrap, ek]
      exact hv 0 hk z
    by_cases neg : s = -1
    · subst s
      exact folded G r card (l 0) (t 0) (h0 0 hk) (h1 0 hk) third cv u
    have nz : s ≠ 0 := fun e => bn (fs.symm.trans (by rw [e,map_zero]))
    have no : s ≠ 1 := fun e => ab (fa.symm.trans (by rw [← e,fs]))
    exact one _ G r lo card (l 0) (t 0) s nz no neg (h0 0 hk) (h1 0 hk) third cv u
  rw [hu, show l 0 0 = (x,0) by simp [l]] at path
  exact path

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2.H2 := by
  intro one many m hm S h0 hc ht long
  obtain ⟨p,hp,lo⟩ := largeOrder S hc ht
  have hi := long p hp 0 h0 (by simpa using lo)
  rw [sub_zero] at hi
  have pc : p ≠ 0 := by
    intro he
    rw [he,addOrderOf_zero] at lo
    omega
  have small : ({p,0} : Finset (ZMod m)).card < S.card := by simp [pc,hc]
  obtain ⟨b,hb,hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
  have eq : S = {0,p,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hp, h0, hb]
    · rw [hc, Finset.card_eq_three.mpr ⟨0,p,b,pc.symm,Ne.symm hb'.2,Ne.symm hb'.1,rfl⟩]
  apply longRows one many S p b 0 (by simpa using eq) _ lo hi (Ne.symm hb'.1) hb'.2
  apply top_unique
  rw [← ht, AddSubgroup.closure_le]
  intro z hz
  change z ∈ S at hz
  rw [eq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact AddSubgroup.zero_mem _
  · exact AddSubgroup.subset_closure (by simp)
  · exact AddSubgroup.subset_closure (by simp)

end OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2_H2_R1
