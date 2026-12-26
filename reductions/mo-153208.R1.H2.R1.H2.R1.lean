import OMAReductions.R_mo_153208_R1_H2_R1

-- Credit: @kumagi

/-! Reconstruct the regular class, then restrict the irregular cases. If
no degree class covers every edge, each cumulative degree count is attained
in an edge-deleted card; equality of set decks and total degree sums then
forces equal cumulative sequences. Thus unequal sequences force a degree
class vertex cover in each graph. -/


open OMA.S_mo_153208 SimpleGraph Finset
open scoped Classical BigOperators
namespace MO153208Draft

lemma ncardEdges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard=G.edgeFinset.card := by
  classical
  simp only [Set.ncard_eq_toFinset_card',SimpleGraph.edgeFinset]

/-- Injective homomorphism on the same finite number of vertices realizes a spanning
subgraph of a relabeling of the host. -/
theorem subRealize {n : ℕ} {F G : SimpleGraph (Fin n)} (h : Sub F G) :
    ∃ p : Fin n ≃ Fin n, F ≤ G.comap p := by
  obtain ⟨f,hf⟩ := h
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
  exact ⟨p,fun _ _ h => f.map_rel' h⟩

lemma deleteCard {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {a b : V} (hab : G.Adj a b) :
    (G.deleteEdges {s(a,b)}).edgeSet.ncard+1=G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hab)

/-- Only the two endpoints of an erased edge lose degree, each by one. -/
lemma deleteDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {a b : V} (hab : G.Adj a b) (x : V) :
    (G.deleteEdges {s(a,b)}).degree x=G.degree x-(if x=a ∨ x=b then 1 else 0) := by
  classical
  by_cases hx : x=a
  · subst x
    have he : (G.deleteEdges {s(a,b)}).neighborFinset a=(G.neighborFinset a).erase b := by
      ext y
      simp [mem_neighborFinset,deleteEdges_adj,Sym2.eq_iff,hab.ne,hab.ne',and_comm]
    rw [← card_neighborFinset_eq_degree,he,card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hab),
      card_neighborFinset_eq_degree]
    simp
  · by_cases hy : x=b
    · subst x
      have he : (G.deleteEdges {s(a,b)}).neighborFinset b=(G.neighborFinset b).erase a := by
        ext y
        simp [mem_neighborFinset,deleteEdges_adj,Sym2.eq_iff,hab.ne,hab.ne',and_comm]
      rw [← card_neighborFinset_eq_degree,he,card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hab.symm),
        card_neighborFinset_eq_degree]
      simp
    · have he : (G.deleteEdges {s(a,b)}).neighborFinset x=G.neighborFinset x := by
        ext y
        simp [mem_neighborFinset,deleteEdges_adj,Sym2.eq_iff,hx,hy]
      rw [← card_neighborFinset_eq_degree,he,card_neighborFinset_eq_degree]
      simp [hx,hy]

lemma edgeExists {V : Type*} [Fintype V] (G : SimpleGraph V) (hm : 0<G.edgeFinset.card) :
    ∃ a b, G.Adj a b := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp hm
  have hex : ∃ a b, e=s(a,b) := by
    induction e using Sym2.inductionOn with | _ a b => exact ⟨a,b,rfl⟩
  obtain ⟨a,b,rfl⟩ := hex
  exact ⟨a,b,G.mem_edgeSet.mp (mem_edgeFinset.mp he)⟩

lemma allEdgesIncident {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (h : ∀ a b, G.Adj a b → v=a ∨ v=b) : G.edgeFinset.card≤G.degree v := by
  classical
  have hsub : G.edgeFinset ⊆ G.incidenceFinset v := by
    intro e he
    have hex : ∃ a b, e=s(a,b) := by
      induction e using Sym2.inductionOn with | _ a b => exact ⟨a,b,rfl⟩
    obtain ⟨a,b,rfl⟩ := hex
    have hab := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨he,by simpa using h a b hab⟩
  simpa only [card_incidenceFinset_eq_degree] using card_le_card hsub

/-- A graph with the same set edge-deck as a sufficiently large regular graph
must itself be regular of the same degree. -/
theorem regularDetected {n k : ℕ} (hn : 5≤n) {G H : SimpleGraph (Fin n)}
    (hreg : ∀ v, G.degree v=k) (hm : 4≤G.edgeSet.ncard)
    (heq : H.edgeSet.ncard=G.edgeSet.ncard)
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard+1=G.edgeSet.ncard → (Sub F G ↔ Sub F H)) :
    ∀ v, H.degree v=k := by
  classical
  have heqN := heq
  rw [ncardEdges,ncardEdges] at heq
  rw [ncardEdges] at hm
  have hsum : n*k=2*G.edgeFinset.card := by simpa [hreg] using G.sum_degrees_eq_twice_card_edges
  have hlarge : k+1<G.edgeFinset.card := by
    have H := Nat.mul_le_mul_right k hn
    omega
  have hcards : ∀ a b, H.Adj a b → ∀ v, (H.deleteEdges {s(a,b)}).degree v≤k := by
    intro a b hab v
    let F := H.deleteEdges {s(a,b)}
    have hF : F.edgeSet.ncard+1=G.edgeSet.ncard := by
      unfold F
      rw [← heqN]
      exact deleteCard H hab
    have hsub : Sub F H := ⟨Hom.ofLE (H.deleteEdges_le _),fun _ _ h => h⟩
    obtain ⟨p,hp⟩ := subRealize ((hdeck F hF).mpr hsub)
    have hle := F.degree_le_of_le (v:=v) hp
    have hd : (G.comap p).degree v=k := ((Iso.comap p G).degree_eq v).symm.trans (hreg (p v))
    change F.degree v≤k
    omega
  have hmax : ∀ v, H.degree v≤k := by
    intro v
    by_contra! hv
    have hall : ∀ a b, H.Adj a b → v=a ∨ v=b := by
      intro a b hab
      by_contra hno
      have h := hcards a b hab v
      rw [deleteDegree H hab v,if_neg hno,Nat.sub_zero] at h
      omega
    have hd := allEdgesIncident H v hall
    obtain ⟨a,b,hab⟩ := edgeExists H (by omega)
    have h := hcards a b hab v
    rw [deleteDegree H hab v,if_pos (hall a b hab)] at h
    omega
  intro v
  by_contra hne
  have hlt : H.degree v<k := lt_of_le_of_ne (hmax v) hne
  have hs : ∑ w ∈ (univ.erase v : Finset (Fin n)), H.degree w ≤
      ∑ _w ∈ (univ.erase v : Finset (Fin n)), k := sum_le_sum fun w _ => hmax w
  rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem (mem_univ _),card_univ] at hs
  simp only [Fintype.card_fin] at hs
  have hsumH := H.sum_degrees_eq_twice_card_edges
  rw [← sum_erase_add univ _ (mem_univ v),heq,← hsum] at hsumH
  have hn' : (n-1)+1=n := by omega
  have H : (n-1)*k+k=n*k := by rw [← Nat.add_one_mul,hn']
  omega

end MO153208Draft


open OMA.S_mo_153208 SimpleGraph Finset
open scoped Classical
namespace MO153208Draft

/-- Regular graphs with at least four edges on at least five vertices are
reconstructible from the genuine parent's *set* of edge-deletion cards. -/
theorem regularReconstruct {n k : ℕ} (hn : 5≤n) {G H : SimpleGraph (Fin n)}
    (hreg : ∀ v, G.degree v=k) (hm : 4≤G.edgeSet.ncard)
    (heq : H.edgeSet.ncard=G.edgeSet.ncard)
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard+1=G.edgeSet.ncard → (Sub F G ↔ Sub F H)) :
    Nonempty (G ≃g H) := by
  classical
  have hHreg := regularDetected hn hreg hm heq hdeck
  have hm' : 0<G.edgeFinset.card := by rw [ncardEdges] at hm; omega
  obtain ⟨a,b,hab⟩ := edgeExists G hm'
  let F := G.deleteEdges {s(a,b)}
  have hF : F.edgeSet.ncard+1=G.edgeSet.ncard := by
    exact deleteCard G hab
  have hsub : Sub F G := ⟨Hom.ofLE (G.deleteEdges_le _),fun _ _ h => h⟩
  obtain ⟨p,hp⟩ := subRealize ((hdeck F hF).mp hsub)
  let Q := H.comap p
  let i : Q ≃g H := Iso.comap p H
  have hQreg : ∀ x, Q.degree x=k := fun x => (i.degree_eq x).symm.trans (hHreg (i x))
  have hnei (x : Fin n) (hx : x≠a) (hy : x≠b) : F.neighborFinset x=Q.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · intro y hy'
      exact (mem_neighborFinset _ _ _).mpr (hp ((mem_neighborFinset _ _ _).mp hy'))
    · rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,hQreg x]
      change k≤(G.deleteEdges {s(a,b)}).degree x
      rw [deleteDegree G hab x,if_neg (not_or_intro hx hy),Nat.sub_zero,hreg]
  have hdef (x y : Fin n) (hQ : Q.Adj x y) (hnF : ¬F.Adj x y) : x=a ∨ x=b := by
    by_contra! h
    have hy : y∈Q.neighborFinset x := (mem_neighborFinset _ _ _).mpr hQ
    rw [← hnei x h.1 h.2] at hy
    exact hnF ((mem_neighborFinset _ _ _).mp hy)
  have hQG : Q≤G := by
    intro x y hQ
    by_cases hFxy : F.Adj x y
    · exact G.deleteEdges_le _ hFxy
    · have hx := hdef x y hQ hFxy
      have hy := hdef y x hQ.symm (fun h => hFxy h.symm)
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (hQ.ne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hQ.ne rfl).elim
  have heq' : Q.edgeFinset.card=G.edgeFinset.card := by
    have hsumQ : n*k=2*Q.edgeFinset.card := by simpa [hQreg] using Q.sum_degrees_eq_twice_card_edges
    have hsumG : n*k=2*G.edgeFinset.card := by simpa [hreg] using G.sum_degrees_eq_twice_card_edges
    omega
  have hEq : Q=G := edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono hQG) heq'.ge)
  exact ⟨hEq ▸ i⟩

end MO153208Draft


open OMA.S_mo_153208 SimpleGraph Finset
open scoped Classical BigOperators
namespace MO153208Draft

lemma cumulativeMono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) (d : ℕ) :
    (univ.filter fun v => d ≤ G.degree v).card ≤
      (univ.filter fun v => d ≤ H.degree v).card := by
  classical
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans (G.degree_le_of_le h)⟩

lemma cumulativeIso {n : ℕ} {G H : SimpleGraph (Fin n)} (i : G ≃g H) (d : ℕ) :
    (univ.filter fun v => d ≤ G.degree v).card =
      (univ.filter fun v => d ≤ H.degree v).card := by
  classical
  apply card_bij (fun v _ => i v)
  · intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [i.degree_eq]
    exact (mem_filter.mp hv).2
  · intro a ha b hb he
    exact i.injective he
  · intro w hw
    refine ⟨i.symm w,mem_filter.mpr ⟨mem_univ _,?_⟩,i.apply_symm_apply w⟩
    rw [i.symm.degree_eq]
    exact (mem_filter.mp hw).2

lemma cumulativeDelete {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    {a b : Fin n} (hab : G.Adj a b) (ha : G.degree a ≠ d) (hb : G.degree b ≠ d) :
    (univ.filter fun v => d ≤ G.degree v).card ≤
      (univ.filter fun v => d ≤ (G.deleteEdges {s(a,b)}).degree v).card := by
  classical
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [deleteDegree G hab v]
  have hv' := (mem_filter.mp hv).2
  by_cases he : v=a ∨ v=b
  · rw [if_pos he]
    rcases he with rfl|rfl <;> omega
  · rw [if_neg he,Nat.sub_zero]
    exact hv'

lemma cumulativeSum {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ d ∈ range n, (univ.filter fun v => d+1 ≤ G.degree v).card) =
      ∑ v : Fin n, G.degree v := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hr : (range n).filter (fun d => d+1 ≤ G.degree v) = range (G.degree v) := by
    ext d
    simp only [mem_filter,mem_range]
    have h := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at h
    omega
  rw [← sum_filter,hr]
  simp

theorem cumulativeDominated {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard+1=G.edgeSet.ncard → (Sub F G ↔ Sub F H))
    (d : ℕ) (havoid : ∃ a b, G.Adj a b ∧ G.degree a ≠ d ∧ G.degree b ≠ d) :
    (univ.filter fun v => d ≤ G.degree v).card ≤
      (univ.filter fun v => d ≤ H.degree v).card := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := havoid
  let F := G.deleteEdges {s(a,b)}
  letI : DecidableRel F.Adj := fun _ _ => Classical.propDecidable _
  have hF : F.edgeSet.ncard+1=G.edgeSet.ncard := deleteCard G hab
  have hsub : Sub F G := ⟨Hom.ofLE (G.deleteEdges_le _),fun _ _ h => h⟩
  obtain ⟨p,hp⟩ := subRealize ((hdeck F hF).mp hsub)
  have hGF : (univ.filter fun v => d ≤ G.degree v).card ≤ (univ.filter fun v => d ≤ F.degree v).card := by
    -- The Decidable instances attached to the two graph expressions may differ.
    convert cumulativeDelete G d hab ha hb using 1
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and]
    unfold F
    unfold SimpleGraph.degree SimpleGraph.neighborFinset
    simp only [← Set.ncard_eq_toFinset_card']
  exact hGF.trans ((cumulativeMono hp d).trans_eq (cumulativeIso (Iso.comap p H) d))

theorem cumulativeDetected {n : ℕ} {G H : SimpleGraph (Fin n)}
    (heq : H.edgeSet.ncard=G.edgeSet.ncard)
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard+1=G.edgeSet.ncard → (Sub F G ↔ Sub F H))
    (havoid : ∀ d : ℕ, ∃ a b, G.Adj a b ∧ G.degree a ≠ d ∧ G.degree b ≠ d) :
    ∀ d : ℕ, (univ.filter fun v => d ≤ G.degree v).card =
      (univ.filter fun v => d ≤ H.degree v).card := by
  classical
  have hle (d:ℕ): (univ.filter fun v => d ≤ G.degree v).card ≤
      (univ.filter fun v => d ≤ H.degree v).card := cumulativeDominated hdeck d (havoid d)
  rw [ncardEdges,ncardEdges] at heq
  have hsum : (∑ d ∈ range n, (univ.filter fun v => d+1 ≤ G.degree v).card) =
      ∑ d ∈ range n, (univ.filter fun v => d+1 ≤ H.degree v).card := by
    rw [cumulativeSum,cumulativeSum,G.sum_degrees_eq_twice_card_edges,H.sum_degrees_eq_twice_card_edges,heq]
  intro d
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  by_cases hdn : d≤n
  · by_contra hne
    have hlt : (univ.filter fun v => d ≤ G.degree v).card <
        (univ.filter fun v => d ≤ H.degree v).card := lt_of_le_of_ne (hle d) hne
    have hf : d-1+1=d := by omega
    have Hlt := sum_lt_sum (s:=range n)
        (f:=fun i => (univ.filter fun v => i+1 ≤ G.degree v).card)
        (g:=fun i => (univ.filter fun v => i+1 ≤ H.degree v).card)
        (fun i hi => hle (i+1)) ⟨d-1,mem_range.mpr (by omega),by simpa only [hf] using hlt⟩
    omega
  · have empty (J : SimpleGraph (Fin n)) : (univ.filter fun v => d ≤ J.degree v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := J.degree_lt_card_verts v
      simp only [Fintype.card_fin] at h
      have hv' := (mem_filter.mp hv).2
      omega
    rw [empty G,empty H]

end MO153208Draft

open OMA.S_mo_153208 SimpleGraph Finset MO153208Draft
open scoped Classical
namespace OMA.R_mo_153208_R1_H2_R1_H2_R1

/-- Both graphs are irregular, but their cumulative degree sequences agree. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ G G' : SimpleGraph (Fin n),
    4 ≤ G.edgeSet.ncard → G'.edgeSet.ncard = G.edgeSet.ncard →
    (∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard → (Sub F G ↔ Sub F G')) →
    (¬ ∃ k : ℕ, ∀ v, G.degree v = k) →
    (¬ ∃ k : ℕ, ∀ v, G'.degree v = k) →
    (∀ d : ℕ, (univ.filter fun v => d ≤ G.degree v).card =
      (univ.filter fun v => d ≤ G'.degree v).card) →
    Nonempty (G ≃g G')

/-- Both graphs are irregular, their cumulative sequences differ, and
each has a degree class that is a vertex cover. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ G G' : SimpleGraph (Fin n),
    4 ≤ G.edgeSet.ncard → G'.edgeSet.ncard = G.edgeSet.ncard →
    (∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard → (Sub F G ↔ Sub F G')) →
    (¬ ∃ k : ℕ, ∀ v, G.degree v = k) →
    (¬ ∃ k : ℕ, ∀ v, G'.degree v = k) →
    (¬ ∀ d : ℕ, (univ.filter fun v => d ≤ G.degree v).card =
      (univ.filter fun v => d ≤ G'.degree v).card) →
    (∃ d : ℕ, ∀ a b, G.Adj a b → G.degree a=d ∨ G.degree b=d) →
    (∃ d : ℕ, ∀ a b, G'.Adj a b → G'.degree a=d ∨ G'.degree b=d) →
    Nonempty (G ≃g G')

theorem main : H1 → H2 → OMA.R_mo_153208_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn G G' hm heq hdeck
  have hm' : 4≤G'.edgeSet.ncard := heq.symm ▸ hm
  have hdeck' : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard+1=G'.edgeSet.ncard → (Sub F G' ↔ Sub F G) :=
    fun F h => (hdeck F (h.trans heq)).symm
  by_cases hr : ∃ k : ℕ, ∀ v, G.degree v=k
  · obtain ⟨k,hk⟩ := hr
    exact regularReconstruct hn hk hm heq hdeck
  by_cases hr' : ∃ k : ℕ, ∀ v, G'.degree v=k
  · obtain ⟨k,hk⟩ := hr'
    obtain ⟨i⟩ := regularReconstruct hn hk hm' heq.symm hdeck'
    exact ⟨i.symm⟩
  by_cases hc : ∀ d : ℕ, (univ.filter fun v => d≤G.degree v).card =
      (univ.filter fun v => d≤G'.degree v).card
  · exact h1 n hn G G' hm heq hdeck hr hr' hc
  · have hcov : ∃ d : ℕ, ∀ a b, G.Adj a b → G.degree a=d ∨ G.degree b=d := by
      by_contra hncover
      have ha : ∀ d : ℕ, ∃ a b, G.Adj a b ∧ G.degree a≠d ∧ G.degree b≠d := by
        intro d
        by_contra! hbad
        exact hncover ⟨d,fun a b hab => by
          by_contra! hne
          exact hne.2 (hbad a b hab hne.1)⟩
      exact hc (cumulativeDetected heq hdeck ha)
    have hcov' : ∃ d : ℕ, ∀ a b, G'.Adj a b → G'.degree a=d ∨ G'.degree b=d := by
      by_contra hncover
      have ha : ∀ d : ℕ, ∃ a b, G'.Adj a b ∧ G'.degree a≠d ∧ G'.degree b≠d := by
        intro d
        by_contra! hbad
        exact hncover ⟨d,fun a b hab => by
          by_contra! hne
          exact hne.2 (hbad a b hab hne.1)⟩
      exact hc (fun d => (cumulativeDetected heq.symm hdeck' ha d).symm)
    exact h2 n hn G G' hm heq hdeck hr hr' hc hcov hcov'

end OMA.R_mo_153208_R1_H2_R1_H2_R1
