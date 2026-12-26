import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H3.R1
-- Credit: @ebastos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H2.lean
-- Maximal triangle-free extension framework adapted from the merged order 7-8 proof
-- and extended with min-degree + neighbor-degree-sum selection, alpha <= 7 elimination,
-- strict CBV incremental DFS, Hall 3-set T9 decoding, and precomputed degree-guided iso checking.

namespace Erdos1182T9Cert
open Finset SimpleGraph
noncomputable section
abbrev bnc := @Bool.noConfusion
abbrev tba := @Nat.testBit_and
abbrev tbo := @Nat.testBit_or
abbrev tbx := @Nat.testBit_xor
abbrev tb2 := @Nat.testBit_two_pow
abbrev tb2s := @Nat.testBit_two_pow_sub_one
abbrev baet := @Bool.and_eq_true
abbrev boet := @Bool.or_eq_true
abbrev det := @decide_eq_true
abbrev def' := @decide_eq_false
abbrev etbnz := @Nat.exists_testBit_of_ne_zero
abbrev eqb := @Nat.eq_of_beq_eq_true
abbrev plpr := @Nat.pow_le_pow_right
abbrev dete := @decide_eq_true_eq
abbrev lmc := @List.mem_cons
abbrev lmco := @List.mem_cons_of_mem
abbrev lmcs := @List.mem_cons_self
abbrev ogs := @Option.getD_some
abbrev n2p := @Nat.two_pow_pos
abbrev nml := @Nat.mod_lt
abbrev npl := @Nat.pow_lt_pow_right
abbrev nol := @Nat.or_lt_two_pow
abbrev netb := @Nat.eq_of_testBit_eq
abbrev nbLt := @Nat.blt_eq
abbrev nbLe := @Nat.ble_eq
abbrev nlb := @Nat.le_of_ble_eq_true
abbrev lgEl := @List.getElem?_eq_getElem
abbrev fmFl := @Finset.mem_filter
abbrev fmUv := @Finset.mem_univ
abbrev tbM2 := @Nat.testBit_mod_two_pow
def mT9 : ℕ := 2251801971660822
def gr (mG n : ℕ) : SimpleGraph (Fin n) where
  Adj := fun i j=>i≠j∧mG.testBit ((min i j).val*n+(max i j).val)=false
  symm := ⟨fun i j h=>⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩
abbrev T9 : SimpleGraph (Fin 9) := gr mT9 9
lemma t9_not_adj_two (w : Fin 9) (hw : w ∈ ({0,1,3,5} : Finset (Fin 9))) :
    ¬ T9.Adj 2 w := by
  fin_cases w <;> simp at hw <;> unfold T9 gr mT9 <;> decide
theorem no_indep_eight (C : SimpleGraph (Fin 17)) (hcf : C.CliqueFree 3)
    (hK8 : (⊤ : SimpleGraph (Fin 8)) ⊑ Cᶜ) : T9 ⊑ Cᶜ := by
  classical
  obtain ⟨e,he⟩ := isContained_iff_exists_le_comap.mp hK8
  let I : Finset (Fin 17) := univ.image e
  have hIcard : I.card=8 := by rw [card_image_of_injective _ e.injective,card_fin]
  have hIind : ∀ u ∈ I,∀ v ∈ I,¬ C.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    exact (he (show (⊤ : SimpleGraph (Fin 8)).Adj a b from fun h=>hadj.ne (congrArg e h))).2 hadj
  let R : Finset (Fin 17) := univ \ I
  have hRcard : R.card=9 := by rw [card_sdiff,inter_univ,card_fin,hIcard]
  by_cases hlow : ∃ y ∈ R,(I.filter (fun u=>C.Adj y u)).card≤ 4
  · obtain ⟨y,hyR,hAcard⟩ := hlow
    have hyI : y ∉ I := (mem_sdiff.mp hyR).2
    let A : Finset (Fin 17) := I.filter (fun u=>C.Adj y u)
    let B : Finset (Fin 17) := I \ A
    have hABdisj : Disjoint A B := disjoint_sdiff
    have hABcard : A.card+B.card=8 := by
      rw [← card_union_of_disjoint hABdisj,union_sdiff_of_subset (filter_subset _ _),hIcard]
    let slotsA : Finset (Fin 9) := {0,1,3,5}
    have hslotsA : slotsA.card=4 := by decide
    obtain ⟨S,hSsub,hScard⟩ := exists_subset_card_eq (show A.card≤ slotsA.card by rw [hslotsA];exact hAcard)
    have h2notS : (2 : Fin 9) ∉ S := fun h=>by have h2m := hSsub h;revert h2m;decide
    let T : Finset (Fin 9) := (univ.erase (2 : Fin 9)) \ S
    have hTcard : T.card=B.card := by
      have hSsub' : S ⊆ univ.erase (2 : Fin 9) := fun x hx =>
        mem_erase.mpr ⟨fun h=>h2notS (h ▸ hx),fmUv x⟩
      rw [card_sdiff,inter_eq_left.mpr hSsub',card_erase_of_mem (fmUv _),card_fin,hScard];omega
    have eA : S ≃ A := Fintype.equivOfCardEq (by simp [hScard])
    have eB : T ≃ B := Fintype.equivOfCardEq (by simp [hTcard])
    let f : Fin 9→ Fin 17 := fun x =>
      if hx2 : x=2 then y
      else if hxS : x ∈ S then (eA ⟨x,hxS⟩).val
      else (eB ⟨x,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx2,fmUv x⟩,hxS⟩⟩).val
    have hfA : ∀ x (h2 : x≠2) (hS : x ∈ S),f x ∈ A := fun x h2 hS=>by simp [f,h2,hS]
    have hfB : ∀ x (h2 : x≠2) (hS : x ∉ S),f x ∈ B := fun x h2 hS=>by simp [f,h2,hS]
    have hfinj : Function.Injective f := by
      intro u v huv
      by_cases hu2 : u=2 <;> by_cases hv2 : v=2
      · rw [hu2,hv2]
      · exfalso;rw [show f u=y by simp [f,hu2]] at huv
        by_cases hvS : v ∈ S
        · exact hyI (filter_subset _ _ (huv ▸ hfA v hv2 hvS))
        · exact hyI (sdiff_subset (huv ▸ hfB v hv2 hvS))
      · exfalso;rw [show f v=y by simp [f,hv2]] at huv
        by_cases huS : u ∈ S
        · exact hyI (filter_subset _ _ (huv.symm ▸ hfA u hu2 huS))
        · exact hyI (sdiff_subset (huv.symm ▸ hfB u hu2 huS))
      · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
        · have heq : eA ⟨u,huS⟩=eA ⟨v,hvS⟩ := Subtype.ext (by simpa [f,hu2,hv2,huS,hvS] using huv)
          exact congrArg Subtype.val (eA.injective heq)
        · exact (disjoint_left.mp hABdisj (hfA u hu2 huS) (huv ▸ hfB v hv2 hvS)).elim
        · exact (disjoint_left.mp hABdisj (hfA v hv2 hvS) (huv.symm ▸ hfB u hu2 huS)).elim
        · have heq : eB ⟨u,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu2,fmUv u⟩,huS⟩⟩ =
              eB ⟨v,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv2,fmUv v⟩,hvS⟩⟩ :=
            Subtype.ext (by simpa [f,hu2,hv2,huS,hvS] using huv)
          exact congrArg Subtype.val (eB.injective heq)
    refine isContained_iff_exists_le_comap.mpr ⟨⟨f,hfinj⟩,fun u v huv=>?_⟩
    refine ⟨hfinj.ne huv.ne,fun hadj=>?_⟩
    change C.Adj (f u) (f v) at hadj
    by_cases hu2 : u=2
    · subst hu2;have hv2 : v≠2 := huv.ne.symm
      by_cases hvS : v ∈ S
      · exact t9_not_adj_two v (hSsub hvS) huv
      · have hfvB := hfB v hv2 hvS;rw [show f 2=y by simp [f]] at hadj
        exact (mem_sdiff.mp hfvB).2 (fmFl.mpr ⟨sdiff_subset hfvB,hadj⟩)
    · by_cases hv2 : v=2
      · subst hv2
        by_cases huS : u ∈ S
        · exact t9_not_adj_two u (hSsub huS) huv.symm
        · have hfuB := hfB u hu2 huS;rw [show f 2=y by simp [f]] at hadj
          exact (mem_sdiff.mp hfuB).2 (fmFl.mpr ⟨sdiff_subset hfuB,hadj.symm⟩)
      · have hfuI : f u ∈ I := by
          by_cases huS : u ∈ S
          · exact filter_subset _ _ (hfA u hu2 huS)
          · exact sdiff_subset (hfB u hu2 huS)
        have hfvI : f v ∈ I := by
          by_cases hvS : v ∈ S
          · exact filter_subset _ _ (hfA v hv2 hvS)
          · exact sdiff_subset (hfB v hv2 hvS)
        exact hIind (f u) hfuI (f v) hfvI hadj
  · push Not at hlow
    have hRind : ∀ u ∈ R,∀ v ∈ R,¬ C.Adj u v := by
      intro u hu v hv hadj
      let Au := I.filter (fun w=>C.Adj u w)
      let Av := I.filter (fun w=>C.Adj v w)
      have hdisj : Disjoint Au Av := disjoint_left.mpr fun w hwu hwv =>
        hcf {u,v,w} (is3Clique_iff.mpr ⟨u,v,w,hadj,(fmFl.mp hwu).2,(fmFl.mp hwv).2,rfl⟩)
      have hle : Au.card+Av.card≤ I.card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have h5u : 5≤ Au.card := hlow u hu;have h5v : 5≤ Av.card := hlow v hv;omega
    have eR : Fin 9 ≃ R := Fintype.equivOfCardEq (by simp [hRcard])
    let f : Fin 9 ↪ Fin 17 := eR.toEmbedding.trans (Function.Embedding.subtype _)
    exact isContained_iff_exists_le_comap.mpr ⟨f,fun u v huv =>
      ⟨f.injective.ne huv.ne,hRind (f u) (eR u).property (f v) (eR v).property⟩⟩
theorem saturation_witness {A : Type*} [DecidableEq A] {P : SimpleGraph A}
    (hm : Maximal (fun D : SimpleGraph A=>D.CliqueFree 3) P)
    {i j : A} (ne : i≠j) (no : ¬ P.Adj i j) : ∃ z,P.Adj i z∧P.Adj j z := by
  obtain ⟨s,hx,hy,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) hm ne no
  have hcard := ci.card_eq;rw [card_insert_of_notMem hx] at hcard
  obtain ⟨z,rfl⟩ := card_eq_one.mp (by omega : s.card=1)
  exact ⟨z,ci.1 (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) (by simpa using hx),
    cj.1 (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) (by simpa using hy)⟩
theorem saturated_parent {k : ℕ} (H : SimpleGraph (Fin (k+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (k+1))=>D.CliqueFree 3) H)
    (avoidT9 : ¬ T9 ⊑ Hᶜ) (avoidK8 : ¬ (⊤ : SimpleGraph (Fin 8)) ⊑ Hᶜ) :
    ∃ (P : SimpleGraph (Fin k)) (S : Finset (Fin k)),
      Maximal (fun D : SimpleGraph (Fin k)=>D.CliqueFree 3) P ∧
      (¬ T9 ⊑ Pᶜ)∧(¬ (⊤ : SimpleGraph (Fin 8)) ⊑ Pᶜ) ∧
      (∀ j,j ∉ S→ ∃ i ∈ S,P.Adj i j) ∧
      (∀ i,i ∈ S↔H.Adj 0 i.succ) ∧
      (∀ i j,H.Adj i.succ j.succ↔P.Adj i j∧¬ (i ∈ S∧j ∈ S)) := by
  classical
  let B := H.comap Fin.succ
  have sub : B ↪g H := Embedding.comap ⟨Fin.succ,Fin.succ_injective _⟩ H
  let fam : Set (SimpleGraph (Fin k)) := {D | D.CliqueFree 3}
  obtain ⟨P,hBP,hmP⟩ := fam.toFinite.exists_le_maximal (show B ∈ fam from hm.1.comap ⟨sub.toCopy⟩)
  let S := univ.filter (fun i : Fin k=>H.Adj 0 i.succ)
  have mem (i : Fin k) : i ∈ S↔H.Adj 0 i.succ := by simp [S]
  refine ⟨P,S,hmP,
    fun e=>avoidT9 ((e.mono_right (compl_le_compl hBP)).trans ⟨(Embedding.complEquiv sub).toCopy⟩),
    fun e=>avoidK8 ((e.mono_right (compl_le_compl hBP)).trans ⟨(Embedding.complEquiv sub).toCopy⟩),
    ?_,mem,?_⟩
  · intro j notin
    obtain ⟨z,zero,jz⟩ := saturation_witness hm (Fin.ne_of_lt (Fin.succ_pos _)) (fun hj=>notin ((mem j).mpr hj))
    refine Fin.cases (fun h=>(h.ne rfl).elim) (fun i z0 ji=>⟨i,(mem i).mpr z0,hBP (show B.Adj i j from ji.symm)⟩) z zero jz
  · intro i j;constructor
    · intro e
      exact ⟨hBP (show B.Adj i j from e),fun ⟨hi,hj⟩ =>
        (H.isIndepSet_neighborSet_of_triangleFree hm.1 0 ((mem i).mp hi) ((mem j).mp hj) e.ne) e⟩
    · rintro ⟨e,ns⟩;by_contra no
      obtain ⟨z,iz,jz⟩ := saturation_witness hm (fun h=>e.ne (Fin.succ_injective _ h)) no
      refine Fin.cases (fun h h'=>ns ⟨(mem i).mpr h.symm,(mem j).mpr h'.symm⟩)
        (fun l il jl=>P.isIndepSet_neighborSet_of_triangleFree hmP.1 l
          (hBP (show B.Adj l i from il.symm)) (hBP (show B.Adj l j from jl.symm)) e.ne e) z iz jz
theorem mask_of_set {k : ℕ} (U : Finset (Fin k)) :
    ∃ w < 2^k,∀ x : Fin k,w.testBit x.val=true↔x ∈ U := by
  induction U using Finset.induction_on with
  | empty=>exact ⟨0,n2p _,by simp⟩
  | @insert a U _ ih =>
    obtain ⟨w,_,ew⟩ := ih
    refine ⟨(w|||2^a.val)%2^k,nml _ (n2p _),fun x=>?_⟩
    simp only [tbM2,det x.isLt,Bool.true_and,
      tbo,tb2,boet,dete,mem_insert,ew x,Fin.ext_iff]
    tauto
def lN {α : Type} (v : ℕ) (f : ℕ→ α) : α :=
  Nat.casesOn v (f 0) (fun n=>f (Nat.succ n))
theorem lNe {α : Type} (v : ℕ) (f : ℕ→ α) : lN v f=f v := by cases v <;> rfl
lemma nadd (a b : ℕ) : Nat.add a b=a+b := rfl
lemma nsub (a b : ℕ) : Nat.sub a b=a - b := rfl
lemma nmul (a b : ℕ) : Nat.mul a b=a*b := rfl
lemma ndiv (a b : ℕ) : Nat.div a b=a/b := rfl
lemma nmod (a b : ℕ) : Nat.mod a b=a%b := rfl
lemma npow (a b : ℕ) : Nat.pow a b=a^b := rfl
lemma nland (a b : ℕ) : Nat.land a b=a&&&b := rfl
lemma nlor (a b : ℕ) : Nat.lor a b=a|||b := rfl
lemma nxor (a b : ℕ) : Nat.xor a b=a^^^b := rfl
lemma tblf {x n : ℕ} (hx : x < 2^n) : x.testBit n=false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt hx];rfl
lemma tblfg {x k u : ℕ} (hx : x < 2^k) (hu : k≤ u) : x.testBit u=false :=
  tblf (lt_of_lt_of_le hx (plpr (by norm_num) hu))
structure VRec where
  v : ℕ
  r : ℕ
  d : ℕ
  b : ℕ
structure QRec where
  qM : ℕ
  dsig : ℕ
  rows : List ℕ
  bkt : List ℕ
def fNL {α : Type} (l : List ℕ) (k : List ℕ→ α) : α :=
  List.rec (fun k=>k []) (fun x _ rec k=>lN x fun x'=>rec (fun t=>k (x' :: t))) l k
theorem fNLe {α : Type} (l : List ℕ) (k : List ℕ→ α) : fNL l k=k l := by
  induction l generalizing k with
  | nil=>rfl
  | cons x xs ih=>change lN x (fun x'=>fNL xs (fun t=>k (x' :: t)))=k (x :: xs);rw [lNe,ih]
def fVR {α : Type} (l : List VRec) (k : List VRec→ α) : α :=
  List.rec (fun k=>k []) (fun e _ rec k =>
    lN e.v fun v=>lN e.r fun r=>lN e.d fun d=>lN e.b fun b =>
      rec (fun t=>k (⟨v,r,d,b⟩ :: t))) l k
theorem fVRe {α : Type} (l : List VRec) (k : List VRec→ α) : fVR l k=k l := by
  induction l generalizing k with
  | nil=>rfl
  | cons e es ih =>
    cases e with
    | mk v r d b =>
      change lN v (fun v'=>lN r (fun r'=>lN d (fun d'=>lN b (fun b' =>
        fVR es (fun t=>k (⟨v',r',d',b'⟩ :: t))))))=k (⟨v,r,d,b⟩ :: es)
      simp only [lNe,ih]
def fQR {α : Type} (l : List QRec) (k : List QRec→ α) : α :=
  List.rec (fun k=>k []) (fun q _ rec k =>
    lN q.qM fun qm=>lN q.dsig fun ds=>fNL q.rows fun rs=>fNL q.bkt fun bk =>
      rec (fun t=>k (⟨qm,ds,rs,bk⟩ :: t))) l k
theorem fQRe {α : Type} (l : List QRec) (k : List QRec→ α) : fQR l k=k l := by
  induction l generalizing k with
  | nil=>rfl
  | cons q qs ih =>
    cases q with
    | mk qm ds rs bk =>
      change lN qm (fun qm'=>lN ds (fun ds'=>fNL rs (fun rs'=>fNL bk (fun bk' =>
        fQR qs (fun t=>k (⟨qm',ds',rs',bk'⟩ :: t))))))=k (⟨qm,ds,rs,bk⟩ :: qs)
      simp only [lNe,fNLe,ih]
def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 n)) 2) 1
theorem tb_eq (m n : ℕ) : tb m n=m.testBit n := by
  unfold tb;rw [Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq (m/2^n%2) 1=decide (m/2^n%2=1)
  by_cases h : m/2^n%2=1
  · rw [h];rfl
  · cases hb : Nat.beq (m/2^n%2) 1
    · simp [h]
    · exact absurd (eqb hb) h
def bEq (a b : Bool) : Bool := cond a b (!b)
theorem bEq_iff (a b : Bool) : bEq a b=true↔a=b := by cases a <;> cases b <;> decide
def aBl (p : ℕ→ Bool) (n : ℕ) : Bool := Nat.rec true (fun m acc=>acc&&p m) n
theorem aBli (p : ℕ→ Bool) (n : ℕ) : aBl p n=true↔∀ k < n,p k=true := by
  induction n with
  | zero=>exact ⟨fun _ k hk=>absurd hk (Nat.not_lt_zero k),fun _=>rfl⟩
  | succ n ih =>
    show (aBl p n&&p n)=true↔_;rw [baet,ih]
    constructor
    · rintro ⟨h1,h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · rw [show k=n by omega];exact h2
    · intro h;exact ⟨fun k hk=>h k (by omega),h n (by omega)⟩
def anyL {α : Type} (p : α→ Bool) (l : List α) : Bool :=
  List.rec false (fun a _ acc=>p a||acc) l
theorem anyL_iff {α : Type} (p : α→ Bool) (l : List α) :
    anyL p l=true↔∃ a ∈ l,p a=true := by
  induction l with
  | nil=>exact ⟨fun h=>bnc h,fun ⟨_,ha,_⟩=>absurd ha List.not_mem_nil⟩
  | cons x xs ih =>
    show (p x||anyL p xs)=true↔_;rw [boet,ih]
    constructor
    · rintro (h | ⟨a,ha,hp⟩)
      · exact ⟨x,lmcs,h⟩
      · exact ⟨a,lmco _ ha,hp⟩
    · rintro ⟨a,ha,hp⟩
      rcases lmc.mp ha with rfl | ha
      · exact Or.inl hp
      · exact Or.inr ⟨a,ha,hp⟩
def allL {α : Type} (p : α→ Bool) (l : List α) : Bool :=
  List.rec true (fun a _ acc=>p a&&acc) l
theorem allL_iff {α : Type} (p : α→ Bool) (l : List α) :
    allL p l=true↔∀ a ∈ l,p a=true := by
  induction l with
  | nil=>exact ⟨fun _ _ h=>absurd h List.not_mem_nil,fun _=>rfl⟩
  | cons x xs ih =>
    show (p x&&allL p xs)=true↔_;rw [baet,ih]
    exact ⟨fun ⟨h1,h2⟩ a ha=>by rcases lmc.mp ha with rfl | ha;exact h1;exact h2 a ha,
      fun h=>⟨h x lmcs,fun a ha=>h a (lmco _ ha)⟩⟩
def getL (l : List ℕ) (i : ℕ) : ℕ :=
  List.rec (fun _=>0) (fun x _ rec k=>Nat.casesOn k x rec) l i
theorem getL_eq_getD (l : List ℕ) (i : ℕ) : getL l i=l.getD i 0 := by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases i with | zero=>rfl | succ i=>exact ih i
def rv (M k p2k v : ℕ) : ℕ := Nat.mod (Nat.div M (Nat.pow 2 (Nat.mul v k))) p2k
def eM (k M i j : ℕ) : Prop :=
  i < k∧j < k∧i≠j∧(rv M k (2^k) i).testBit j=true
def sOK (k M : ℕ) : Bool :=
  lN (Nat.pow 2 k) fun p2k =>
    aBl (fun i =>
      !tb (rv M k p2k i) i &&
      aBl (fun j=>bEq (tb (rv M k p2k i) j) (tb (rv M k p2k j) i)) i) k
theorem sOKi {k M : ℕ} (hs : sOK k M=true) {i : ℕ} (hi : i < k) :
    (rv M k (2^k) i).testBit i=false := by
  unfold sOK at hs;rw [lNe,aBli] at hs
  have h := (baet _ _).mp (hs i hi);rw [Bool.not_eq_true',tb_eq] at h;exact h.1
theorem sOKc {k M : ℕ} (hs : sOK k M=true) {i j : ℕ} (hi : i < k) (hj : j < k) :
    (rv M k (2^k) i).testBit j=(rv M k (2^k) j).testBit i := by
  unfold sOK at hs;rw [lNe,aBli] at hs
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h := (aBli _ _).mp ((baet _ _).mp (hs j hj)).2 i hlt
    rw [bEq_iff,tb_eq,tb_eq] at h;exact h.symm
  · rfl
  · have h := (aBli _ _).mp ((baet _ _).mp (hs i hi)).2 j hgt
    rw [bEq_iff,tb_eq,tb_eq] at h;exact h
theorem eMc {k M : ℕ} (hs : sOK k M=true) {i j : ℕ} :
    eM k M i j↔eM k M j i := by
  unfold eM;constructor
  · rintro ⟨hi,hj,hne,hb⟩;exact ⟨hj,hi,hne.symm,by rw [← sOKc hs hi hj];exact hb⟩
  · rintro ⟨hj,hi,hne,hb⟩;exact ⟨hi,hj,hne.symm,by rw [sOKc hs hi hj];exact hb⟩
lemma rvtbi {k M : ℕ} (hs : sOK k M=true) {i j : ℕ} (hi : i < k) :
    (rv M k (2^k) i).testBit j=true↔eM k M i j := by
  constructor
  · intro hb
    have hj : j < k := by
      unfold rv at hb;simp only [nmod,ndiv,npow,nmul,tbM2] at hb
      exact of_decide_eq_true ((baet _ _).mp hb).1
    have hne : i≠j := fun h=>by subst h;rw [sOKi hs hi] at hb;exact bnc hb
    exact ⟨hi,hj,hne,hb⟩
  · exact fun h=>h.2.2.2
lemma rvhf (M k v u : ℕ) (hu : k≤ u) :
    (rv M k (2^k) v).testBit u=false := by
  unfold rv;simp only [nmod,ndiv,npow,nmul,tbM2];simp [show ¬ u < k by omega]
def EP (k M s : ℕ) (i j : Fin (k+1)) : Prop :=
  if i.val=0 then j.val≠0∧s.testBit (j.val - 1)=true
  else if j.val=0 then s.testBit (i.val - 1)=true
  else eM k M (i.val - 1) (j.val - 1)∧¬ (s.testBit (i.val - 1)=true∧s.testBit (j.val - 1)=true)
lemma EP_symm {k M s : ℕ} (hs : sOK k M=true) (x y : Fin (k+1)) :
    EP k M s x y↔EP k M s y x := by
  unfold EP
  by_cases hx : x.val=0
  · by_cases hy : y.val=0
    · rw [if_pos hx,if_pos hy];exact ⟨fun h=>absurd hy h.1,fun h=>absurd hx h.1⟩
    · rw [if_pos hx,if_neg hy,if_pos hx];exact ⟨fun h=>h.2,fun h=>⟨hy,h⟩⟩
  · by_cases hy : y.val=0
    · rw [if_neg hx,if_pos hy,if_pos hy];exact ⟨fun h=>⟨hx,h⟩,fun h=>h.2⟩
    · rw [if_neg hx,if_neg hy,if_neg hy,if_neg hx,eMc hs];exact and_congr Iff.rfl (not_congr and_comm)
lemma EP_irrefl {k M s : ℕ} (x : Fin (k+1)) : ¬ EP k M s x x := by
  unfold EP;by_cases hx : x.val=0
  · rw [if_pos hx];exact fun h=>h.1 hx
  · rw [if_neg hx,if_neg hx];exact fun h=>h.1.2.2.1 rfl
def eD (k M s : ℕ) (x : Fin (k+1)) : ℕ := by
  classical exact (univ.filter (fun y : Fin (k+1)=>EP k M s x y)).card
def eNS (k M s : ℕ) (x : Fin (k+1)) : ℕ := by
  classical exact ∑ y ∈ univ.filter (fun y : Fin (k+1)=>EP k M s x y),eD k M s y
def Good (A : ℕ→ List ℕ) (k M s : ℕ) : Prop :=
  (∃ v : Fin k,¬ s.testBit v.val=true∧∀ u : Fin k,s.testBit u.val=true→ ¬ eM k M u.val v.val) ∨
  (∃ x y : Fin (k+1),x≠y∧¬ EP k M s x y∧∀ z,¬ (EP k M s x z∧EP k M s y z)) ∨
  ((8≤ eD k M s 0)∨(∃ g : Fin 8 ↪ Fin (k+1),∀ x y,x≠y→ ¬ EP k M s (g x) (g y))) ∨
  (∃ u : Fin k,eD k M s u.succ < eD k M s 0) ∨
  (∃ u : Fin k,eD k M s u.succ=eD k M s 0∧eNS k M s u.succ < eNS k M s 0) ∨
  (∃ f : Fin 9 ↪ Fin (k+1),∀ x y,T9.Adj x y→ ¬ EP k M s (f x) (f y)) ∨
  ∃ b ∈ A (k+1),∃ f : Fin (k+1) ≃ Fin (k+1),∀ x y,EP k M s x y↔eM (k+1) b (f x).val (f y).val
theorem covers_mindeg (A : ℕ→ List ℕ)
    (init : 0 ∈ A 0) (finalRow : A 17=[])
    (steps : ∀ k < 17,∀ p ∈ A k,∀ s : Fin (2^k),Good A k p s.val) :
    ∀ H : SimpleGraph (Fin 17),H.CliqueFree 3→ T9 ⊑ Hᶜ := by
  classical
  have classify : ∀ k≤ 17,∀ (H : SimpleGraph (Fin k)),
      Maximal (fun D : SimpleGraph (Fin k)=>D.CliqueFree 3) H →
      (¬ T9 ⊑ Hᶜ)→ (¬ (⊤ : SimpleGraph (Fin 8)) ⊑ Hᶜ) →
      ∃ b ∈ A k,∃ e : Fin k ≃ Fin k,∀ x y,H.Adj x y↔eM k b (e x).val (e y).val := by
    intro k;induction k with
    | zero=>intro _ H _ _ _;exact ⟨0,init,Equiv.refl _,fun x=>Fin.elim0 x⟩
    | succ k ih =>
      intro hk H hm avoidT9 avoidK8
      let sc : Fin (k+1)→ ℕ := fun v =>
        H.degree v*((k+1)*(k+1)+1)+∑ w ∈ H.neighborFinset v,H.degree w
      obtain ⟨v0,_,hv0⟩ := exists_min_image univ sc univ_nonempty
      let τ : Fin (k+1) ≃ Fin (k+1) := Equiv.swap 0 v0
      let H' : SimpleGraph (Fin (k+1)) := H.comap τ
      let isoτ : H' ≃g H := { toEquiv := τ,map_rel_iff' := Iff.rfl }
      have hm' : Maximal (fun D : SimpleGraph (Fin (k+1))=>D.CliqueFree 3) H' := by
        refine ⟨hm.1.comap ⟨isoτ.toCopy⟩,fun D hD hle=>?_⟩
        let isoBack : D.comap τ.symm ≃g D := { toEquiv := τ.symm,map_rel_iff' := Iff.rfl }
        have hmax := hm.2 (hD.comap ⟨isoBack.toCopy⟩) fun a b hab =>
          hle (show H.Adj (τ (τ.symm a)) (τ (τ.symm b)) by simpa using hab)
        intro a b hab
        exact hmax (show D.Adj (τ.symm (τ a)) (τ.symm (τ b)) by simpa using hab)
      have avoidT9' : ¬ T9 ⊑ H'ᶜ := fun h=>avoidT9 (h.trans ⟨(Embedding.complEquiv isoτ.toEmbedding).toCopy⟩)
      have avoidK8' : ¬ (⊤ : SimpleGraph (Fin 8)) ⊑ H'ᶜ := fun h=>avoidK8 (h.trans ⟨(Embedding.complEquiv isoτ.toEmbedding).toCopy⟩)
      have hdegτ : ∀ x : Fin (k+1),H'.degree x=H.degree (τ x) := fun x=>by
        unfold SimpleGraph.degree
        refine card_bij (fun y _=>τ y)
          (fun y hy=>(mem_neighborFinset H (τ x) (τ y)).mpr ((mem_neighborFinset H' x y).mp hy))
          (fun _ _ _ _ h=>τ.injective h)
          (fun z hz=>⟨τ.symm z,(mem_neighborFinset H' x (τ.symm z)).mpr (by
            show H.Adj (τ x) (τ (τ.symm z));simpa using (mem_neighborFinset H (τ x) z).mp hz),τ.apply_symm_apply z⟩)
      have hsumτ : ∀ x : Fin (k+1),
          (∑ w ∈ H'.neighborFinset x,H'.degree w)=∑ w ∈ H.neighborFinset (τ x),H.degree w := fun x =>
        sum_bij (fun y _=>τ y)
          (fun y hy=>(mem_neighborFinset H (τ x) (τ y)).mpr ((mem_neighborFinset H' x y).mp hy))
          (fun _ _ _ _ h=>τ.injective h)
          (fun z hz=>⟨τ.symm z,(mem_neighborFinset H' x (τ.symm z)).mpr (by
            show H.Adj (τ x) (τ (τ.symm z));simpa using (mem_neighborFinset H (τ x) z).mp hz),τ.apply_symm_apply z⟩)
          (fun y _=>hdegτ y)
      have hsum_le : ∀ x : Fin (k+1),∑ w ∈ H.neighborFinset x,H.degree w≤ (k+1)*(k+1) := fun x =>
        calc ∑ w ∈ H.neighborFinset x,H.degree w
            ≤ ∑ _w ∈ H.neighborFinset x,(k+1) := sum_le_sum fun w _=>le_trans (H.degree_lt_card_verts w).le (by simp)
          _=(H.neighborFinset x).card*(k+1) := by simp
          _≤ (k+1)*(k+1) := Nat.mul_le_mul_right _ (le_trans (card_le_univ _) (by simp))
      have hmin0 : ∀ x : Fin (k+1),H'.degree 0≤ H'.degree x ∧
          (H'.degree x=H'.degree 0 →
            ∑ w ∈ H'.neighborFinset 0,H'.degree w≤ ∑ w ∈ H'.neighborFinset x,H'.degree w) := by
        intro x
        have hsc := hv0 (τ x) (fmUv _)
        rw [hdegτ 0,hdegτ x,hsumτ 0,hsumτ x,Equiv.swap_apply_left]
        dsimp only [sc] at hsc
        have hsb0 := hsum_le v0;have hsbx := hsum_le (τ x)
        set M := (k+1)*(k+1)+1
        constructor
        · by_contra hgt;push Not at hgt
          have h1 : H.degree (τ x)*M+M≤ H.degree v0*M := by
            have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hgt);rwa [Nat.succ_mul] at this
          omega
        · intro heq;rw [heq] at hsc;omega
      obtain ⟨P,S,hP,noT9P,noK8P,dom,mem,old⟩ := saturated_parent H' hm' avoidT9' avoidK8'
      obtain ⟨p,hp,e,code⟩ := ih (Nat.le_of_succ_le hk) P hP noT9P noK8P
      obtain ⟨w,hw,enc⟩ := mask_of_set (S.map e.toEmbedding)
      have mask (i : Fin k) : w.testBit (e i).val=true↔i ∈ S := (enc (e i)).trans (mem_map' ..)
      let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
      have f0 : f 0=0 := (finSuccEquiv k).injective (by simp [f])
      have fs (i : Fin k) : f i.succ=(e i).succ := (finSuccEquiv k).injective (by simp [f])
      have lift (x y : Fin (k+1)) : H'.Adj x y↔EP k p w (f x) (f y) := by
        revert y
        refine Fin.cases (fun y=>Fin.cases (by simp [f0,EP]) (fun j=>by simpa [f0,fs,EP,mask] using (mem j).symm) y)
          (fun i y=>Fin.cases (by rw [H'.adj_comm];simpa [f0,fs,EP,mask] using (mem i).symm)
            (fun j=>by simpa only [fs,EP,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,mask,← code] using old i j) y) x
      have back (x y : Fin (k+1)) : H'.Adj (f.symm x) (f.symm y)↔EP k p w x y := by simpa using lift (f.symm x) (f.symm y)
      have hdeg_ep : ∀ x : Fin (k+1),eD k p w x=H'.degree (f.symm x) := fun x=>by
        unfold eD SimpleGraph.degree
        refine card_bij (fun y _=>f.symm y)
          (fun y hy=>(mem_neighborFinset H' _ _).mpr ((back x y).mpr (fmFl.mp hy).2))
          (fun _ _ _ _ h=>f.symm.injective h)
          (fun z hz=>⟨f z,fmFl.mpr ⟨fmUv _,(back x (f z)).mp (by simpa using (mem_neighborFinset H' _ _).mp hz)⟩,f.symm_apply_apply z⟩)
      have hsum_ep : ∀ x : Fin (k+1),eNS k p w x=∑ y ∈ H'.neighborFinset (f.symm x),H'.degree y := fun x=>by
        unfold eNS
        refine sum_bij (fun y _=>f.symm y)
          (fun y hy=>(mem_neighborFinset H' _ _).mpr ((back x y).mpr (fmFl.mp hy).2))
          (fun _ _ _ _ h=>f.symm.injective h)
          (fun z hz=>⟨f z,fmFl.mpr ⟨fmUv _,(back x (f z)).mp (by simpa using (mem_neighborFinset H' _ _).mp hz)⟩,f.symm_apply_apply z⟩)
          (fun y _=>hdeg_ep y)
      have hf0_symm : f.symm 0=0 := f.injective (by simp [f0])
      rcases steps k hk p hp ⟨w,hw⟩ with
        ⟨v,none,unhit⟩ | ⟨x,y,ne,miss,empty⟩ | (hdeg8 | ⟨g,hit⟩) | ⟨u,hlt⟩ | ⟨u,heq,hsumlt⟩ | ⟨g,hit⟩ | ⟨b,hb,g,hg⟩
      · obtain ⟨i,hi,iv⟩ := dom (e.symm v) (fun hv=>none (by simpa using (mask _).mpr hv))
        exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
      · obtain ⟨z,xz,yz⟩ := saturation_witness hm' (f.symm.injective.ne ne) (fun a=>miss ((back x y).mp a))
        exact (empty (f z) ⟨by simpa using (lift _ z).mp xz,by simpa using (lift _ z).mp yz⟩).elim
      · rw [hdeg_ep 0,hf0_symm] at hdeg8
        obtain ⟨U,hUsub,hUcard⟩ := exists_subset_card_eq hdeg8
        have eU : Fin 8 ≃ U := Fintype.equivOfCardEq (by simp [hUcard])
        let emb : Fin 8 ↪ Fin (k+1) := eU.toEmbedding.trans (Function.Embedding.subtype _)
        exact (avoidK8' (isContained_iff_exists_le_comap.mpr ⟨emb,fun a b hab =>
          ⟨emb.injective.ne hab,fun hadj=>H'.isIndepSet_neighborSet_of_triangleFree hm'.1 0
            ((mem_neighborFinset H' 0 _).mp (hUsub (eU a).property))
            ((mem_neighborFinset H' 0 _).mp (hUsub (eU b).property)) (emb.injective.ne hab) hadj⟩⟩)).elim
      · let h := g.trans f.symm.toEmbedding
        exact (avoidK8' (isContained_iff_exists_le_comap.mpr ⟨h,fun i j hij =>
          ⟨h.injective.ne hij,fun adj=>hit i j hij ((back (g i) (g j)).mp adj)⟩⟩)).elim
      · rw [hdeg_ep u.succ,hdeg_ep 0,hf0_symm] at hlt
        exact (Nat.not_lt_of_ge (hmin0 (f.symm u.succ)).1 hlt).elim
      · rw [hdeg_ep u.succ,hdeg_ep 0,hf0_symm] at heq
        rw [hsum_ep u.succ,hsum_ep 0,hf0_symm] at hsumlt
        exact (Nat.not_lt_of_ge ((hmin0 (f.symm u.succ)).2 heq) hsumlt).elim
      · let h := g.trans f.symm.toEmbedding
        exact (avoidT9' ⟨Hom.toCopy { toFun := h,map_rel' := fun {i j} a =>
          ⟨h.injective.ne a.ne,fun adj=>hit i j a ((back (g i) (g j)).mp adj)⟩ } h.injective⟩).elim
      · exact ⟨b,hb,(τ.symm.trans f).trans g,fun x y =>
          (show H.Adj x y↔H'.Adj (τ.symm x) (τ.symm y) by show H.Adj x y↔H.Adj (τ (τ.symm x)) (τ (τ.symm y));simp).trans
            ((lift (τ.symm x) (τ.symm y)).trans (hg (f (τ.symm x)) (f (τ.symm y))))⟩
  intro H ht
  let fam : Set (SimpleGraph (Fin 17)) := {D | D.CliqueFree 3}
  obtain ⟨P,leP,hm⟩ := fam.toFinite.exists_le_maximal (show H ∈ fam from ht)
  by_contra miss
  have avoidT9 : ¬ T9 ⊑ Pᶜ := fun h=>miss (h.mono_right (compl_le_compl leP))
  obtain ⟨_,hb,_⟩ := classify 17 le_rfl P hm avoidT9 (fun hK8=>avoidT9 (no_indep_eight P hm.1 hK8))
  simp [finalRow] at hb
def pop8 (x : ℕ) : ℕ :=
  lN (Nat.add (Nat.land x 0x55) (Nat.land (Nat.div x 2) 0x55)) fun x =>
  lN (Nat.add (Nat.land x 0x33) (Nat.land (Nat.div x 4) 0x33)) fun x =>
  Nat.add (Nat.land x 0x0f) (Nat.div x 16)
def pop4 (x : ℕ) : ℕ :=
  lN (Nat.add (Nat.land x 5) (Nat.land (Nat.div x 2) 5)) fun x =>
  Nat.add (Nat.land x 3) (Nat.div x 4)
def pop2 (x : ℕ) : ℕ := Nat.add (Nat.land x 1) (Nat.div x 2)
def p16 (x : ℕ) : ℕ :=
  lN (Nat.add (Nat.land x 0x5555) (Nat.land (Nat.div x 2) 0x5555)) fun x =>
  lN (Nat.add (Nat.land x 0x3333) (Nat.land (Nat.div x 4) 0x3333)) fun x =>
  lN (Nat.add (Nat.land x 0x0f0f) (Nat.land (Nat.div x 16) 0x0f0f)) fun x =>
  Nat.add (Nat.land x 0x00ff) (Nat.div x 256)
def p17 (x : ℕ) : ℕ :=
  lN (Nat.land x 0xffff) fun lo=>Nat.add (p16 lo) (Nat.div x 65536)
lemma testBit_add_mul256 (a b : ℕ) (ha : a < 256) (i : ℕ) :
    (a+256*b).testBit i=if i < 8 then a.testBit i else b.testBit (i - 8) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 8
  · rw [if_pos hi,Nat.testBit_eq_decide_div_mod_eq]
    have h256 : 256=2^i*2^(8 - i) := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    have heven : 2 ∣ 2^(8 - i) := ⟨2^(7 - i),by
      rw [← Nat.pow_succ',Nat.succ_eq_add_one,show 7 - i+1=8 - i by omega]⟩
    obtain ⟨m,hm⟩ := heven
    rw [h256,Nat.mul_assoc,Nat.add_mul_div_left _ _ (n2p i),hm,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  · rw [if_neg hi,Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2^i=256*2^(i - 8) := by
      rw [show (256 : ℕ)=2^8 by rfl,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [hpow,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by norm_num),Nat.div_eq_of_lt ha,zero_add]
lemma land_mul256 (a b c d : ℕ) (ha : a < 256) (hc : c < 256) :
    (a+256*b)&&&(c+256*d)=(a&&&c)+256*(b&&&d) := by
  apply netb;intro i
  have hac : a&&&c < 256 := lt_of_le_of_lt Nat.and_le_left ha
  rw [tba,testBit_add_mul256 a b ha,testBit_add_mul256 c d hc,testBit_add_mul256 _ _ hac]
  split_ifs <;> rw [tba]
lemma div_mul256_land (a b c d s : ℕ) (ha : a < 256) (hc : c < 256)
    (hs : s≤ 8) (hhigh : ∀ j,8 - s≤ j→ j < 8→ c.testBit j=false) :
    ((a+256*b)/2^s)&&&(c+256*d) =
      ((a/2^s)&&&c)+256*((b/2^s)&&&d) := by
  apply netb;intro i
  have hac : (a/2^s)&&&c < 256 := lt_of_le_of_lt Nat.and_le_right hc
  rw [tba,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,
    testBit_add_mul256 a b ha,testBit_add_mul256 c d hc,testBit_add_mul256 _ _ hac]
  by_cases hi : i < 8
  · simp only [hi,if_true];rw [tba,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    by_cases his : s+i < 8
    · simp [his]
    · simp [his,hhigh i (by omega) hi]
  · simp only [hi,if_false,show ¬ s+i < 8 by omega]
    rw [tba,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight];congr 2;omega
lemma pop8_step_lt (x : ℕ) :
    let y := (x&&&0x55)+((x/2)&&&0x55)
    let z := (y&&&0x33)+((y/4)&&&0x33)
    y < 256∧z < 256∧(z&&&0x0f)+((z/16)&&&0x0f) < 256 := by
  dsimp only
  set y := (x&&&0x55)+((x/2)&&&0x55)
  set z := (y&&&0x33)+((y/4)&&&0x33)
  have h1 : x&&&0x55≤ 0x55 := Nat.and_le_right
  have h2 : (x/2)&&&0x55≤ 0x55 := Nat.and_le_right
  have h3 : y&&&0x33≤ 0x33 := Nat.and_le_right
  have h4 : (y/4)&&&0x33≤ 0x33 := Nat.and_le_right
  have h5 : z&&&0x0f≤ 0x0f := Nat.and_le_right
  have h6 : (z/16)&&&0x0f≤ 0x0f := Nat.and_le_right
  exact ⟨by omega,by omega,by omega⟩
lemma p16sp (lo hi : ℕ) (hlo : lo < 256) :
    p16 (lo+256*hi)=pop8 lo+pop8 hi := by
  unfold p16 pop8;simp only [lNe,nadd,ndiv,nland]
  have hlo1 := (pop8_step_lt lo).1;have hlo2 := (pop8_step_lt lo).2.1;have hlo3 := (pop8_step_lt lo).2.2
  have hl1 := land_mul256 lo hi 0x55 0x55 hlo (by norm_num)
  have hs1 : ((lo+256*hi)/2)&&&(0x55+256*0x55)=((lo/2)&&&0x55)+256*((hi/2)&&&0x55) :=
    div_mul256_land lo hi 0x55 0x55 1 hlo (by norm_num) (by norm_num) (fun j hj1 hj2=>by interval_cases j;rfl)
  rw [show (0x5555 : ℕ)=0x55+256*0x55 by rfl,hl1,hs1]
  rw [show ((lo&&&0x55)+256*(hi&&&0x55))+(((lo/2)&&&0x55)+256*((hi/2)&&&0x55)) =
      ((lo&&&0x55)+((lo/2)&&&0x55))+256*((hi&&&0x55)+((hi/2)&&&0x55)) by ring]
  set lo1 := (lo&&&0x55)+((lo/2)&&&0x55);set hi1 := (hi&&&0x55)+((hi/2)&&&0x55)
  have hl2 := land_mul256 lo1 hi1 0x33 0x33 hlo1 (by norm_num)
  have hs2 : ((lo1+256*hi1)/4)&&&(0x33+256*0x33)=((lo1/4)&&&0x33)+256*((hi1/4)&&&0x33) :=
    div_mul256_land lo1 hi1 0x33 0x33 2 hlo1 (by norm_num) (by norm_num) (fun j hj1 hj2=>by interval_cases j <;> rfl)
  rw [show (0x3333 : ℕ)=0x33+256*0x33 by rfl,hl2,hs2]
  rw [show ((lo1&&&0x33)+256*(hi1&&&0x33))+(((lo1/4)&&&0x33)+256*((hi1/4)&&&0x33)) =
      ((lo1&&&0x33)+((lo1/4)&&&0x33))+256*((hi1&&&0x33)+((hi1/4)&&&0x33)) by ring]
  set lo2 := (lo1&&&0x33)+((lo1/4)&&&0x33);set hi2 := (hi1&&&0x33)+((hi1/4)&&&0x33)
  have hl3 := land_mul256 lo2 hi2 0x0f 0x0f hlo2 (by norm_num)
  have hs3 : ((lo2+256*hi2)/16)&&&(0x0f+256*0x0f)=((lo2/16)&&&0x0f)+256*((hi2/16)&&&0x0f) :=
    div_mul256_land lo2 hi2 0x0f 0x0f 4 hlo2 (by norm_num) (by norm_num) (fun j hj1 hj2=>by interval_cases j <;> rfl)
  rw [show (0x0f0f : ℕ)=0x0f+256*0x0f by rfl,hl3,hs3]
  rw [show ((lo2&&&0x0f)+256*(hi2&&&0x0f))+(((lo2/16)&&&0x0f)+256*((hi2/16)&&&0x0f)) =
      ((lo2&&&0x0f)+((lo2/16)&&&0x0f))+256*((hi2&&&0x0f)+((hi2/16)&&&0x0f)) by ring]
  set lo3 := (lo2&&&0x0f)+((lo2/16)&&&0x0f);set hi3 := (hi2&&&0x0f)+((hi2/16)&&&0x0f)
  have hand_lt : ∀ m k,m < 2^k→ m&&&(2^k - 1)=m := fun m k hm=>by
    apply netb;intro i;rw [tba,tb2s]
    by_cases h : i < k
    · simp [h]
    · simp [h,tblfg hm (by omega : k≤ i)]
  have hhi2 : hi2 < 256 := (pop8_step_lt hi).2.1
  have hlo2' : lo2 < 256 := hlo2
  have hlo3_eq : lo3&&&0xff=lo3 := hand_lt lo3 8 hlo3
  have hdiv : (lo3+256*hi3)/256=hi3 := by rw [Nat.add_mul_div_left _ _ (by norm_num),Nat.div_eq_of_lt hlo3,zero_add]
  have hlo_div : (lo2/16)&&&0x0f=lo2/16 := hand_lt (lo2/16) 4 (by omega)
  have hhi_div : (hi2/16)&&&0x0f=hi2/16 := hand_lt (hi2/16) 4 (by omega)
  rw [show (0x00ff : ℕ)=0xff+256*0 by rfl,land_mul256 lo3 hi3 0xff 0 hlo3 (by norm_num),
    hlo3_eq,hdiv,Nat.and_zero,mul_zero,add_zero]
  simp only [lo3,hi3,hlo_div,hhi_div]
def pop8Ref (x : ℕ) : ℕ :=
  (x%2)+(x/2%2)+(x/4%2)+(x/8%2) +
  (x/16%2)+(x/32%2)+(x/64%2)+(x/128%2)
lemma pop8_eq_ref (x : ℕ) (hx : x < 256) : pop8 x=pop8Ref x := by
  have hall : aBl (fun a=>Nat.beq (pop8 a) (pop8Ref a)) 256=true := by decide +kernel
  exact eqb ((aBli _ _).mp hall x hx)
lemma pop8_eq (x : ℕ) (hx : x < 256) :
    pop8 x=((range 8).filter (fun i=>x.testBit i=true)).card := by
  rw [pop8_eq_ref x hx,card_filter];unfold pop8Ref
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.testBit_eq_decide_div_mod_eq,
    show (2^0 : ℕ)=1 by rfl,show (2^1 : ℕ)=2 by rfl,show (2^2 : ℕ)=4 by rfl,
    show (2^3 : ℕ)=8 by rfl,show (2^4 : ℕ)=16 by rfl,show (2^5 : ℕ)=32 by rfl,
    show (2^6 : ℕ)=64 by rfl,show (2^7 : ℕ)=128 by rfl,Nat.div_one]
  have hb : ∀ d,x/d%2=if decide (x/d%2=1)=true then 1 else 0 := fun d=>by
    have : x/d%2 < 2 := nml _ (by norm_num)
    split_ifs with h <;> simp only [dete] at h <;> omega
  have hb0 : x%2=if decide (x%2=1)=true then 1 else 0 := by
    have : x%2 < 2 := nml _ (by norm_num)
    split_ifs with h <;> simp only [dete] at h <;> omega
  conv_lhs=>rw [hb0,hb 2,hb 4,hb 8,hb 16,hb 32,hb 64,hb 128]
lemma p16e (x : ℕ) (hx : x < 65536) :
    p16 x=((range 16).filter (fun i=>x.testBit i=true)).card := by
  have hlo : x%256 < 256 := nml _ (by norm_num)
  have hhi : x/256 < 256 := by omega
  have hdecomp : x=x%256+256*(x/256) := by omega
  conv_lhs=>rw [hdecomp]
  rw [p16sp _ _ hlo,pop8_eq _ hlo,pop8_eq _ hhi,card_filter,card_filter,card_filter,
    show (16 : ℕ)=8+8 by rfl,sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi=>?_
    have hi8 : i < 8 := mem_range.mp hi
    have htb : x.testBit i=(x%256).testBit i := by
      conv_lhs=>rw [hdecomp];rw [testBit_add_mul256 _ _ hlo,if_pos hi8]
    rw [htb]
  · refine sum_congr rfl fun i hi=>?_
    have htb : x.testBit (8+i)=(x/256).testBit i := by
      conv_lhs=>rw [hdecomp];rw [testBit_add_mul256 _ _ hlo,if_neg (by omega),Nat.add_sub_cancel_left]
    rw [htb]
lemma p17e (x : ℕ) (hx : x < 131072) :
    p17 x=((range 17).filter (fun i=>x.testBit i=true)).card := by
  unfold p17;simp only [lNe,nadd,ndiv,nland]
  have hlo : x&&&0xffff < 65536 := by have : x&&&0xffff≤ 0xffff := Nat.and_le_right;omega
  rw [p16e _ hlo,card_filter,card_filter]
  rw [sum_range_succ (f := fun i=>if x.testBit i=true then 1 else 0)]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun i hi=>?_
    have hi16 : i < 16 := mem_range.mp hi
    have hff : (0xffff : ℕ)=2^16 - 1 := by norm_num
    rw [tba,hff,tb2s,det hi16,Bool.and_true]
  · have h65 : (2^16 : ℕ)=65536 := by norm_num
    have hlt2 : x/65536 < 2 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq,h65,Nat.mod_eq_of_lt hlt2]
    split_ifs with h <;> simp only [dete] at h <;> omega
lemma p16cf {k : ℕ} (hk : k≤ 16) (x : ℕ) (hx : x < 2^k) :
    p16 x=(univ.filter (fun u : Fin k=>x.testBit u.val=true)).card := by
  rw [p16e x (lt_of_lt_of_le hx (plpr (by norm_num) hk))]
  refine card_bij (fun i hi=>⟨i,by
      have hm := (fmFl.mp hi).2;by_contra hge
      rw [tblfg hx (by omega : k≤ i)] at hm;exact bnc hm⟩)
    (fun i hi=>by simp [(fmFl.mp hi).2])
    (fun _ _ _ _ h=>congrArg Fin.val h)
    (fun u hu=>⟨u.val,fmFl.mpr ⟨mem_range.mpr (by omega),(fmFl.mp hu).2⟩,Fin.ext rfl⟩)
def ge2 (m : ℕ) : Bool := !Nat.beq (Nat.land m (Nat.sub m 1)) 0
def ge3 (m : ℕ) : Bool :=
  lN (Nat.land m (Nat.sub m 1)) fun m1=>!Nat.beq (Nat.land m1 (Nat.sub m1 1)) 0
lemma land_pred_drops_one (m : ℕ) (hm : m≠0) :
    ∃ a,m.testBit a=true∧(Nat.land m (Nat.sub m 1)).testBit a=false := by
  classical
  have hex := etbnz hm
  let a := Nat.find hex
  have ha : m.testBit a=true := Nat.find_spec hex
  have hmod : m%2^a=0 := by
    apply netb;intro i;rw [tbM2,Nat.zero_testBit]
    by_cases hi : i < a
    · have hmin : m.testBit i=false := by
        cases hb : m.testBit i
        · rfl
        · exact absurd hb (Nat.find_min hex hi)
      simp [hi,hmin]
    · simp [hi]
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hqodd : q%2=1 := by
    rw [hq,Nat.testBit_eq_decide_div_mod_eq,Nat.mul_div_cancel_left _ (n2p a)] at ha
    exact of_decide_eq_true ha
  have hm1 : m - 1=2^a*(q - 1)+(2^a - 1) := by
    rw [hq];have h2 : 1≤ 2^a := Nat.one_le_two_pow
    have : 2^a*q=2^a*(q - 1)+2^a := by rw [← Nat.mul_add_one,Nat.sub_add_cancel (by omega)]
    omega
  have hbm1 : (m - 1).testBit a=false := by
    rw [hm1,Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (n2p a),
      Nat.div_eq_of_lt (Nat.sub_lt (n2p a) Nat.zero_lt_one),zero_add]
    simp [show (q - 1)%2=0 by omega]
  exact ⟨a,ha,by change (m&&&(m - 1)).testBit a=false;rw [tba,hbm1,Bool.and_false]⟩
lemma exists_two_of_ge2 {m : ℕ} (h : ge2 m=true) :
    ∃ a b,a≠b∧m.testBit a=true∧m.testBit b=true := by
  unfold ge2 at h;rw [Bool.not_eq_true'] at h
  have hne : Nat.land m (Nat.sub m 1)≠0 := fun e=>by rw [e] at h;exact bnc h
  obtain ⟨a,ha,ha_drop⟩ := land_pred_drops_one m (fun e=>by subst e;exact hne rfl)
  obtain ⟨b,hb⟩ := etbnz hne
  have hne_ab : a≠b := fun e=>by subst e;rw [ha_drop] at hb;exact bnc hb
  change (m&&&(m - 1)).testBit b=true at hb;rw [tba,baet] at hb
  exact ⟨a,b,hne_ab,ha,hb.1⟩
lemma exists_three_of_ge3 {m : ℕ} (h : ge3 m=true) :
    ∃ a b c,a≠b∧a≠c∧b≠c∧m.testBit a=true∧m.testBit b=true∧m.testBit c=true := by
  unfold ge3 at h;rw [lNe] at h
  obtain ⟨b,c,hbc,hb,hc⟩ := exists_two_of_ge2 (show ge2 (Nat.land m (Nat.sub m 1))=true from h)
  obtain ⟨a,ha,ha_drop⟩ := land_pred_drops_one m (fun e=>by subst e;change (0&&&(0 - 1)).testBit b=true at hb;simp at hb)
  have hab : a≠b := fun e=>by subst e;rw [ha_drop] at hb;exact bnc hb
  have hac : a≠c := fun e=>by subst e;rw [ha_drop] at hc;exact bnc hc
  change (m&&&(m - 1)).testBit b=true at hb;rw [tba,baet] at hb
  change (m&&&(m - 1)).testBit c=true at hc;rw [tba,baet] at hc
  exact ⟨a,b,c,hab,hac,hbc,ha,hb.1,hc.1⟩
lemma hall3_masks {m1 m2 m3 : ℕ}
    (hsub : ∀ x,m1.testBit x=true→ m2.testBit x=true)
    (h1 : m1≠0) (h3 : m3≠0)
    (h22 : ge2 m2=true) (h13 : ge2 (Nat.lor m1 m3)=true) (h23 : ge3 (Nat.lor m2 m3)=true) :
    ∃ f1 f2 f3,f1≠f2∧f1≠f3∧f2≠f3 ∧
      m1.testBit f1=true∧m2.testBit f2=true∧m3.testBit f3=true := by
  by_cases hex : ∃ f3,m3.testBit f3=true∧m2.testBit f3=false
  · obtain ⟨f3,hf3,hf3_not2⟩ := hex
    obtain ⟨f1,hf1⟩ := etbnz h1
    obtain ⟨a,b,hab,ha,hb⟩ := exists_two_of_ge2 h22
    by_cases hfa : f1=a
    · exact ⟨f1,b,f3,by omega,fun e=>by subst e;rw [hsub f1 hf1] at hf3_not2;exact bnc hf3_not2,
        fun e=>by subst e;rw [hb] at hf3_not2;exact bnc hf3_not2,hf1,hb,hf3⟩
    · exact ⟨f1,a,f3,hfa,fun e=>by subst e;rw [hsub f1 hf1] at hf3_not2;exact bnc hf3_not2,
        fun e=>by subst e;rw [ha] at hf3_not2;exact bnc hf3_not2,hf1,ha,hf3⟩
  · push Not at hex
    have hor23 : Nat.lor m2 m3=m2 := by
      apply netb;intro i;change (m2|||m3).testBit i=m2.testBit i;rw [tbo]
      cases h3i : m3.testBit i
      · simp
      · have h2i : m2.testBit i=true := by cases h2 : m2.testBit i <;> [exact (hex i h3i h2).elim;rfl]
        simp [h2i]
    rw [hor23] at h23
    obtain ⟨u,v,w,huv,huw,hvw,hu,hv,hw⟩ := exists_three_of_ge3 h23
    have h13_pair : ∃ f1 f3,f1≠f3∧m1.testBit f1=true∧m3.testBit f3=true := by
      obtain ⟨p,q,hpq,hp,hq⟩ := exists_two_of_ge2 h13
      change (m1|||m3).testBit p=true at hp;change (m1|||m3).testBit q=true at hq
      rw [tbo,boet] at hp hq
      obtain ⟨x1,hx1⟩ := etbnz h1;obtain ⟨x3,hx3⟩ := etbnz h3
      by_cases hne : x1≠x3
      · exact ⟨x1,x3,hne,hx1,hx3⟩
      · push Not at hne;subst hne
        by_cases hpx : p≠x1
        · rcases hp with hp1 | hp3
          · exact ⟨p,x1,hpx,hp1,hx3⟩
          · exact ⟨x1,p,hpx.symm,hx1,hp3⟩
        · push Not at hpx;subst hpx
          rcases hq with hq1 | hq3
          · exact ⟨q,p,hpq.symm,hq1,hx3⟩
          · exact ⟨p,q,hpq,hx1,hq3⟩
    obtain ⟨f1,f3,hf13,hf1,hf3⟩ := h13_pair
    by_cases hu_ok : u≠f1∧u≠f3
    · exact ⟨f1,u,f3,hu_ok.1.symm,hf13,hu_ok.2,hf1,hu,hf3⟩
    · by_cases hv_ok : v≠f1∧v≠f3
      · exact ⟨f1,v,f3,hv_ok.1.symm,hf13,hv_ok.2,hf1,hv,hf3⟩
      · exact ⟨f1,w,f3,by omega,hf13,by omega,hf1,hw,hf3⟩
def mRLA (p2k : ℕ) : ℕ→ ℕ→ List ℕ :=
  Nat.rec (fun _=>[]) (fun _ rec m=>lN (Nat.mod m p2k) fun r=>r :: rec (Nat.div m p2k))
def mRL (M k p2k : ℕ) : List ℕ := mRLA p2k k M
lemma mRLAs (k : ℕ) : ∀ len m,
    (mRLA (2^k) len m).length=len ∧
    ∀ j < len,(mRLA (2^k) len m).getD j 0=(m/2^(j*k))%2^k := by
  intro len;induction len with
  | zero=>intro _;exact ⟨rfl,fun _ hj=>by omega⟩
  | succ len ih =>
    intro m
    have hrec := ih (m/2^k)
    have hstep : mRLA (2^k) (len+1) m=(m%2^k) :: mRLA (2^k) len (m/2^k) := by
      change lN (Nat.mod m (2^k)) (fun r=>r :: mRLA (2^k) len (Nat.div m (2^k)))=_
      rw [lNe];rfl
    rw [hstep]
    refine ⟨by rw [List.length_cons,hrec.1],fun j hj=>?_⟩
    cases j with
    | zero=>simp [List.getD]
    | succ j =>
      simp only [List.getD,List.getElem?_cons_succ]
      rw [show (mRLA (2^k) len (m/2^k))[j]?.getD 0=(mRLA (2^k) len (m/2^k)).getD j 0 from rfl]
      rw [hrec.2 j (by omega),Nat.div_div_eq_div_mul,← Nat.pow_add,show k+j*k=(j+1)*k by ring]
lemma getL_mkRowList (M k : ℕ) {v : ℕ} (hv : v < k) :
    getL (mRL M k (2^k)) v=rv M k (2^k) v := by
  rw [getL_eq_getD,mRL,(mRLAs k k M).2 v hv];rfl
def mVRA (p2k : ℕ) : ℕ→ ℕ→ ℕ→ ℕ→ List VRec :=
  Nat.rec (fun _ _ _=>[]) (fun _ rec m v p2v =>
    lN (Nat.mod m p2k) fun rv =>
    lN (p16 rv) fun dv =>
      ⟨v,rv,dv,p2v⟩ :: rec (Nat.div m p2k) (Nat.add v 1) (Nat.mul p2v 2))
def mkVR (M k p2k : ℕ) : List VRec := mVRA p2k k M 0 1
def vrOK (k M : ℕ) (e : VRec) : Prop :=
  e.v < k∧e.r=rv M k (2^k) e.v∧e.d=p16 e.r∧e.b=2^e.v
lemma mVRAs (M k : ℕ) : ∀ len m v p2v,
    v+len≤ k→ m=M/2^(v*k)→ p2v=2^v →
    (mVRA (2^k) len m v p2v).length=len ∧
    (∀ e ∈ mVRA (2^k) len m v p2v,vrOK k M e) ∧
    (∀ j < len,(mVRA (2^k) len m v p2v).getD j ⟨0,0,0,0⟩ =
      ⟨v+j,rv M k (2^k) (v+j),p16 (rv M k (2^k) (v+j)),2^(v+j)⟩) := by
  intro len;induction len with
  | zero=>intro _ _ _ _ _ _;exact ⟨rfl,fun _ h=>absurd h List.not_mem_nil,fun _ hj=>by omega⟩
  | succ len ih =>
    intro m v p2v hvk hm hp2
    have hm' : m/2^k=M/2^((v+1)*k) := by
      rw [hm,Nat.div_div_eq_div_mul,← Nat.pow_add,show v*k+k=(v+1)*k by ring]
    have hrec := ih (m/2^k) (v+1) (p2v*2) (by omega) hm' (by rw [hp2,Nat.pow_succ])
    have hrv : m%2^k=rv M k (2^k) v := by rw [hm];rfl
    have hstep : mVRA (2^k) (len+1) m v p2v =
        ⟨v,m%2^k,p16 (m%2^k),p2v⟩ :: mVRA (2^k) len (m/2^k) (v+1) (p2v*2) := by
      change lN (Nat.mod m (2^k)) (fun rv=>lN (p16 rv) (fun dv =>
        ⟨v,rv,dv,p2v⟩ :: mVRA (2^k) len (Nat.div m (2^k)) (Nat.add v 1) (Nat.mul p2v 2)))=_
      rw [lNe,lNe];rfl
    rw [hstep]
    refine ⟨by simp [hrec.1],?_,?_⟩
    · intro e he;rcases lmc.mp he with rfl | he
      · dsimp only [vrOK];exact ⟨by omega,hrv,rfl,hp2⟩
      · exact hrec.2.1 e he
    · intro j hj;cases j with
      | zero=>simp [List.getD,hrv,hp2]
      | succ j =>
        simpa [List.getD,show v+1+j=v+(j+1) by omega] using hrec.2.2 j (by omega)
lemma mVRs (M k : ℕ) :
    (mkVR M k (2^k)).length=k ∧
    (∀ e ∈ mkVR M k (2^k),vrOK k M e) ∧
    (∀ j < k,(mkVR M k (2^k)).getD j ⟨0,0,0,0⟩ =
      ⟨j,rv M k (2^k) j,p16 (rv M k (2^k) j),2^j⟩) := by
  simpa [mkVR] using mVRAs M k k M 0 1 (by omega) (by simp) rfl
def mClA (vr : List VRec) : ℕ→ ℕ→ ℕ→ List ℕ :=
  Nat.rec (fun _ _=>[]) (fun _ rec i p2i =>
    lN (List.rec 0 (fun e _ acc =>
      cond (Nat.blt e.v i&&Nat.blt e.r p2i) (Nat.lor acc e.b) acc) vr) fun cm =>
      cm :: rec (Nat.add i 1) (Nat.mul p2i 2))
def mCl (vr : List VRec) (k : ℕ) : List ℕ := mClA vr (Nat.add k 1) 0 1
lemma closedFold_testBit {k M : ℕ} (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e) (i u : ℕ) :
    ((List.rec 0 (fun e _ acc=>cond (Nat.blt e.v i&&Nat.blt e.r (2^i)) (Nat.lor acc e.b) acc) vr : ℕ).testBit u=true) →
    u < k∧u < i∧rv M k (2^k) u < 2^i := by
  induction vr with
  | nil=>intro h;simp at h
  | cons e es ih =>
    intro h;have he := hvr e lmcs;have hes := fun x hx=>hvr x (lmco _ hx)
    change (cond (Nat.blt e.v i&&Nat.blt e.r (2^i)) (Nat.lor _ e.b) _).testBit u=true at h
    cases hc : (Nat.blt e.v i&&Nat.blt e.r (2^i))
    · rw [hc,cond_false] at h;exact ih hes h
    · rw [hc,cond_true] at h;change (_|||e.b).testBit u=true at h
      rw [tbo,boet] at h
      rcases h with h1 | h2
      · exact ih hes h1
      · rw [he.2.2.2,tb2,dete] at h2;subst h2
        rw [baet,nbLt,nbLt] at hc;exact ⟨he.1,hc.1,he.2.1 ▸ hc.2⟩
lemma mClAg {k M : ℕ} (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e) :
    ∀ m i p2i j,j < m→ p2i=2^i →
    ∀ u,((mClA vr m i p2i).getD j 0).testBit u=true →
      u < k∧u < i+j∧rv M k (2^k) u < 2^(i+j) := by
  intro m;induction m with
  | zero=>intro _ _ _ _ hj;omega
  | succ m ih =>
    intro i p2i j hj hp2 u hu
    have hstep : mClA vr (m+1) i p2i =
        (List.rec 0 (fun e _ acc=>cond (Nat.blt e.v i&&Nat.blt e.r p2i) (Nat.lor acc e.b) acc) vr) ::
        mClA vr m (i+1) (p2i*2) := by
      change lN _ (fun cm=>cm :: mClA vr m (Nat.add i 1) (Nat.mul p2i 2))=_
      rw [lNe];rfl
    rw [hstep] at hu
    cases j with
    | zero =>
      simp only [List.getD,List.getElem?_cons_zero,ogs,hp2] at hu
      simpa using closedFold_testBit vr hvr i u hu
    | succ j =>
      simp only [List.getD,List.getElem?_cons_succ] at hu
      have := ih (i+1) (p2i*2) j (by omega) (by rw [hp2,Nat.pow_succ]) u hu
      simpa [show i+1+j=i+(j+1) by omega] using this
lemma mClg {k M : ℕ} (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e)
    {i u : ℕ} (hi : i≤ k) (hu : ((mCl vr k).getD i 0).testBit u=true) :
    u < k∧u < i∧rv M k (2^k) u < 2^i := by
  simpa using mClAg vr hvr (k+1) 0 1 i (by omega) rfl u hu
def mLDA (vr : List VRec) : ℕ→ ℕ→ List ℕ :=
  Nat.rec (fun _=>[]) (fun _ rec s =>
    lN (List.rec 0 (fun e _ acc=>cond (Nat.blt e.d s) (Nat.lor acc e.b) acc) vr) fun lm =>
      lm :: rec (Nat.add s 1))
def mLD (vr : List VRec) : List ℕ := mLDA vr 9 0
lemma lowDFold_testBit {k M : ℕ} (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e) (s u : ℕ) :
    ((List.rec 0 (fun e _ acc=>cond (Nat.blt e.d s) (Nat.lor acc e.b) acc) vr : ℕ).testBit u=true) →
    u < k∧p16 (rv M k (2^k) u) < s := by
  induction vr with
  | nil=>intro h;simp at h
  | cons e es ih =>
    intro h;have he := hvr e lmcs;have hes := fun x hx=>hvr x (lmco _ hx)
    change (cond (Nat.blt e.d s) (Nat.lor _ e.b) _).testBit u=true at h
    cases hc : Nat.blt e.d s
    · rw [hc,cond_false] at h;exact ih hes h
    · rw [hc,cond_true] at h;change (_|||e.b).testBit u=true at h
      rw [tbo,boet] at h
      rcases h with h1 | h2
      · exact ih hes h1
      · rw [he.2.2.2,tb2,dete] at h2;subst h2
        rw [nbLt,he.2.2.1,he.2.1] at hc;exact ⟨he.1,hc⟩
lemma mLDAs {k M : ℕ} (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e) :
    ∀ m s,(mLDA vr m s).length=m ∧
      ∀ j < m,∀ u,((mLDA vr m s).getD j 0).testBit u=true →
        u < k∧p16 (rv M k (2^k) u) < s+j := by
  intro m;induction m with
  | zero=>intro _;exact ⟨rfl,fun _ hj=>by omega⟩
  | succ m ih =>
    intro s
    have hstep : mLDA vr (m+1) s =
        (List.rec 0 (fun e _ acc=>cond (Nat.blt e.d s) (Nat.lor acc e.b) acc) vr) :: mLDA vr m (s+1) := by
      change lN _ (fun lm=>lm :: mLDA vr m (Nat.add s 1))=_;rw [lNe]
    rw [hstep]
    refine ⟨by simp [(ih (s+1)).1],fun j hj u hu=>?_⟩
    cases j with
    | zero =>
      simp only [List.getD,List.getElem?_cons_zero,ogs] at hu
      simpa using lowDFold_testBit vr hvr s u hu
    | succ j =>
      simp only [List.getD,List.getElem?_cons_succ] at hu
      have := (ih (s+1)).2 j (by omega) u hu
      simpa [show s+1+j=s+(j+1) by omega] using this
lemma getL_mkLowD {k M : ℕ} (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e)
    {s u : ℕ} (hu : (getL (mLD vr) s).testBit u=true) :
    u < k∧p16 (rv M k (2^k) u) < s := by
  rw [getL_eq_getD] at hu
  have ⟨hlen,hget⟩ := mLDAs vr hvr 9 0
  by_cases hs : s < 9
  · simpa using hget s hs u hu
  · have h0 : (mLD vr).getD s 0=0 := by
      simp [mLD,List.getD,List.getElem?_eq_none (by omega : (mLDA vr 9 0).length≤ s)]
    rw [h0] at hu;simp at hu
lemma eD0g {k M i acc s : ℕ} (hik : i≤ k) (hk16 : k≤ 16)
    (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u) :
    p16 acc≤ eD k M s 0 := by
  classical
  rw [p16cf hk16 acc (lt_of_lt_of_le hacc (plpr (by norm_num) hik))]
  unfold eD
  refine card_le_card_of_injOn Fin.succ (fun u hu=>?_) (fun _ _ _ _ h=>Fin.succ_injective _ h)
  simp only [mem_coe,fmFl,fmUv,true_and] at hu ⊢
  have hui : u.val < i := by
    by_contra hge;rw [tblfg hacc (by omega : i≤ u.val)] at hu;exact bnc hu
  unfold EP
  simp only [Fin.val_zero,if_true,Fin.val_succ,Nat.add_one_ne_zero,ne_eq,not_false_eq_true,Nat.add_sub_cancel,true_and]
  rw [hs u.val hui];exact hu
lemma eDsf {k M s : ℕ} (hsym : sOK k M=true) (hk16 : k≤ 16)
    (u : Fin k) (hsu : s.testBit u.val=false) :
    eD k M s u.succ=p16 (rv M k (2^k) u.val) := by
  classical
  rw [p16cf hk16 _ (show rv M k (2^k) u.val < 2^k from nml _ (n2p k))];unfold eD
  refine card_bij (fun y hy=>⟨y.val - 1,by
    have hm := (fmFl.mp hy).2;unfold EP at hm
    simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at hm
    by_cases hy0 : y.val=0
    · simp [hy0,hsu] at hm
    · have := y.isLt;omega⟩)
    (fun y hy=>by
      have hm := (fmFl.mp hy).2;unfold EP at hm
      simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at hm
      by_cases hy0 : y.val=0
      · simp [hy0,hsu] at hm
      · simp only [hy0,if_false] at hm;simp [(rvtbi hsym u.isLt).2 hm.1])
    (fun y1 hy1 y2 hy2 h=>by
      have h1 := (fmFl.mp hy1).2;have h2 := (fmFl.mp hy2).2;unfold EP at h1 h2
      simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at h1 h2
      have hy10 : y1.val≠0 := fun e=>by simp [e,hsu] at h1
      have hy20 : y2.val≠0 := fun e=>by simp [e,hsu] at h2
      have hv : y1.val - 1=y2.val - 1 := congrArg Fin.val h;exact Fin.ext (by omega))
    (fun v hv=>⟨v.succ,by
      simp only [fmFl,fmUv,true_and] at hv ⊢;unfold EP
      simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,hsu,Bool.false_eq_true,false_and,not_false_eq_true,and_true]
      exact (rvtbi hsym u.isLt).1 hv,Fin.ext (by simp)⟩)
lemma eDsl {k M i acc s : ℕ} (hsym : sOK k M=true)
    (hk16 : k≤ 16) (hacc : acc < 2^i) (hs : ∀ v < i,s.testBit v=acc.testBit v)
    (u : Fin k) (hsu : s.testBit u.val=true) :
    eD k M s u.succ≤ 1+p16 (Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc)) := by
  classical
  have hmlt : Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc) < 2^k :=
    lt_of_le_of_lt Nat.and_le_left (nml _ (n2p k))
  rw [p16cf hk16 _ hmlt];unfold eD
  let F := univ.filter (fun y : Fin (k+1)=>EP k M s u.succ y)
  let G0 := univ.filter (fun v : Fin k=>(Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc)).testBit v.val=true)
  let G := G0.image Fin.succ
  have hFsub : F ⊆ insert (0 : Fin (k+1)) G := by
    intro y hy;have hep := (fmFl.mp hy).2
    refine Fin.cases (fun _=>mem_insert_self _ _) (fun v hv=>mem_insert_of_mem (mem_image.mpr ⟨v,?_,rfl⟩)) y hep
    simp only [G0,fmFl,fmUv,true_and];unfold EP at hv
    simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at hv
    have hsv_f : s.testBit v.val=false := by cases hsv : s.testBit v.val <;> [rfl;exact (hv.2 ⟨hsu,hsv⟩).elim]
    have haccv_f : acc.testBit v.val=false := by
      by_cases hvi : v.val < i
      · rw [← hs v.val hvi];exact hsv_f
      · exact tblfg hacc (by omega : i≤ v.val)
    change (rv M k (2^k) u.val&&&((2^k - 1)^^^acc)).testBit v.val=true
    rw [tba,tbx,tb2s,det v.isLt,haccv_f]
    simp [(rvtbi hsym u.isLt).2 hv.1]
  have h1 := card_le_card hFsub;have h2 := card_insert_le (0 : Fin (k+1)) G
  have h3 : G.card=G0.card := card_image_of_injective _ (Fin.succ_injective _)
  change F.card≤ 1+G0.card;omega
lemma eDst {k M acc s : ℕ} (hsym : sOK k M=true)
    (hk16 : k≤ 16) (hs : ∀ v < k,s.testBit v=acc.testBit v)
    (u : Fin k) (hsu : acc.testBit u.val=true) :
    eD k M s u.succ=1+p16 (Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc)) := by
  classical
  have hmlt : Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc) < 2^k :=
    lt_of_le_of_lt Nat.and_le_left (nml _ (n2p k))
  rw [p16cf hk16 _ hmlt];unfold eD
  let F := univ.filter (fun y : Fin (k+1)=>EP k M s u.succ y)
  let G0 := univ.filter (fun v : Fin k=>(Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc)).testBit v.val=true)
  let G := G0.image Fin.succ
  have hsu' : s.testBit u.val=true := by rw [hs u.val u.isLt];exact hsu
  have hFeq : F=insert (0 : Fin (k+1)) G := by
    ext y;refine Fin.cases (by simp [F,EP,hsu']) (fun v=>?_) y
    simp only [F,G,G0,mem_insert,Fin.succ_ne_zero,false_or,mem_image,fmFl,fmUv,true_and]
    constructor
    · intro hv;refine ⟨v,?_,rfl⟩;unfold EP at hv
      simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at hv
      have hsv_f : s.testBit v.val=false := by cases hsv : s.testBit v.val <;> [rfl;exact (hv.2 ⟨hsu',hsv⟩).elim]
      change (rv M k (2^k) u.val&&&((2^k - 1)^^^acc)).testBit v.val=true
      rw [tba,tbx,tb2s,det v.isLt,← hs v.val v.isLt,hsv_f]
      simp [(rvtbi hsym u.isLt).2 hv.1]
    · rintro ⟨w,hw,heq⟩;obtain rfl : w=v := Fin.succ_injective _ heq
      change (rv M k (2^k) u.val&&&((2^k - 1)^^^acc)).testBit w.val=true at hw
      rw [tba,tbx,tb2s,det w.isLt,baet] at hw
      have haccw : acc.testBit w.val=false := by cases hb : acc.testBit w.val <;> [rfl;(rw [hb] at hw;simp at hw)]
      unfold EP;simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
      exact ⟨(rvtbi hsym u.isLt).1 hw.1,fun ⟨_,hsw⟩=>by rw [hs w.val w.isLt,haccw] at hsw;exact bnc hsw⟩
  have h0notG : (0 : Fin (k+1)) ∉ G := by simp only [G,mem_image,not_exists,not_and];intro _ _;exact Fin.succ_ne_zero _
  change F.card=1+G0.card
  rw [hFeq,card_insert_of_notMem h0notG,card_image_of_injective _ (Fin.succ_injective _),add_comm]
lemma land_notAcc_eq_of_disj {k r acc : ℕ} (hr : r < 2^k) (hdisj : Nat.land r acc=0) :
    Nat.land r (Nat.xor (2^k - 1) acc)=r := by
  apply netb;intro j
  change (r&&&((2^k - 1)^^^acc)).testBit j=r.testBit j
  rw [tba,tbx,tb2s]
  by_cases hj : j < k
  · simp only [hj,decide_true]
    cases hrj : r.testBit j
    · simp
    · have h0 : (r&&&acc).testBit j=false := by change (Nat.land r acc).testBit j=false;rw [hdisj];simp
      rw [tba,hrj,Bool.true_and] at h0;simp [h0]
  · simp [tblfg hr (by omega : k≤ j)]
lemma prune2Pair_sound {k M i acc s : ℕ} (hsym : sOK k M=true)
    (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    {ex ey : VRec} (hex : vrOK k M ex) (hey : vrOK k M ey)
    (hx_lt : ex.v < i) (hy_lt : ey.v < i)
    (hx_in : acc.testBit ex.v=true) (hy_out : acc.testBit ey.v=false)
    (hno : Nat.beq (Nat.land ex.r ey.b) 0=true)
    (hcn : Nat.beq (Nat.land (Nat.land ex.r ey.r) acc) (Nat.land ex.r ey.r)=true) :
    ∃ x y : Fin (k+1),x≠y∧¬ EP k M s x y∧∀ z,¬ (EP k M s x z∧EP k M s y z) := by
  have sx : s.testBit ex.v=true := by rw [hs ex.v hx_lt];exact hx_in
  have sy : s.testBit ey.v=false := by rw [hs ey.v hy_lt];exact hy_out
  have hxy_f : (rv M k (2^k) ex.v).testBit ey.v=false := by
    have h0 := eqb hno
    have hb : (ex.r&&&ey.b).testBit ey.v=false := by change (Nat.land ex.r ey.b).testBit ey.v=false;rw [h0];simp
    rw [tba,hex.2.1,hey.2.2.2,tb2] at hb;simpa using hb
  have hsub := eqb hcn
  refine ⟨⟨ex.v+1,by have := hex.1;omega⟩,⟨ey.v+1,by have := hey.1;omega⟩,?_,?_,?_⟩
  · intro he;have : ex.v=ey.v := by simpa using he
    rw [this] at sx;rw [sx] at sy;exact bnc sy
  · unfold EP;simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    rintro ⟨he,_⟩;have htb := (rvtbi hsym hex.1).2 he;rw [hxy_f] at htb;exact bnc htb
  · intro z ⟨h1,h2⟩;unfold EP at h1 h2;simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at h1 h2
    by_cases hz : z.val=0
    · simp [hz,sy] at h2
    · simp only [hz,if_false] at h1 h2
      have bx : ex.r.testBit (z.val - 1)=true := by rw [hex.2.1];exact (rvtbi hsym hex.1).2 h1.1
      have by' : ey.r.testBit (z.val - 1)=true := by rw [hey.2.1];exact (rvtbi hsym hey.1).2 h2.1
      have hcnz : (Nat.land ex.r ey.r).testBit (z.val - 1)=true := by
        change (ex.r&&&ey.r).testBit (z.val - 1)=true;rw [tba,bx,by'];rfl
      have haccz : acc.testBit (z.val - 1)=true := by
        rw [← hsub] at hcnz;change (Nat.land ex.r ey.r&&&acc).testBit (z.val - 1)=true at hcnz
        rw [tba,baet] at hcnz;exact hcnz.2
      have hzi : z.val - 1 < i := by
        by_contra hge;rw [tblfg hacc (by omega : i≤ z.val - 1)] at haccz;exact bnc haccz
      exact h1.2 ⟨sx,by rw [hs _ hzi];exact haccz⟩
def p2F (acc : ℕ) (accL outL : List VRec) : Bool :=
  anyL (fun ex=>anyL (fun ey =>
    cond (Nat.beq (Nat.land ex.r ey.b) 0)
      (lN (Nat.land ex.r ey.r) fun cn=>Nat.beq (Nat.land cn acc) cn) false) outL) accL
def p2O (acc : ℕ) (e : VRec) (accL : List VRec) : Bool :=
  anyL (fun ex=>cond (Nat.beq (Nat.land ex.r e.b) 0)
    (lN (Nat.land ex.r e.r) fun cn=>Nat.beq (Nat.land cn acc) cn) false) accL
def p2I (acc : ℕ) (e : VRec) (accL outL : List VRec) : Bool :=
  anyL (fun ey=>cond (Nat.beq (Nat.land e.r ey.b) 0)
    (lN (Nat.land e.r ey.r) fun cn=>Nat.beq (Nat.land cn acc) cn) false) outL ||
  anyL (fun ex=>cond (Nat.beq (Nat.land ex.r e.b) 0) false
    (anyL (fun ey=>cond (Nat.beq (Nat.land ey.r e.b) 0) false
      (cond (Nat.beq (Nat.land ex.r ey.b) 0)
        (lN (Nat.land ex.r ey.r) fun cn=>Nat.beq (Nat.land cn acc) cn) false)) outL)) accL
lemma p2Fs {k M i acc s : ℕ} {accL outL : List VRec}
    (hsym : sOK k M=true) (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    (hA : ∀ e ∈ accL,vrOK k M e∧e.v < i∧acc.testBit e.v=true)
    (hO : ∀ e ∈ outL,vrOK k M e∧e.v < i∧acc.testBit e.v=false)
    (h : p2F acc accL outL=true) :
    ∃ x y : Fin (k+1),x≠y∧¬ EP k M s x y∧∀ z,¬ (EP k M s x z∧EP k M s y z) := by
  obtain ⟨ex,hex,h1⟩ := (anyL_iff _ _).mp h;obtain ⟨ey,hey,h2⟩ := (anyL_iff _ _).mp h1
  cases hno : Nat.beq (Nat.land ex.r ey.b) 0
  · rw [hno,cond_false] at h2;exact bnc h2
  · rw [hno,cond_true,lNe] at h2;have hax := hA ex hex;have hoy := hO ey hey
    exact prune2Pair_sound hsym hacc hs hax.1 hoy.1 hax.2.1 hoy.2.1 hax.2.2 hoy.2.2 hno h2
lemma p2Os {k M i acc s : ℕ} {e : VRec} {accL : List VRec}
    (hsym : sOK k M=true) (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    (he : vrOK k M e∧e.v < i∧acc.testBit e.v=false)
    (hA : ∀ x ∈ accL,vrOK k M x∧x.v < i∧acc.testBit x.v=true)
    (h : p2O acc e accL=true) :
    ∃ x y : Fin (k+1),x≠y∧¬ EP k M s x y∧∀ z,¬ (EP k M s x z∧EP k M s y z) := by
  obtain ⟨ex,hex,h1⟩ := (anyL_iff _ _).mp h
  cases hno : Nat.beq (Nat.land ex.r e.b) 0
  · rw [hno,cond_false] at h1;exact bnc h1
  · rw [hno,cond_true,lNe] at h1;have hax := hA ex hex
    exact prune2Pair_sound hsym hacc hs hax.1 he.1 hax.2.1 he.2.1 hax.2.2 he.2.2 hno h1
lemma p2Is {k M i acc s : ℕ} {e : VRec} {accL outL : List VRec}
    (hsym : sOK k M=true) (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    (he : vrOK k M e∧e.v < i∧acc.testBit e.v=true)
    (hA : ∀ x ∈ accL,vrOK k M x∧x.v < i∧acc.testBit x.v=true)
    (hO : ∀ y ∈ outL,vrOK k M y∧y.v < i∧acc.testBit y.v=false)
    (h : p2I acc e accL outL=true) :
    ∃ x y : Fin (k+1),x≠y∧¬ EP k M s x y∧∀ z,¬ (EP k M s x z∧EP k M s y z) := by
  unfold p2I at h;rw [boet] at h
  rcases h with h1 | h2
  · obtain ⟨ey,hey,hc⟩ := (anyL_iff _ _).mp h1
    cases hno : Nat.beq (Nat.land e.r ey.b) 0
    · rw [hno,cond_false] at hc;exact bnc hc
    · rw [hno,cond_true,lNe] at hc;have hoy := hO ey hey
      exact prune2Pair_sound hsym hacc hs he.1 hoy.1 he.2.1 hoy.2.1 he.2.2 hoy.2.2 hno hc
  · obtain ⟨ex,hex,h2⟩ := (anyL_iff _ _).mp h2
    cases ha1 : Nat.beq (Nat.land ex.r e.b) 0
    · rw [ha1,cond_false] at h2;obtain ⟨ey,hey,h3⟩ := (anyL_iff _ _).mp h2
      cases ha2 : Nat.beq (Nat.land ey.r e.b) 0
      · rw [ha2,cond_false] at h3
        cases hno : Nat.beq (Nat.land ex.r ey.b) 0
        · rw [hno,cond_false] at h3;exact bnc h3
        · rw [hno,cond_true,lNe] at h3;have hax := hA ex hex;have hoy := hO ey hey
          exact prune2Pair_sound hsym hacc hs hax.1 hoy.1 hax.2.1 hoy.2.1 hax.2.2 hoy.2.2 hno h3
      · rw [ha2,cond_true] at h3;exact bnc h3
    · rw [ha1,cond_true] at h2;exact bnc h2
def p3I (allK p2i sLo acc dom : ℕ) (lowD : List ℕ) (accL : List VRec) : Bool :=
  Nat.ble 8 sLo ||
  lN (Nat.xor allK acc) fun notAcc =>
  lN (getL lowD sLo) fun ldS =>
  (cond (Nat.beq ldS 0) false
    (lN (Nat.sub p2i 1) fun lowMask =>
     !Nat.beq (Nat.land ldS (Nat.land lowMask notAcc)) 0 ||
     lN (Nat.xor allK lowMask) fun remMask =>
     !Nat.beq (Nat.land (getL lowD (Nat.sub sLo 1)) remMask) 0 ||
     !Nat.beq (Nat.land (Nat.land ldS dom) remMask) 0)) ||
  anyL (fun ex =>
    cond (Nat.beq (Nat.land ex.r acc) 0)
      (Nat.blt (Nat.add 1 ex.d) sLo)
      (lN (Nat.land ex.r notAcc) fun rna=>Nat.blt (Nat.add 1 (p16 rna)) sLo)) accL
lemma p3Is {k M i acc dom s : ℕ} {vr accL : List VRec}
    (hsym : sOK k M=true) (hik : i≤ k) (hk16 : k≤ 16)
    (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    (hvr : ∀ e ∈ vr,vrOK k M e)
    (hdom : ∀ v < k,dom.testBit v=true↔(acc.testBit v=true∨∃ u < i,acc.testBit u=true∧eM k M u v))
    (hA : ∀ e ∈ accL,vrOK k M e∧e.v < i∧acc.testBit e.v=true)
    (h : p3I (2^k - 1) (2^i) (p16 acc) acc dom (mLD vr) accL=true) :
    (8≤ eD k M s 0)∨(∃ u : Fin k,eD k M s u.succ < eD k M s 0) := by
  have hsLo : p16 acc≤ eD k M s 0 := eD0g hik hk16 hacc hs
  unfold p3I at h;simp only [lNe,boet] at h
  rcases h with h8 | (hlow | haccL)
  · left;have := nlb h8;omega
  · right
    cases hld0 : Nat.beq (getL (mLD vr) (p16 acc)) 0
    · rw [hld0,cond_false] at hlow
      simp only [boet,Bool.not_eq_true',nsub] at hlow
      rcases hlow with hlow1 | (hlow2 | hlow3)
      · have hne : Nat.land (getL (mLD vr) (p16 acc)) (Nat.land (2^i - 1) (Nat.xor (2^k - 1) acc))≠0 :=
          fun e=>by rw [e] at hlow1;exact bnc hlow1
        obtain ⟨u,hu⟩ := etbnz hne
        change (getL (mLD vr) (p16 acc)&&&((2^i - 1)&&&((2^k - 1)^^^acc))).testBit u=true at hu
        rw [tba,tba,tb2s,tbx,
          tb2s,baet,baet] at hu
        have ⟨huk,hdu⟩ := getL_mkLowD vr hvr hu.1
        have hui : u < i := of_decide_eq_true hu.2.1
        have haccu : acc.testBit u=false := by cases hb : acc.testBit u <;> [rfl;(rw [hb,det huk] at hu;simp at hu)]
        refine ⟨⟨u,huk⟩,?_⟩
        rw [eDsf hsym hk16 ⟨u,huk⟩ (by rw [hs u hui];exact haccu)];dsimp only;omega
      · have hne : Nat.land (getL (mLD vr) (p16 acc - 1)) (Nat.xor (2^k - 1) (2^i - 1))≠0 :=
          fun e=>by rw [e] at hlow2;exact bnc hlow2
        obtain ⟨u,hu⟩ := etbnz hne
        change (getL (mLD vr) (p16 acc - 1)&&&((2^k - 1)^^^(2^i - 1))).testBit u=true at hu
        rw [tba,baet] at hu
        have ⟨huk,hdu⟩ := getL_mkLowD vr hvr hu.1
        refine ⟨⟨u,huk⟩,?_⟩
        cases hsu : s.testBit u
        · rw [eDsf hsym hk16 ⟨u,huk⟩ hsu];dsimp only;omega
        · have hle := eDsl (M := M) hsym hk16 hacc hs ⟨u,huk⟩ hsu;dsimp only at hle
          have hrlt : rv M k (2^k) u < 2^k := nml _ (n2p k)
          have hmlt : Nat.land (rv M k (2^k) u) (Nat.xor (2^k - 1) acc) < 2^k := lt_of_le_of_lt Nat.and_le_left hrlt
          have hcard : p16 (Nat.land (rv M k (2^k) u) (Nat.xor (2^k - 1) acc))≤ p16 (rv M k (2^k) u) := by
            rw [p16cf hk16 _ hmlt,p16cf hk16 _ hrlt]
            refine card_le_card fun v hv=>?_
            simp only [fmFl,fmUv,true_and] at hv ⊢
            change (rv M k (2^k) u&&&((2^k - 1)^^^acc)).testBit v.val=true at hv
            rw [tba,baet] at hv;exact hv.1
          omega
      · have hne : Nat.land (Nat.land (getL (mLD vr) (p16 acc)) dom) (Nat.xor (2^k - 1) (2^i - 1))≠0 :=
          fun e=>by rw [e] at hlow3;exact bnc hlow3
        obtain ⟨u,hu⟩ := etbnz hne
        change ((getL (mLD vr) (p16 acc)&&&dom)&&&((2^k - 1)^^^(2^i - 1))).testBit u=true at hu
        rw [tba,tba,tbx,tb2s,
          tb2s,baet,baet] at hu
        have ⟨huk,hdu⟩ := getL_mkLowD vr hvr hu.1.1
        have hgei : i≤ u := by by_contra hlt;rw [det huk,det (by omega : u < i)] at hu;simp at hu
        rcases (hdom u huk).mp hu.1.2 with ha | ⟨w,hwi,haccw,hed⟩
        · rw [tblfg hacc hgei] at ha;exact bnc ha
        · refine ⟨⟨u,huk⟩,?_⟩
          cases hsu : s.testBit u
          · rw [eDsf hsym hk16 ⟨u,huk⟩ hsu];dsimp only;omega
          · have hle := eDsl (M := M) hsym hk16 hacc hs ⟨u,huk⟩ hsu;dsimp only at hle
            have hrlt : rv M k (2^k) u < 2^k := nml _ (n2p k)
            have hmlt : Nat.land (rv M k (2^k) u) (Nat.xor (2^k - 1) acc) < 2^k := lt_of_le_of_lt Nat.and_le_left hrlt
            have hsub : univ.filter (fun v : Fin k=>(Nat.land (rv M k (2^k) u) (Nat.xor (2^k - 1) acc)).testBit v.val=true) ⊆
                univ.filter (fun v : Fin k=>(rv M k (2^k) u).testBit v.val=true) := fun v hv=>by
              simp only [fmFl,fmUv,true_and] at hv ⊢
              change (rv M k (2^k) u&&&((2^k - 1)^^^acc)).testBit v.val=true at hv
              rw [tba,baet] at hv;exact hv.1
            have hssub : univ.filter (fun v : Fin k=>(Nat.land (rv M k (2^k) u) (Nat.xor (2^k - 1) acc)).testBit v.val=true) ⊂
                univ.filter (fun v : Fin k=>(rv M k (2^k) u).testBit v.val=true) := by
              rw [ssubset_iff_of_subset hsub]
              refine ⟨⟨w,by omega⟩,by simp [(rvtbi hsym huk).2 ((eMc hsym).mp hed)],?_⟩
              simp only [fmFl,fmUv,true_and]
              change ¬ (rv M k (2^k) u&&&((2^k - 1)^^^acc)).testBit w=true
              rw [tba,tbx,tb2s,det (by omega : w < k),haccw];simp
            have hcard : p16 (Nat.land (rv M k (2^k) u) (Nat.xor (2^k - 1) acc)) < p16 (rv M k (2^k) u) := by
              rw [p16cf hk16 _ hmlt,p16cf hk16 _ hrlt]
              exact card_lt_card hssub
            omega
    · rw [hld0,cond_true] at hlow;exact bnc hlow
  · right
    obtain ⟨ex,hex,hc⟩ := (anyL_iff _ _).mp haccL
    have hax := hA ex hex
    have hle := eDsl (M := M) hsym hk16 hacc hs ⟨ex.v,hax.1.1⟩ (by rw [hs ex.v hax.2.1];exact hax.2.2)
    dsimp only at hle
    refine ⟨⟨ex.v,hax.1.1⟩,?_⟩
    cases hdisj : Nat.beq (Nat.land ex.r acc) 0
    · rw [hdisj,cond_false,nbLt,hax.1.2.1] at hc
      change 1+p16 (Nat.land (rv M k (2^k) ex.v) (Nat.xor (2^k - 1) acc)) < p16 acc at hc;omega
    · rw [hdisj,cond_true,nbLt,hax.1.2.2.1,hax.1.2.1] at hc
      have h0 := eqb hdisj;rw [hax.1.2.1] at h0
      have hrlt : rv M k (2^k) ex.v < 2^k := nml _ (n2p k)
      rw [land_notAcc_eq_of_disj hrlt h0] at hle
      change 1+p16 (rv M k (2^k) ex.v) < p16 acc at hc;omega
def mHDT (acc notAcc : ℕ) : List VRec→ List ℕ :=
  List.rec [] (fun e _ tl =>
    lN (cond (Nat.beq (Nat.land acc e.b) 0) e.d
      (cond (Nat.beq (Nat.land e.r acc) 0) (Nat.add 1 e.d)
        (lN (Nat.land e.r notAcc) fun rna=>Nat.add 1 (p16 rna)))) fun d=>d :: tl)
def mHD (vr : List VRec) (acc notAcc sLo : ℕ) : List ℕ :=
  sLo :: mHDT acc notAcc vr
lemma mHDTs {k M acc s : ℕ} (hsym : sOK k M=true) (hk16 : k≤ 16)
    (hs : ∀ u < k,s.testBit u=acc.testBit u) :
    ∀ (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e),
      (mHDT acc (Nat.xor (2^k - 1) acc) vr).length=vr.length ∧
      (∀ j (hj : j < vr.length),
        let e := vr.getD j ⟨0,0,0,0⟩
        (mHDT acc (Nat.xor (2^k - 1) acc) vr).getD j 0=eD k M s ⟨e.v+1,by
          have hm : e ∈ vr := by simp only [e,List.getD,lgEl hj,ogs];exact List.getElem_mem hj
          have := (hvr e hm).1;omega⟩) := by
  intro vr;induction vr with
  | nil=>intro _;exact ⟨rfl,fun _ hj=>by simp at hj⟩
  | cons e es ih =>
    intro hvr;have he := hvr e lmcs;have hrec := ih (fun x hx=>hvr x (lmco _ hx))
    have hstep : mHDT acc (Nat.xor (2^k - 1) acc) (e :: es) =
        (cond (Nat.beq (Nat.land acc e.b) 0) e.d
          (cond (Nat.beq (Nat.land e.r acc) 0) (Nat.add 1 e.d)
            (Nat.add 1 (p16 (Nat.land e.r (Nat.xor (2^k - 1) acc)))))) ::
        mHDT acc (Nat.xor (2^k - 1) acc) es := by
      change lN _ (fun d=>d :: mHDT acc (Nat.xor (2^k - 1) acc) es)=_
      rw [lNe];congr 1;cases Nat.beq (Nat.land acc e.b) 0 <;> [cases Nat.beq (Nat.land e.r acc) 0 <;> simp [lNe];rfl]
    rw [hstep]
    refine ⟨by rw [List.length_cons,List.length_cons,hrec.1],fun j hj=>?_⟩
    cases j with
    | zero =>
      simp only [List.getD,List.getElem?_cons_zero,ogs]
      cases hbit : Nat.beq (Nat.land acc e.b) 0
      · rw [cond_false]
        have hne : Nat.land acc e.b≠0 := fun h0=>by rw [h0] at hbit;exact bnc hbit
        have hacce : acc.testBit e.v=true := by
          obtain ⟨w,hw⟩ := etbnz hne
          simp only [nland,tba,he.2.2.2,tb2,baet,dete] at hw
          rw [hw.2];exact hw.1
        have heq := eDst (M := M) hsym hk16 hs ⟨e.v,he.1⟩ hacce
        rw [Fin.succ_mk] at heq
        cases hdisj : Nat.beq (Nat.land e.r acc) 0
        · rw [cond_false,he.2.1,nadd];exact heq.symm
        · rw [cond_true,he.2.2.1,he.2.1,nadd]
          have h0 := eqb hdisj;rw [he.2.1] at h0
          have hrlt : rv M k (2^k) e.v < 2^k := nml _ (n2p k)
          rw [heq,land_notAcc_eq_of_disj hrlt h0]
      · rw [cond_true,he.2.2.1,he.2.1]
        have h0 := eqb hbit
        have hacce : acc.testBit e.v=false := by
          have hb : (acc&&&e.b).testBit e.v=false := by rw [← nland,h0];simp
          rw [tba,he.2.2.2,tb2] at hb;simpa using hb
        have heq := eDsf hsym hk16 ⟨e.v,he.1⟩ (by rw [hs e.v he.1];exact hacce)
        rw [Fin.succ_mk] at heq;exact heq.symm
    | succ j=>exact hrec.2 j (by simp at hj;omega)
def sMD (dTail : List ℕ) (m : ℕ) : ℕ :=
  List.rec (fun _=>0) (fun d _ rec m =>
    cond (Nat.beq m 0) 0
      (lN (Nat.div m 2) fun m' =>
        cond (Nat.beq (Nat.mod m 2) 1) (Nat.add d (rec m')) (rec m'))) dTail m
lemma sMDe (dTail : List ℕ) : ∀ m,
    sMD dTail m=∑ j ∈ range dTail.length,if m.testBit j=true then dTail.getD j 0 else 0 := by
  induction dTail with
  | nil=>intro _;rfl
  | cons d ds ih =>
    intro m
    change cond (Nat.beq m 0) 0 (lN (Nat.div m 2) fun m' =>
      cond (Nat.beq (Nat.mod m 2) 1) (Nat.add d (sMD ds m')) (sMD ds m'))=_
    cases hm0 : Nat.beq m 0
    · rw [cond_false,lNe,List.length_cons,sum_range_succ']
      simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.testBit_succ,ndiv,nadd]
      rw [← ih (m/2),show m.testBit 0=Nat.beq (Nat.mod m 2) 1 by rw [← tb_eq];unfold tb;simp [ndiv]]
      cases Nat.beq (Nat.mod m 2) 1 <;> simp [Nat.add_comm]
    · obtain rfl : m=0 := eqb hm0;simp [cond_true]
def tieLoop (dTail : List ℕ) (acc notAcc sLo s0 : ℕ) (vr : List VRec) (dt : List ℕ) : Bool :=
  List.rec (fun _=>false) (fun e _ rec dt =>
    match dt with
    | []=>false
    | du :: dt' =>
      Nat.blt du sLo ||
      (Nat.beq du sLo &&
        lN (cond (Nat.beq (Nat.land acc e.b) 0)
          (sMD dTail e.r)
          (Nat.add sLo (sMD dTail (Nat.land e.r notAcc)))) fun su =>
        Nat.blt su s0) ||
      rec dt') vr dt
def pTF (vr : List VRec) (allK acc sLo : ℕ) : Bool :=
  lN (Nat.xor allK acc) fun notAcc =>
  fNL (mHD vr acc notAcc sLo) fun hdegs =>
  match hdegs with
  | []=>false
  | _ :: dTail =>
    lN (sMD dTail acc) fun s0=>tieLoop dTail acc notAcc sLo s0 vr dTail
lemma eD0e {k M acc s : ℕ} (hk16 : k≤ 16)
    (hacc : acc < 2^k) (hs : ∀ u < k,s.testBit u=acc.testBit u) :
    eD k M s 0=p16 acc := by
  classical
  rw [p16cf hk16 acc hacc];unfold eD
  refine card_bij (fun y hy=>⟨y.val - 1,by
      have hm := (fmFl.mp hy).2;unfold EP at hm;simp only [Fin.val_zero,if_true] at hm;have := y.isLt;omega⟩)
    (fun y hy=>by
      have hm := (fmFl.mp hy).2;unfold EP at hm;simp only [Fin.val_zero,if_true] at hm
      simp only [fmFl,fmUv,true_and];rw [← hs _ (by have := y.isLt;omega)];exact hm.2)
    (fun y1 hy1 y2 hy2 h=>by
      have h1 := (fmFl.mp hy1).2;have h2 := (fmFl.mp hy2).2
      unfold EP at h1 h2;simp only [Fin.val_zero,if_true] at h1 h2
      have hv : y1.val - 1=y2.val - 1 := congrArg Fin.val h;exact Fin.ext (by omega))
    (fun u hu=>⟨u.succ,by
      simp only [fmFl,fmUv,true_and] at hu ⊢;unfold EP
      simp only [Fin.val_zero,if_true,Fin.val_succ,Nat.add_one_ne_zero,ne_eq,not_false_eq_true,Nat.add_sub_cancel,true_and]
      rw [hs u.val u.isLt];exact hu,Fin.ext (by simp)⟩)
lemma eNSs {k M acc s : ℕ} {dTail : List ℕ}
    (hsym : sOK k M=true) (hk16 : k≤ 16)
    (hacc : acc < 2^k) (hs : ∀ u < k,s.testBit u=acc.testBit u)
    (hlen : dTail.length=k)
    (hdt : ∀ j (hj : j < k),dTail.getD j 0=eD k M s ⟨j+1,by omega⟩) :
    (eNS k M s 0=sMD dTail acc) ∧
    (∀ u : Fin k,
      eNS k M s u.succ =
        cond (Nat.beq (Nat.land acc (2^u.val)) 0)
          (sMD dTail (rv M k (2^k) u.val))
          (Nat.add (p16 acc) (sMD dTail (Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc))))) := by
  classical
  have sum_fin_eq : ∀ (m : ℕ),
      sMD dTail m=∑ v : Fin k,if m.testBit v.val=true then eD k M s v.succ else 0 := fun m=>by
    rw [sMDe,hlen,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun v _=>by rw [hdt v.val v.isLt];rfl
  constructor
  · rw [sum_fin_eq acc];unfold eNS;rw [sum_filter,Fin.sum_univ_succ]
    simp only [EP_irrefl 0,if_false,zero_add]
    refine sum_congr rfl fun v _=>by
      unfold EP;simp only [Fin.val_zero,if_true,Fin.val_succ,Nat.add_one_ne_zero,ne_eq,not_false_eq_true,Nat.add_sub_cancel,true_and,hs v.val v.isLt]
  · intro u;unfold eNS;rw [sum_filter,Fin.sum_univ_succ]
    cases hbit : Nat.beq (Nat.land acc (2^u.val)) 0
    · rw [cond_false,nadd,sum_fin_eq]
      have hne : Nat.land acc (2^u.val)≠0 := fun h0=>by rw [h0] at hbit;exact bnc hbit
      have haccu : acc.testBit u.val=true := by
        obtain ⟨w,hw⟩ := etbnz hne
        change (acc&&&2^u.val).testBit w=true at hw
        rw [tba,tb2,baet,dete] at hw;rw [hw.2];exact hw.1
      have hsu : s.testBit u.val=true := by rw [hs u.val u.isLt];exact haccu
      have h0 : EP k M s u.succ 0 := by
        unfold EP;simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Fin.val_zero,if_true,Nat.add_sub_cancel,hsu]
      rw [if_pos h0,eD0e hk16 hacc hs];congr 1
      refine sum_congr rfl fun v _=>?_
      have hiff : EP k M s u.succ v.succ ↔
          (Nat.land (rv M k (2^k) u.val) (Nat.xor (2^k - 1) acc)).testBit v.val=true := by
        unfold EP;simp only [Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,hsu,true_and,hs v.val v.isLt]
        change _↔(rv M k (2^k) u.val&&&((2^k - 1)^^^acc)).testBit v.val=true
        rw [tba,tbx,tb2s,det v.isLt,baet,rvtbi hsym u.isLt]
        cases acc.testBit v.val <;> simp
      simp [hiff]
    · rw [cond_true,sum_fin_eq]
      have h0 := eqb hbit
      have haccu : acc.testBit u.val=false := by
        have hb : (acc&&&2^u.val).testBit u.val=false := by change (Nat.land acc (2^u.val)).testBit u.val=false;rw [h0];simp
        rw [tba,tb2] at hb;simpa using hb
      have hsu : s.testBit u.val=false := by rw [hs u.val u.isLt];exact haccu
      have h0not : ¬ EP k M s u.succ 0 := by unfold EP;simp [hsu]
      rw [if_neg h0not,zero_add]
      refine sum_congr rfl fun v _=>by
        have hiff : EP k M s u.succ v.succ↔(rv M k (2^k) u.val).testBit v.val=true := by
          unfold EP;simp [hsu,rvtbi hsym u.isLt]
        simp [hiff]
lemma pTFs {k M acc s : ℕ}
    (hsym : sOK k M=true) (hk16 : k≤ 16)
    (hacc : acc < 2^k) (hs : ∀ u < k,s.testBit u=acc.testBit u)
    (h : pTF (mkVR M k (2^k)) (2^k - 1) acc (p16 acc)=true) :
    (∃ u : Fin k,eD k M s u.succ < eD k M s 0) ∨
    (∃ u : Fin k,eD k M s u.succ=eD k M s 0∧eNS k M s u.succ < eNS k M s 0) := by
  have ⟨hvr_len,hvr_ok,hvr_get⟩ := mVRs M k
  unfold pTF mHD at h;simp only [lNe,fNLe] at h
  set dt := mHDT acc (Nat.xor (2^k - 1) acc) (mkVR M k (2^k))
  have ⟨hdt_len,hdt_get⟩ := mHDTs hsym hk16 hs (mkVR M k (2^k)) hvr_ok
  have hdt_k : dt.length=k := hdt_len.trans hvr_len
  have hdt_eq : ∀ j (hj : j < k),dt.getD j 0=eD k M s ⟨j+1,by omega⟩ := fun j hj=>by
    have h1 := hdt_get j (by omega);have h2 := hvr_get j hj
    exact h1.trans (congrArg (eD k M s) (Fin.ext (by dsimp only;rw [h2])))
  have ⟨hs0_eq,hsu_eq⟩ := eNSs hsym hk16 hacc hs hdt_k hdt_eq
  have hd0_eq := eD0e (M := M) hk16 hacc hs
  have hloop : ∀ (l1 : List VRec) (l2 : List ℕ) (hl1 : ∀ e ∈ l1,vrOK k M e),
      l2.length=l1.length →
      (∀ j (hj : j < l1.length),l2.getD j 0=eD k M s ⟨(l1.getD j ⟨0,0,0,0⟩).v+1,by
        have hm : l1.getD j ⟨0,0,0,0⟩ ∈ l1 := by simp only [List.getD,lgEl hj,ogs];exact List.getElem_mem hj
        have := (hl1 _ hm).1;omega⟩) →
      tieLoop dt acc (Nat.xor (2^k - 1) acc) (p16 acc) (sMD dt acc) l1 l2=true →
      (∃ u : Fin k,eD k M s u.succ < eD k M s 0) ∨
      (∃ u : Fin k,eD k M s u.succ=eD k M s 0∧eNS k M s u.succ < eNS k M s 0) := by
    intro l1;induction l1 with
    | nil=>intro _ _ _ _ ht;exact bnc ht
    | cons e es ih =>
      intro l2 hl1 hlen hget ht;cases l2 with
      | nil=>simp at hlen
      | cons du dt' =>
        have he := hl1 e lmcs
        have hdu : du=eD k M s ⟨e.v+1,by have := he.1;omega⟩ := by simpa [List.getD] using hget 0 (by simp)
        change (Nat.blt du (p16 acc)||(Nat.beq du (p16 acc) &&
          lN (cond (Nat.beq (Nat.land acc e.b) 0) (sMD dt e.r)
            (Nat.add (p16 acc) (sMD dt (Nat.land e.r (Nat.xor (2^k - 1) acc)))))
            fun su=>Nat.blt su (sMD dt acc)) ||
          tieLoop dt acc (Nat.xor (2^k - 1) acc) (p16 acc) (sMD dt acc) es dt')=true at ht
        simp only [lNe,boet,baet,nbLt,Nat.beq_eq] at ht
        rcases ht with (hlt | ⟨heq,hsumlt⟩) | hrest
        · left;refine ⟨⟨e.v,he.1⟩,?_⟩;rw [Fin.succ_mk,← hdu,hd0_eq];exact hlt
        · right;refine ⟨⟨e.v,he.1⟩,?_,?_⟩
          · rw [Fin.succ_mk,← hdu,hd0_eq];exact heq
          · rw [he.2.1,he.2.2.2] at hsumlt;rw [hs0_eq,hsu_eq ⟨e.v,he.1⟩];exact hsumlt
        · exact ih dt' (fun x hx=>hl1 x (lmco _ hx)) (by simpa using hlen)
            (fun j hj=>by simpa [List.getD] using hget (j+1) (by simp;omega)) hrest
  exact hloop (mkVR M k (2^k)) dt hvr_ok hdt_len hdt_get h
def naRow (R : List ℕ) (allK decIn decOut i acc v : ℕ) : ℕ :=
  Nat.casesOn v (Nat.mul decOut 2) fun u =>
    lN (Nat.pow 2 u) fun p2u =>
    lN (Nat.mul (Nat.xor (Nat.xor allK (getL R u)) p2u) 2) fun base =>
    cond (Nat.blt u i)
      (cond (Nat.beq (Nat.land acc p2u) 0) (Nat.lor base 1) (Nat.lor base (Nat.mul (Nat.xor decIn p2u) 2)))
      base
lemma naRow_sound {k M i acc s : ℕ}
    (hsym : sOK k M=true) (hacc : acc < 2^i)
    (hs : ∀ u < i,s.testBit u=acc.testBit u) {x y : Fin (k+1)}
    (hb : (naRow (mRL M k (2^k)) (2^k - 1) (Nat.land acc (2^i - 1))
      (Nat.xor (2^i - 1) (Nat.land acc (2^i - 1))) i acc x.val).testBit y.val=true) :
    ¬ EP k M s x y := by
  have hdecIn : Nat.land acc (2^i - 1)=acc := by
    apply netb;intro u;change (acc&&&(2^i - 1)).testBit u=acc.testBit u
    rw [tba,tb2s]
    by_cases hu : u < i
    · simp [hu]
    · simp [hu,tblfg hacc (by omega : i≤ u)]
  rw [hdecIn] at hb
  cases hx0 : x.val with
  | zero =>
    unfold naRow at hb;rw [hx0] at hb
    change (Nat.mul (Nat.xor (2^i - 1) acc) 2).testBit y.val=true at hb
    simp only [nmul,nxor] at hb
    rw [show ((2^i - 1)^^^acc)*2=((2^i - 1)^^^acc) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,
      Nat.testBit_shiftLeft] at hb
    simp only [baet,dete,tbx,tb2s] at hb
    obtain ⟨_,hxor⟩ := hb
    have hyi : y.val - 1 < i := by
      by_contra hge;simp [show ¬ y.val - 1 < i by omega,tblfg hacc (by omega : i≤ y.val - 1)] at hxor
    have hacc_y : acc.testBit (y.val - 1)=false := by cases hby : acc.testBit (y.val - 1) <;> [rfl;simp [hyi,hby] at hxor]
    unfold EP;rw [if_pos hx0];rintro ⟨_,hsy⟩;rw [hs _ hyi,hacc_y] at hsy;exact bnc hsy
  | succ u =>
    have huk : u < k := by have := x.isLt;omega
    unfold naRow at hb;rw [hx0] at hb;dsimp only at hb
    simp only [lNe,getL_mkRowList M k huk,nmul,nxor,nland,nlor,npow] at hb
    set base := ((2^k - 1)^^^rv M k (2^k) u^^^2^u)*2
    have hbase_tb : ∀ w,base.testBit w=true →
        1≤ w∧w - 1 < k∧(rv M k (2^k) u).testBit (w - 1)=false∧w - 1≠u := by
      intro w hw
      rw [show base=((2^k - 1)^^^rv M k (2^k) u^^^2^u) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,
        Nat.testBit_shiftLeft,baet,dete] at hw
      obtain ⟨hw1,hxb⟩ := hw
      have hwk : w - 1 < k := by
        by_contra hge
        have hr := rvhf M k u (w - 1) (by omega)
        have h2u : (2^u).testBit (w - 1)=false := by rw [tb2];simp;omega
        rw [tbx,tbx,tb2s,hr,h2u] at hxb
        simp [show ¬ w - 1 < k by omega] at hxb
      rw [tbx,tbx,tb2s,det hwk,tb2] at hxb
      have hne : w - 1≠u := fun heq=>by subst heq;rw [sOKi hsym huk] at hxb;simp at hxb
      rw [def' (Ne.symm hne)] at hxb
      cases hr : (rv M k (2^k) u).testBit (w - 1)
      · exact ⟨hw1,hwk,rfl,hne⟩
      · rw [hr] at hxb;simp at hxb
    unfold EP;rw [if_neg (by omega : x.val≠0)]
    by_cases hy0 : y.val=0
    · rw [if_pos hy0,hx0,Nat.add_sub_cancel];rw [hy0] at hb
      cases hui : Nat.blt u i
      · rw [hui,cond_false] at hb;have := (hbase_tb 0 hb).1;omega
      · rw [hui,cond_true] at hb;have hui' : u < i := nbLt.mp hui
        cases hdisj : Nat.beq (acc&&&2^u) 0
        · rw [hdisj,cond_false,tbo,boet] at hb
          rcases hb with h1 | h2
          · have := (hbase_tb 0 h1).1;omega
          · rw [show ((acc^^^2^u)*2)=(acc^^^2^u) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft] at h2;simp at h2
        · have h0 := eqb hdisj
          have haccu : acc.testBit u=false := by
            have hba : (acc&&&2^u).testBit u=false := by rw [h0];simp
            rw [tba,tb2] at hba;simpa using hba
          rw [hs u hui',haccu];simp
    · rw [if_neg hy0,hx0,Nat.add_sub_cancel];rintro ⟨hed,hnotboth⟩
      have hrow : (rv M k (2^k) u).testBit (y.val - 1)=true := (rvtbi hsym huk).2 hed
      cases hui : Nat.blt u i
      · rw [hui,cond_false] at hb;have hf := (hbase_tb y.val hb).2.2.1;rw [hrow] at hf;exact bnc hf
      · rw [hui,cond_true] at hb;have hui' : u < i := nbLt.mp hui
        cases hdisj : Nat.beq (acc&&&2^u) 0
        · rw [hdisj,cond_false,tbo,boet] at hb
          rcases hb with h1 | h2
          · have := (hbase_tb y.val h1).2.2.1;rw [hrow] at this;exact bnc this
          · rw [show ((acc^^^2^u)*2)=(acc^^^2^u) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,
              Nat.testBit_shiftLeft,baet] at h2
            have hne : acc&&&2^u≠0 := fun h0=>by rw [h0] at hdisj;exact bnc hdisj
            have haccu : acc.testBit u=true := by
              obtain ⟨w,hw⟩ := etbnz hne
              rw [tba,tb2,baet,dete] at hw;rw [hw.2];exact hw.1
            have hneq_uy : y.val - 1≠u := fun heq=>hed.2.2.1 heq.symm
            rw [tbx,tb2,def' (Ne.symm hneq_uy),Bool.xor_false] at h2
            have hyi : y.val - 1 < i := by
              by_contra hge;rw [tblfg hacc (by omega : i≤ y.val - 1)] at h2;exact bnc h2.2
            exact hnotboth ⟨by rw [hs u hui'];exact haccu,by rw [hs _ hyi];exact h2.2⟩
        · rw [hdisj,cond_true,tbo,boet] at hb
          rcases hb with h1 | h2
          · have := (hbase_tb y.val h1).2.2.1;rw [hrow] at this;exact bnc this
          · rw [tblf (Nat.one_lt_two_pow hy0)] at h2;exact bnc h2
def nthBitF (m d : ℕ) : ℕ :=
  lN (Nat.land m 0xff) fun lo8 =>
  lN (pop8 lo8) fun c8 =>
  lN (cond (Nat.blt d c8) lo8 (Nat.div m 256)) fun m1 =>
  lN (cond (Nat.blt d c8) d (Nat.sub d c8)) fun d1 =>
  lN (cond (Nat.blt d c8) 0 8) fun o1 =>
  lN (Nat.land m1 0xf) fun lo4 =>
  lN (pop4 lo4) fun c4 =>
  lN (cond (Nat.blt d1 c4) lo4 (Nat.div m1 16)) fun m2 =>
  lN (cond (Nat.blt d1 c4) d1 (Nat.sub d1 c4)) fun d2 =>
  lN (cond (Nat.blt d1 c4) o1 (Nat.add o1 4)) fun o2 =>
  lN (Nat.land m2 3) fun lo2 =>
  lN (pop2 lo2) fun c2 =>
  lN (cond (Nat.blt d2 c2) lo2 (Nat.div m2 4)) fun m3 =>
  lN (cond (Nat.blt d2 c2) d2 (Nat.sub d2 c2)) fun d3 =>
  lN (cond (Nat.blt d2 c2) o2 (Nat.add o2 2)) fun o3 =>
  lN (Nat.land m3 1) fun c1 =>
  cond (Nat.blt d3 c1) o3
    (lN (Nat.land (Nat.div m3 2) 1) fun c1p =>
      cond (Nat.blt d3 (Nat.add c1 c1p)) (Nat.add o3 1) (Nat.add o3 2))
def lsb17 (m : ℕ) : ℕ :=
  lN (Nat.land m 0xff) fun lo8 =>
  lN (cond (Nat.beq lo8 0) (Nat.div m 256) lo8) fun m1 =>
  lN (cond (Nat.beq lo8 0) 8 0) fun o1 =>
  lN (Nat.land m1 0xf) fun lo4 =>
  lN (cond (Nat.beq lo4 0) (Nat.div m1 16) lo4) fun m2 =>
  lN (cond (Nat.beq lo4 0) (Nat.add o1 4) o1) fun o2 =>
  lN (Nat.land m2 3) fun lo2 =>
  lN (cond (Nat.beq lo2 0) (Nat.div m2 4) lo2) fun m3 =>
  lN (cond (Nat.beq lo2 0) (Nat.add o2 2) o2) fun o3 =>
  cond (Nat.beq (Nat.land m3 1) 1) o3
    (cond (Nat.beq (Nat.land (Nat.div m3 2) 1) 1) (Nat.add o3 1) (Nat.add o3 2))
def pickBitF (c X : ℕ) (f : ℕ→ ℕ→ Option ℕ) : Option ℕ :=
  lN c fun c =>
  lN (p17 c) fun cnt =>
    cond (Nat.beq cnt 0) none
      (cond (Nat.beq cnt 1)
        (lN (lsb17 c) fun v=>f v X)
        (lN (Nat.mod X cnt) fun d=>lN (nthBitF c d) fun v=>lN (Nat.div X cnt) fun X'=>f v X'))
lemma pickBitF_sound {c X Y : ℕ} {f : ℕ→ ℕ→ Option ℕ}
    (h : pickBitF c X f=some Y) : ∃ v X',f v X'=some Y := by
  unfold pickBitF at h;rw [lNe,lNe] at h
  cases hc0 : Nat.beq (p17 c) 0
  · rw [hc0,cond_false] at h
    cases hc1 : Nat.beq (p17 c) 1
    · rw [hc1,cond_false,lNe,lNe,lNe] at h;exact ⟨_,_,h⟩
    · rw [hc1,cond_true,lNe] at h;exact ⟨_,_,h⟩
  · rw [hc0,cond_true] at h;cases h
def maskAbove (m v : ℕ) : ℕ :=
  lN (Nat.pow 2 (Nat.add v 1)) fun p=>Nat.mul (Nat.div m p) p
def dEmb (k allK allN : ℕ) (R : List ℕ) (i p2i acc X : ℕ) : Option ℕ :=
  lN (Nat.sub p2i 1) fun low =>
  lN (Nat.land acc low) fun decIn =>
  lN (Nat.xor low decIn) fun decOut =>
  lN (Nat.add k 1) fun n =>
  lN (Nat.mod X n) fun f7 =>
  lN (Nat.div X n) fun X1 =>
  lN (naRow R allK decIn decOut i acc f7) fun na7 =>
  pickBitF (maskAbove na7 f7) X1 fun f8 X2 =>
  lN (Nat.land na7 (naRow R allK decIn decOut i acc f8)) fun U =>
  pickBitF U X2 fun f6 X3 =>
  lN (Nat.land U (naRow R allK decIn decOut i acc f6)) fun U6 =>
  pickBitF (Nat.land U (Nat.xor 0x1ffff (Nat.pow 2 f6))) X3 fun f5 X4 =>
  lN (Nat.land U6 (naRow R allK decIn decOut i acc f5)) fun U65 =>
  pickBitF U65 X4 fun f4 X5 =>
  pickBitF (Nat.land U65 (Nat.xor 0x1ffff (Nat.pow 2 f4))) X5 fun f0 X6 =>
  lN (naRow R allK decIn decOut i acc f4) fun na4 =>
  lN (naRow R allK decIn decOut i acc f0) fun na0 =>
  lN (Nat.pow 2 f7) fun b7=>lN (Nat.pow 2 f8) fun b8 =>
  lN (Nat.pow 2 f6) fun b6=>lN (Nat.pow 2 f5) fun b5 =>
  lN (Nat.pow 2 f4) fun b4=>lN (Nat.pow 2 f0) fun b0 =>
  lN (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor b7 b8) b6) b5) b4) b0) fun used6 =>
  lN (Nat.xor allN used6) fun free =>
  lN (Nat.land (Nat.land U65 na4) free) fun m1 =>
  lN (Nat.land (Nat.land U6 na4) free) fun m2 =>
  lN (Nat.land (Nat.land U65 na0) free) fun m3 =>
  lN (Nat.lor m1 m3) fun m13 =>
  lN (Nat.lor m2 m3) fun m23 =>
  cond
    (Nat.beq (p17 used6) 6 &&
     Nat.blt f7 n&&Nat.blt f8 n&&Nat.blt f6 n&&Nat.blt f5 n&&Nat.blt f4 n&&Nat.blt f0 n &&
     !Nat.beq (Nat.land na7 b8) 0&&!Nat.beq (Nat.land U b6) 0&&!Nat.beq (Nat.land U b5) 0 &&
     !Nat.beq (Nat.land U65 b4) 0&&!Nat.beq (Nat.land U65 b0) 0 &&
     !Nat.beq m1 0&&!Nat.beq m3 0&&ge2 m2&&ge2 m13&&ge3 m23)
    (some X6) none
lemma bit_set_of_land_pow2_ne {m v : ℕ} (h : (!Nat.beq (Nat.land m (Nat.pow 2 v)) 0)=true) :
    m.testBit v=true := by
  rw [Bool.not_eq_true',nland,npow] at h
  have hne : m&&&2^v≠0 := fun e=>by rw [e] at h;exact bnc h
  obtain ⟨w,hw⟩ := etbnz hne
  rw [tba,tb2,baet,dete] at hw;rw [hw.2];exact hw.1
lemma peel_insert {x : ℕ} {s : Finset ℕ} {m : ℕ} (hcard : (insert x s).card=m+1) (hs : s.card≤ m) :
    x ∉ s∧s.card=m := by
  have hx : x ∉ s := fun hm=>by rw [insert_eq_of_mem hm] at hcard;omega
  rw [card_insert_of_notMem hx] at hcard;exact ⟨hx,by omega⟩
lemma six_distinct_of_pop17 {a b c d e f : ℕ}
    (ha : a < 17) (hb : b < 17) (hc : c < 17) (hd : d < 17) (he : e < 17) (hf : f < 17)
    (hpop : p17 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 c)) (Nat.pow 2 d)) (Nat.pow 2 e)) (Nat.pow 2 f))=6) :
    a≠b∧a≠c∧a≠d∧a≠e∧a≠f∧b≠c∧b≠d∧b≠e∧b≠f ∧
    c≠d∧c≠e∧c≠f∧d≠e∧d≠f∧e≠f := by
  simp only [nlor,npow] at hpop
  set u := (((((2^a|||2^b)|||2^c)|||2^d)|||2^e)|||2^f)
  have hult : u < 131072 := by
    rw [show (131072 : ℕ)=2^17 by rfl]
    have blt : ∀ x < 17,2^x < 2^17 := fun x hx=>npl (by norm_num) hx
    exact nol (nol (nol (nol (nol
      (blt a ha) (blt b hb)) (blt c hc)) (blt d hd)) (blt e he)) (blt f hf)
  rw [p17e u hult] at hpop
  have hset : (range 17).filter (fun i=>u.testBit i=true)=({a,b,c,d,e,f} : Finset ℕ) := by
    ext x;simp only [fmFl,mem_range,mem_insert,mem_singleton]
    have htb : u.testBit x=true↔x=a∨x=b∨x=c∨x=d∨x=e∨x=f := by
      simp only [u,tbo,boet,tb2,dete];tauto
    rw [htb];exact ⟨fun h=>h.2,fun h=>by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha,hb,hc,hd,he,hf]⟩
  rw [hset] at hpop
  have c1 : ({f} : Finset ℕ).card≤ 1 := by simp
  have c2 : ({e,f} : Finset ℕ).card≤ 2 := le_trans (card_insert_le _ _) (by omega)
  have c3 : ({d,e,f} : Finset ℕ).card≤ 3 := le_trans (card_insert_le _ _) (by omega)
  have c4 : ({c,d,e,f} : Finset ℕ).card≤ 4 := le_trans (card_insert_le _ _) (by omega)
  have c5 : ({b,c,d,e,f} : Finset ℕ).card≤ 5 := le_trans (card_insert_le _ _) (by omega)
  have ⟨ha',h5⟩ := peel_insert hpop c5
  have ⟨hb',h4⟩ := peel_insert h5 c4
  have ⟨hc',h3⟩ := peel_insert h4 c3
  have ⟨hd',h2⟩ := peel_insert h3 c2
  have ⟨he',_⟩ := peel_insert h2 c1
  simp only [mem_insert,mem_singleton,not_or] at ha' hb' hc' hd' he'
  exact ⟨ha'.1,ha'.2.1,ha'.2.2.1,ha'.2.2.2.1,ha'.2.2.2.2,hb'.1,hb'.2.1,hb'.2.2.1,hb'.2.2.2,
    hc'.1,hc'.2.1,hc'.2.2,hd'.1,hd'.2,he'⟩
lemma fv9_inj {n : ℕ} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Fin n}
    (h6 : f7.val≠f8.val∧f7.val≠f6.val∧f7.val≠f5.val∧f7.val≠f4.val∧f7.val≠f0.val ∧
      f8.val≠f6.val∧f8.val≠f5.val∧f8.val≠f4.val∧f8.val≠f0.val ∧
      f6.val≠f5.val∧f6.val≠f4.val∧f6.val≠f0.val ∧
      f5.val≠f4.val∧f5.val≠f0.val∧f4.val≠f0.val)
    (h12 : f1.val≠f2.val) (h13 : f1.val≠f3.val) (h23 : f2.val≠f3.val)
    (h1 : f1.val≠f7.val∧f1.val≠f8.val∧f1.val≠f6.val∧f1.val≠f5.val∧f1.val≠f4.val∧f1.val≠f0.val)
    (h2 : f2.val≠f7.val∧f2.val≠f8.val∧f2.val≠f6.val∧f2.val≠f5.val∧f2.val≠f4.val∧f2.val≠f0.val)
    (h3 : f3.val≠f7.val∧f3.val≠f8.val∧f3.val≠f6.val∧f3.val≠f5.val∧f3.val≠f4.val∧f3.val≠f0.val) :
    Function.Injective (fun a : Fin 9=>match a.val with
      | 0=>f0 | 1=>f1 | 2=>f2 | 3=>f3 | 4=>f4 | 5=>f5 | 6=>f6 | 7=>f7 | _=>f8) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  rcases h6 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  rcases h1 with ⟨_,_,_,_,_,_⟩;rcases h2 with ⟨_,_,_,_,_,_⟩;rcases h3 with ⟨_,_,_,_,_,_⟩
  fin_cases a <;> fin_cases b <;> dsimp only at hv <;> first | rfl | exact absurd hv (by assumption) | exact absurd hv.symm (by assumption)
lemma t9_edge_cases : ∀ x y : Fin 9,x < y→ T9.Adj x y →
    (x.val=7∧y.val=8)∨(y.val=7∧x.val < 7)∨(y.val=8∧x.val < 7) ∨
    (y.val=6∧(x.val=0∨x.val=1∨x.val=2∨x.val=3∨x.val=4)) ∨
    (y.val=5∧(x.val=0∨x.val=1∨x.val=3∨x.val=4)) ∨
    (y.val=4∧(x.val=1∨x.val=2))∨(x.val=0∧y.val=3) := by
  unfold T9 gr mT9;decide +kernel
theorem dEmbs {k M i acc X Y s : ℕ}
    (hsym : sOK k M=true) (hk16 : k≤ 16)
    (hacc : acc < 2^i) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    (h : dEmb k (2^k - 1) (2^(k+1) - 1) (mRL M k (2^k)) i (2^i) acc X=some Y) :
    ∃ f : Fin 9 ↪ Fin (k+1),∀ x y,T9.Adj x y→ ¬ EP k M s (f x) (f y) := by
  unfold dEmb at h
  simp only [lNe] at h
  set n := Nat.add k 1;set low := Nat.sub (2^i) 1
  set decIn := Nat.land acc low;set decOut := Nat.xor low decIn
  set R := mRL M k (2^k);set f7 := Nat.mod X n
  set na7 := naRow R (2^k - 1) decIn decOut i acc f7
  obtain ⟨f8,X2,h⟩ := pickBitF_sound h
  set na8 := naRow R (2^k - 1) decIn decOut i acc f8;set U := Nat.land na7 na8
  obtain ⟨f6,X3,h⟩ := pickBitF_sound h
  set na6 := naRow R (2^k - 1) decIn decOut i acc f6;set U6 := Nat.land U na6
  obtain ⟨f5,X4,h⟩ := pickBitF_sound h
  set na5 := naRow R (2^k - 1) decIn decOut i acc f5;set U65 := Nat.land U6 na5
  obtain ⟨f4,X5,h⟩ := pickBitF_sound h
  obtain ⟨f0,X6,h⟩ := pickBitF_sound h
  set na4 := naRow R (2^k - 1) decIn decOut i acc f4
  set na0 := naRow R (2^k - 1) decIn decOut i acc f0
  set used6 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.pow 2 f7) (Nat.pow 2 f8)) (Nat.pow 2 f6)) (Nat.pow 2 f5)) (Nat.pow 2 f4)) (Nat.pow 2 f0)
  set free := Nat.xor (2^(k+1) - 1) used6
  set m1 := Nat.land (Nat.land U65 na4) free
  set m2 := Nat.land (Nat.land U6 na4) free
  set m3 := Nat.land (Nat.land U65 na0) free
  cases hok : (Nat.beq (p17 used6) 6 &&
     Nat.blt f7 n&&Nat.blt f8 n&&Nat.blt f6 n&&Nat.blt f5 n&&Nat.blt f4 n&&Nat.blt f0 n &&
     !Nat.beq (Nat.land na7 (Nat.pow 2 f8)) 0&&!Nat.beq (Nat.land U (Nat.pow 2 f6)) 0 &&
     !Nat.beq (Nat.land U (Nat.pow 2 f5)) 0&&!Nat.beq (Nat.land U65 (Nat.pow 2 f4)) 0 &&
     !Nat.beq (Nat.land U65 (Nat.pow 2 f0)) 0&&!Nat.beq m1 0&&!Nat.beq m3 0 &&
     ge2 m2&&ge2 (Nat.lor m1 m3)&&ge3 (Nat.lor m2 m3))
  · rw [hok,cond_false] at h;cases h
  · simp only [baet] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpop,hf7⟩,hf8⟩,hf6⟩,hf5⟩,hf4⟩,hf0⟩,h78⟩,hU6⟩,hU5⟩,hU65_4⟩,hU65_0⟩,
      hm1⟩,hm3⟩,hm2_ge2⟩,hm13_ge2⟩,hm23_ge3⟩ := hok
    have hf7' : f7 < k+1 := nbLt.mp hf7;have hf8' : f8 < k+1 := nbLt.mp hf8
    have hf6' : f6 < k+1 := nbLt.mp hf6;have hf5' : f5 < k+1 := nbLt.mp hf5
    have hf4' : f4 < k+1 := nbLt.mp hf4;have hf0' : f0 < k+1 := nbLt.mp hf0
    have hdist6 := six_distinct_of_pop17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (eqb hpop)
    have hm1sub2 : ∀ x,m1.testBit x=true→ m2.testBit x=true := fun x hx=>by
      change ((((U&&&na6)&&&na5)&&&na4)&&&free).testBit x=true at hx
      change (((U&&&na6)&&&na4)&&&free).testBit x=true
      simp only [tba,baet] at hx ⊢;exact ⟨⟨⟨hx.1.1.1.1,hx.1.1.1.2⟩,hx.1.2⟩,hx.2⟩
    obtain ⟨f1,f2,f3,hf12,hf13,hf23,h1m,h2m,h3m⟩ :=
      hall3_masks hm1sub2 (fun e=>by rw [e] at hm1;exact bnc hm1)
        (fun e=>by rw [e] at hm3;exact bnc hm3) hm2_ge2 hm13_ge2 hm23_ge3
    have free_info : ∀ v,free.testBit v=true →
        v < k+1∧v≠f7∧v≠f8∧v≠f6∧v≠f5∧v≠f4∧v≠f0 := fun v hv=>by
      change ((2^(k+1) - 1)^^^used6).testBit v=true at hv
      have hvk : v < k+1 := by
        by_contra hge
        have hu0 : used6.testBit v=false := by
          simp only [used6,nlor,npow,tbo,Bool.or_eq_false_iff,tb2,decide_eq_false_iff_not];omega
        rw [tbx,tb2s,def' hge,hu0] at hv;exact bnc hv
      rw [tbx,tb2s,det hvk] at hv
      have hu0 : used6.testBit v=false := by cases hbv : used6.testBit v <;> [rfl;(rw [hbv] at hv;exact bnc hv)]
      simp only [used6,nlor,npow,tbo,Bool.or_eq_false_iff,tb2,decide_eq_false_iff_not] at hu0
      exact ⟨hvk,Ne.symm hu0.1.1.1.1.1,Ne.symm hu0.1.1.1.1.2,Ne.symm hu0.1.1.1.2,Ne.symm hu0.1.1.2,Ne.symm hu0.1.2,Ne.symm hu0.2⟩
    change ((((U&&&na6)&&&na5)&&&na4)&&&free).testBit f1=true at h1m
    change (((U&&&na6)&&&na4)&&&free).testBit f2=true at h2m
    change ((((U&&&na6)&&&na5)&&&na0)&&&free).testBit f3=true at h3m
    simp only [tba,baet] at h1m h2m h3m
    have h1f := free_info f1 h1m.2;have h2f := free_info f2 h2m.2;have h3f := free_info f3 h3m.2
    let fv : Fin 9→ Fin (k+1) := fun a =>
      match a.val with
      | 0=>⟨f0,hf0'⟩ | 1=>⟨f1,h1f.1⟩ | 2=>⟨f2,h2f.1⟩ | 3=>⟨f3,h3f.1⟩
      | 4=>⟨f4,hf4'⟩ | 5=>⟨f5,hf5'⟩ | 6=>⟨f6,hf6'⟩ | 7=>⟨f7,hf7'⟩ | _=>⟨f8,hf8'⟩
    have hinj : Function.Injective fv := fv9_inj hdist6 hf12 hf13 hf23 h1f.2 h2f.2 h3f.2
    have hna : ∀ (x y : Fin (k+1)),(naRow R (2^k - 1) decIn decOut i acc x.val).testBit y.val=true→ ¬ EP k M s x y :=
      fun x y hxy=>naRow_sound hsym hacc hs hxy
    have hsym_ne : ∀ a b,¬ EP k M s a b→ ¬ EP k M s b a := fun a b h h'=>h ((EP_symm hsym b a).mp h')
    have hb78 : na7.testBit f8=true := bit_set_of_land_pow2_ne h78
    have hbU6 : na7.testBit f6=true∧na8.testBit f6=true := by
      have := bit_set_of_land_pow2_ne hU6;change (na7&&&na8).testBit f6=true at this;rwa [tba,baet] at this
    have hbU5 : na7.testBit f5=true∧na8.testBit f5=true := by
      have := bit_set_of_land_pow2_ne hU5;change (na7&&&na8).testBit f5=true at this;rwa [tba,baet] at this
    have hb4 : ((na7.testBit f4=true∧na8.testBit f4=true)∧na6.testBit f4=true)∧na5.testBit f4=true := by
      have := bit_set_of_land_pow2_ne hU65_4;change (((na7&&&na8)&&&na6)&&&na5).testBit f4=true at this
      simpa only [tba,baet] using this
    have hb0 : ((na7.testBit f0=true∧na8.testBit f0=true)∧na6.testBit f0=true)∧na5.testBit f0=true := by
      have := bit_set_of_land_pow2_ne hU65_0;change (((na7&&&na8)&&&na6)&&&na5).testBit f0=true at this
      simpa only [tba,baet] using this
    have hU_tb : ∀ w,U.testBit w=true→ na7.testBit w=true∧na8.testBit w=true := fun w hw=>by
      change (na7&&&na8).testBit w=true at hw;rwa [tba,baet] at hw
    have edge_lt : ∀ x y : Fin 9,x < y→ T9.Adj x y→ ¬ EP k M s (fv x) (fv y) := fun x y hxy hadj=>by
      rcases t9_edge_cases x y hxy hadj with ⟨hx,hy⟩ | ⟨hy,hx⟩ | ⟨hy,hx⟩ | ⟨hy,hx⟩ | ⟨hy,hx⟩ | ⟨hy,hx⟩ | ⟨hx,hy⟩
      · obtain rfl : x=7 := Fin.ext hx;obtain rfl : y=8 := Fin.ext hy;exact hna ⟨f7,hf7'⟩ ⟨f8,hf8'⟩ hb78
      · obtain rfl : y=7 := Fin.ext hy
        interval_cases hxv : x.val <;> (have hxeq : x=⟨_,hxv ▸ x.isLt⟩ := Fin.ext hxv;rw [hxeq];apply hsym_ne;apply hna)
        · exact hb0.1.1.1
        · exact (hU_tb _ h1m.1.1.1.1).1
        · exact (hU_tb _ h2m.1.1.1).1
        · exact (hU_tb _ h3m.1.1.1.1).1
        · exact hb4.1.1.1
        · exact hbU5.1
        · exact hbU6.1
      · obtain rfl : y=8 := Fin.ext hy
        interval_cases hxv : x.val <;> (have hxeq : x=⟨_,hxv ▸ x.isLt⟩ := Fin.ext hxv;rw [hxeq];apply hsym_ne;apply hna)
        · exact hb0.1.1.2
        · exact (hU_tb _ h1m.1.1.1.1).2
        · exact (hU_tb _ h2m.1.1.1).2
        · exact (hU_tb _ h3m.1.1.1.1).2
        · exact hb4.1.1.2
        · exact hbU5.2
        · exact hbU6.2
      · obtain rfl : y=6 := Fin.ext hy
        rcases hx with hx | hx | hx | hx | hx <;> (have hxeq : x=⟨_,hx ▸ x.isLt⟩ := Fin.ext hx;rw [hxeq];apply hsym_ne;apply hna)
        · exact hb0.1.2
        · exact h1m.1.1.1.2
        · exact h2m.1.1.2
        · exact h3m.1.1.1.2
        · exact hb4.1.2
      · obtain rfl : y=5 := Fin.ext hy
        rcases hx with hx | hx | hx | hx <;> (have hxeq : x=⟨_,hx ▸ x.isLt⟩ := Fin.ext hx;rw [hxeq];apply hsym_ne;apply hna)
        · exact hb0.2
        · exact h1m.1.1.2
        · exact h3m.1.1.2
        · exact hb4.2
      · obtain rfl : y=4 := Fin.ext hy
        rcases hx with hx | hx <;> (have hxeq : x=⟨_,hx ▸ x.isLt⟩ := Fin.ext hx;rw [hxeq];apply hsym_ne;apply hna)
        · exact h1m.1.2
        · exact h2m.1.2
      · obtain rfl : x=0 := Fin.ext hx;obtain rfl : y=3 := Fin.ext hy;exact hna ⟨f0,hf0'⟩ ⟨f3,h3f.1⟩ h3m.1.2
    refine ⟨⟨fv,hinj⟩,fun x y hxy=>?_⟩
    rcases lt_or_gt_of_ne hxy.1 with hlt | hgt
    · exact edge_lt x y hlt hxy
    · rw [EP_symm hsym];exact edge_lt y x hgt hxy.symm
def pickBitV (n c X : ℕ) (f : ℕ→ ℕ→ ℕ→ Option ℕ) : Option ℕ :=
  lN c fun c =>
  lN (p17 c) fun cnt =>
    cond (Nat.beq cnt 0) none
      (cond (Nat.beq cnt 1)
        (lN (lsb17 c) fun v=>lN (Nat.pow 2 v) fun p2v =>
           cond (Nat.blt v n&&!Nat.beq (Nat.land c p2v) 0) (f v p2v X) none)
        (lN (Nat.mod X cnt) fun d=>lN (nthBitF c d) fun v =>
         lN (Nat.div X cnt) fun X'=>lN (Nat.pow 2 v) fun p2v =>
           cond (Nat.blt v n&&!Nat.beq (Nat.land c p2v) 0) (f v p2v X') none))
def mHRT (acc notAcc : ℕ) : List VRec→ List ℕ :=
  List.rec [] (fun e _ tl =>
    lN (cond (Nat.beq (Nat.land acc e.b) 0) (Nat.mul e.r 2)
      (Nat.lor (Nat.mul (Nat.land e.r notAcc) 2) 1)) fun hr=>hr :: tl)
def mHR (vr : List VRec) (acc notAcc : ℕ) : List ℕ :=
  Nat.mul acc 2 :: mHRT acc notAcc vr
lemma mHRs {k M acc s : ℕ}
    (hsym : sOK k M=true) (hs : ∀ u < k,s.testBit u=acc.testBit u) :
    let hrows := mHR (mkVR M k (2^k)) acc (Nat.xor (2^k - 1) acc)
    hrows.length=k+1 ∧
    (∀ x y : Fin (k+1),(hrows.getD x.val 0).testBit y.val=true↔EP k M s x y) := by
  have ⟨hvr_len,hvr_ok,hvr_get⟩ := mVRs M k
  have aux : ∀ (vr : List VRec) (hvr : ∀ e ∈ vr,vrOK k M e),
      (mHRT acc (Nat.xor (2^k - 1) acc) vr).length=vr.length ∧
      (∀ j (hj : j < vr.length) (y : Fin (k+1)),
        let e := vr.getD j ⟨0,0,0,0⟩
        ((mHRT acc (Nat.xor (2^k - 1) acc) vr).getD j 0).testBit y.val=true ↔
          EP k M s ⟨e.v+1,by
            have hm : e ∈ vr := by simp only [e,List.getD,lgEl hj,ogs];exact List.getElem_mem hj
            have := (hvr e hm).1;omega⟩ y) := by
    intro vr;induction vr with
    | nil=>intro _;exact ⟨rfl,fun _ hj=>by simp at hj⟩
    | cons e es ih =>
      intro hvr;have he := hvr e lmcs;have hrec := ih (fun x hx=>hvr x (lmco _ hx))
      have hstep : mHRT acc (Nat.xor (2^k - 1) acc) (e :: es) =
          (cond (Nat.beq (Nat.land acc e.b) 0) (Nat.mul e.r 2)
            (Nat.lor (Nat.mul (Nat.land e.r (Nat.xor (2^k - 1) acc)) 2) 1)) ::
          mHRT acc (Nat.xor (2^k - 1) acc) es := by
        change lN _ (fun hr=>hr :: mHRT acc (Nat.xor (2^k - 1) acc) es)=_;rw [lNe]
      rw [hstep]
      refine ⟨by rw [List.length_cons,List.length_cons,hrec.1],fun j hj y=>?_⟩
      cases j with
      | zero =>
        simp only [List.getD,List.getElem?_cons_zero,ogs]
        cases hbit : Nat.beq (Nat.land acc e.b) 0
        · rw [cond_false]
          have hne : Nat.land acc e.b≠0 := fun h0=>by rw [h0] at hbit;exact bnc hbit
          have hacce : acc.testBit e.v=true := by
            obtain ⟨w,hw⟩ := etbnz hne
            change (acc&&&e.b).testBit w=true at hw
            rw [tba,he.2.2.2,tb2,baet,dete] at hw;rw [hw.2];exact hw.1
          have hsu : s.testBit e.v=true := by rw [hs e.v he.1];exact hacce
          change (((e.r&&&((2^k - 1)^^^acc))*2)|||1).testBit y.val=true↔_
          rw [tbo,boet,show ((e.r&&&((2^k - 1)^^^acc))*2)=_ <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
          unfold EP;simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
          by_cases hy0 : y.val=0
          · simp [hy0,hsu]
          · have hyk : y.val - 1 < k := by have := y.isLt;omega
            rw [if_neg hy0,tblf (Nat.one_lt_two_pow hy0),det (by omega : 1≤ y.val),
              Bool.true_and,tba,tbx,tb2s,det hyk,
              baet,he.2.1,rvtbi hsym he.1,hs _ hyk]
            cases acc.testBit (y.val - 1) <;> simp [hsu]
        · rw [cond_true]
          have h0 := eqb hbit
          have hacce : acc.testBit e.v=false := by
            have hb : (acc&&&e.b).testBit e.v=false := by change (Nat.land acc e.b).testBit e.v=false;rw [h0];simp
            rw [tba,he.2.2.2,tb2] at hb;simpa using hb
          have hsu : s.testBit e.v=false := by rw [hs e.v he.1];exact hacce
          change (e.r*2).testBit y.val=true↔_
          rw [show e.r*2=e.r <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
          unfold EP;simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
          by_cases hy0 : y.val=0
          · simp [hy0,hsu]
          · rw [if_neg hy0,det (by omega : 1≤ y.val),Bool.true_and,he.2.1,rvtbi hsym he.1];simp [hsu]
      | succ j=>exact hrec.2 j (by simp at hj;omega) y
  have ⟨hlen,hget⟩ := aux (mkVR M k (2^k)) hvr_ok
  refine ⟨by rw [mHR,List.length_cons,hlen,hvr_len],fun x y=>?_⟩
  cases hx : x.val with
  | zero =>
    obtain rfl : x=0 := Fin.ext hx
    simp only [mHR,List.getD,List.getElem?_cons_zero,ogs]
    change (acc*2).testBit y.val=true↔_
    rw [show acc*2=acc <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
    unfold EP;simp only [Fin.val_zero,if_true]
    by_cases hy0 : y.val=0
    · simp [hy0]
    · have hyk : y.val - 1 < k := by have := y.isLt;omega
      simp [hy0,show 1≤ y.val by omega,hs _ hyk]
  | succ u =>
    have huk : u < k := by have := x.isLt;omega
    have h1 := hget u (by omega) y;have h2 := hvr_get u huk
    have hfin : (⟨((mkVR M k (2^k)).getD u ⟨0,0,0,0⟩).v+1,by
      have hm : (mkVR M k (2^k)).getD u ⟨0,0,0,0⟩ ∈ mkVR M k (2^k) := by
        simp only [List.getD,lgEl (by omega : u < (mkVR M k (2^k)).length),ogs]
        exact List.getElem_mem _
      have := (hvr_ok _ hm).1;omega⟩ : Fin (k+1))=x := Fin.ext (by dsimp only;rw [h2,hx])
    rw [← hfin];exact h1
def qDegMask (qdegs : List ℕ) (d : ℕ) : ℕ :=
  List.rec (fun _=>0) (fun qd _ rec b =>
    lN (Nat.mul b 2) fun b2=>cond (Nat.beq qd d) (Nat.lor b (rec b2)) (rec b2)) qdegs 1
def mkBuckets (qdegs : List ℕ) : List ℕ :=
  Nat.rec (fun _=>[]) (fun _ rec d=>qDegMask qdegs d :: rec (Nat.add d 1)) 9 0
def dSig (hdegs : List ℕ) : ℕ :=
  List.rec 0 (fun d _ a=>Nat.add a (Nat.pow 2 (Nat.mul 5 d))) hdegs
def mapNL (f : ℕ→ ℕ) : List ℕ→ List ℕ :=
  List.rec [] (fun x _ tl=>lN (f x) fun y=>y :: tl)
lemma mapNL_len (f : ℕ→ ℕ) (l : List ℕ) : (mapNL f l).length=l.length := by
  induction l with
  | nil=>rfl
  | cons x xs ih =>
    have hstep : mapNL f (x :: xs)=f x :: mapNL f xs := by change lN (f x) (fun y=>y :: mapNL f xs)=_;rw [lNe]
    rw [hstep];simp [ih]
def preNxt (n p2n : ℕ) : List ℕ→ List QRec :=
  List.rec [] (fun qM _ tl =>
    fNL (mRL qM n p2n) fun rs =>
    fNL (mapNL p17 rs) fun ds =>
    lN (dSig ds) fun dsig =>
    fNL (mkBuckets ds) fun bk =>
      ⟨qM,dsig,rs,bk⟩ :: tl)
lemma preNxt_spec (n : ℕ) (nxt : List ℕ) :
    ∀ q ∈ preNxt n (2^n) nxt,q.qM ∈ nxt∧q.rows=mRL q.qM n (2^n) := by
  induction nxt with
  | nil=>intro _ h;exact absurd h List.not_mem_nil
  | cons qM qs ih =>
    intro q hq
    have hstep : preNxt n (2^n) (qM :: qs) =
        ⟨qM,dSig (mapNL p17 (mRL qM n (2^n))),
          mRL qM n (2^n),mkBuckets (mapNL p17 (mRL qM n (2^n)))⟩ :: preNxt n (2^n) qs := by
      change fNL (mRL qM n (2^n)) (fun rs=>fNL (mapNL p17 rs) (fun ds =>
        lN (dSig ds) (fun dsig=>fNL (mkBuckets ds) (fun bk=>⟨qM,dsig,rs,bk⟩ :: preNxt n (2^n) qs))))=_
      simp only [fNLe,lNe]
    rw [hstep] at hq
    rcases lmc.mp hq with rfl | hq
    · exact ⟨lmcs,rfl⟩
    · have ⟨h1,h2⟩ := ih q hq;exact ⟨lmco _ h1,h2⟩
def filterQR (hsig : ℕ) : List QRec→ List QRec :=
  List.rec [] (fun q _ acc=>cond (Nat.beq q.dsig hsig) (q :: acc) acc)
lemma filterQR_mem (hsig : ℕ) (l : List QRec) : ∀ q ∈ filterQR hsig l,q ∈ l := by
  induction l with
  | nil=>intro _ h;exact absurd h List.not_mem_nil
  | cons a as ih =>
    intro q hq;change q ∈ cond (Nat.beq a.dsig hsig) (a :: filterQR hsig as) (filterQR hsig as) at hq
    cases hb : Nat.beq a.dsig hsig
    · rw [hb,cond_false] at hq;exact lmco _ (ih q hq)
    · rw [hb,cond_true] at hq
      rcases lmc.mp hq with rfl | hq
      · exact lmcs
      · exact lmco _ (ih q hq)
def getQR : List QRec→ ℕ→ QRec :=
  List.rec (fun _=>⟨0,0,[],[]⟩) (fun x _ rec k=>Nat.casesOn k x rec)
lemma getQR_mem (l : List QRec) : ∀ i < l.length,getQR l i ∈ l := by
  induction l with
  | nil=>intro _ hi;simp at hi
  | cons x xs ih =>
    intro i hi;cases i with
    | zero=>exact lmcs
    | succ i=>exact lmco _ (ih i (by simp at hi;omega))
def upAv (qv qvn : ℕ) : List ℕ→ ℕ→ List ℕ :=
  List.rec (fun _=>[]) (fun a _ rec hx =>
    lN (Nat.land a (cond (Nat.beq (Nat.mod hx 2) 1) qv qvn)) fun a' =>
      a' :: rec (Nat.div hx 2))
lemma upAvs (qv qvn : ℕ) : ∀ (av : List ℕ) (hx j : ℕ),
    (upAv qv qvn av hx).length=av.length ∧
    (j < av.length→ (upAv qv qvn av hx).getD j 0 =
      Nat.land (av.getD j 0) (cond (hx.testBit j) qv qvn)) := by
  intro av;induction av with
  | nil=>intro _ _;exact ⟨rfl,fun hj=>by simp at hj⟩
  | cons a rest ih =>
    intro hx j
    have hstep : upAv qv qvn (a :: rest) hx =
        Nat.land a (cond (Nat.beq (Nat.mod hx 2) 1) qv qvn) :: upAv qv qvn rest (hx/2) := by
      change lN _ (fun a'=>a' :: upAv qv qvn rest (Nat.div hx 2))=_;rw [lNe];rfl
    rw [hstep]
    refine ⟨by simp [(ih (hx/2) 0).1],fun hj=>?_⟩
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [show hx.testBit 0=Nat.beq (Nat.mod hx 2) 1 by rw [← tb_eq];unfold tb;simp [ndiv]]
    | succ j =>
      simp only [List.getD_cons_succ,Nat.testBit_succ]
      exact (ih (hx/2) j).2 (by simp at hj;omega)
def dIsoA (n allN : ℕ) (qrows : List ℕ) :
    List ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Option ℕ :=
  List.rec (fun _ _ _ X=>some X) (fun hx _ rec av p2x1 used X =>
    match av with
    | []=>none
    | a :: rest =>
      lN (Nat.land a (Nat.xor allN used)) fun cands =>
      pickBitV n cands X fun v p2v X' =>
        lN (getL qrows v) fun qv =>
        lN (Nat.xor (Nat.xor allN qv) p2v) fun qvn =>
        lN (Nat.lor used p2v) fun used' =>
        lN (Nat.div hx p2x1) fun hxShift =>
        lN (Nat.mul p2x1 2) fun p2x2 =>
          fNL (upAv qv qvn rest hxShift) fun rest' =>
            rec rest' p2x2 used' X')
def dIso (k allK allN : ℕ) (vr : List VRec) (acc sLo : ℕ)
    (nxt : List QRec) (X : ℕ) : Option ℕ :=
  lN (Nat.xor allK acc) fun notAcc =>
  fNL (mHD vr acc notAcc sLo) fun hdegs =>
  lN (dSig hdegs) fun hsig =>
  let runIso (q : QRec) (X2 : ℕ) : Option ℕ :=
    lN (Nat.add k 1) fun n =>
    fNL (mHR vr acc notAcc) fun hrows =>
    fNL (mapNL (getL q.bkt) hdegs) fun av0 =>
    dIsoA n allN q.rows hrows av0 2 0 X2
  match filterQR hsig nxt with
  | []=>none
  | q :: rest =>
    match rest with
    | []=>runIso q X
    | _ :: _ =>
      let cands := q :: rest
      lN (Nat.add rest.length 1) fun clen =>
      lN (Nat.div X clen) fun X2 =>
      runIso (getQR cands (Nat.mod X clen)) X2
lemma pickBitV_sound {n c X Y : ℕ} {f : ℕ→ ℕ→ ℕ→ Option ℕ}
    (h : pickBitV n c X f=some Y) :
    ∃ v X',v < n∧c.testBit v=true∧f v (2^v) X'=some Y := by
  unfold pickBitV at h;rw [lNe,lNe] at h
  cases hc0 : Nat.beq (p17 c) 0
  · rw [hc0,cond_false] at h
    cases hc1 : Nat.beq (p17 c) 1
    · rw [hc1,cond_false,lNe,lNe,lNe,lNe] at h
      set v := nthBitF c (Nat.mod X (p17 c))
      cases hok : (Nat.blt v n&&!Nat.beq (Nat.land c (Nat.pow 2 v)) 0)
      · rw [hok,cond_false] at h;cases h
      · rw [hok,cond_true] at h;rw [baet] at hok
        exact ⟨v,Nat.div X (p17 c),nbLt.mp hok.1,bit_set_of_land_pow2_ne hok.2,h⟩
    · rw [hc1,cond_true,lNe,lNe] at h
      set v := lsb17 c
      cases hok : (Nat.blt v n&&!Nat.beq (Nat.land c (Nat.pow 2 v)) 0)
      · rw [hok,cond_false] at h;cases h
      · rw [hok,cond_true] at h;rw [baet] at hok
        exact ⟨v,X,nbLt.mp hok.1,bit_set_of_land_pow2_ne hok.2,h⟩
  · rw [hc0,cond_true] at h;cases h
lemma dIsoAs {n qM : ℕ} (hqsym : sOK n qM=true)
    (hEP : Fin n→ Fin n→ Prop)
    (hEP_symm : ∀ a b,hEP a b↔hEP b a) (hEP_irrefl : ∀ a,¬ hEP a a) :
    ∀ (hrows av : List ℕ) (x p2x1 used X Y : ℕ) (Pprev : Fin x→ Fin n)
      (hxn : x+hrows.length=n) (hav : av.length=hrows.length),p2x1=2^(x+1) →
      (∀ (j : ℕ) (hj : j < hrows.length) (y : Fin n),
        (hrows.getD j 0).testBit y.val=true↔hEP ⟨x+j,by omega⟩ y) →
      (∀ (j : ℕ) (hj : j < av.length) (w : ℕ),
        (av.getD j 0).testBit w=true →
          ∀ (a : Fin x),hEP ⟨a.val,by omega⟩ ⟨x+j,by omega⟩↔eM n qM (Pprev a).val w) →
      (∀ a b : Fin x,a < b→ (hEP ⟨a.val,by omega⟩ ⟨b.val,by omega⟩↔eM n qM (Pprev a).val (Pprev b).val)) →
      (∀ a b : Fin x,a≠b→ Pprev a≠Pprev b) →
      (∀ a : Fin x,used.testBit (Pprev a).val=true) →
      dIsoA n (2^n - 1) (mRL qM n (2^n)) hrows av p2x1 used X=some Y →
      ∃ f : Fin n ≃ Fin n,∀ a b : Fin n,hEP a b↔eM n qM (f a).val (f b).val := by
  intro hrows;induction hrows with
  | nil =>
    intro av x p2x1 used X Y Pprev hxn _ _ _ _ hpres hinj _ _
    have hx : x=n := by simpa using hxn
    subst x
    have hbij : Function.Bijective Pprev :=
      Finite.injective_iff_bijective.mp (fun a b hab=>by by_contra hne;exact hinj a b hne hab)
    refine ⟨Equiv.ofBijective Pprev hbij,fun a b=>?_⟩
    show hEP a b↔eM n qM (Pprev a).val (Pprev b).val
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hpres a b hlt
    · exact ⟨fun h=>(hEP_irrefl a h).elim,fun h=>(h.2.2.1 rfl).elim⟩
    · rw [hEP_symm,eMc hqsym];exact hpres b a hgt
  | cons hx hrest ih =>
    intro av x p2x1 used X Y Pprev hxn hav hp2x1 hhr hav_spec hpres hinj hused hdec
    cases av with
    | nil=>simp at hav
    | cons a rest =>
      change (lN (Nat.land a (Nat.xor (2^n - 1) used)) fun cands =>
        pickBitV n cands X fun v p2v X' =>
          lN (getL (mRL qM n (2^n)) v) fun qv =>
          lN (Nat.xor (Nat.xor (2^n - 1) qv) p2v) fun qvn =>
          lN (Nat.lor used p2v) fun used' =>
          lN (Nat.div hx p2x1) fun hxShift =>
          lN (Nat.mul p2x1 2) fun p2x2 =>
            fNL (upAv qv qvn rest hxShift) fun rest' =>
              dIsoA n (2^n - 1) (mRL qM n (2^n)) hrest rest' p2x2 used' X')=some Y at hdec
      rw [lNe] at hdec
      obtain ⟨v,X',hvn,hcv,hstep⟩ := pickBitV_sound hdec
      simp only [lNe,fNLe,getL_mkRowList qM n hvn] at hstep
      change (a&&&((2^n - 1)^^^used)).testBit v=true at hcv
      rw [tba,tbx,tb2s,det hvn,baet] at hcv
      have hav_v : a.testBit v=true := hcv.1
      have hused_v : used.testBit v=false := by cases hbu : used.testBit v <;> [rfl;(rw [hbu] at hcv;simp at hcv)]
      let Pnext : Fin (x+1)→ Fin n := fun i=>if hi : i.val < x then Pprev ⟨i.val,hi⟩ else ⟨v,hvn⟩
      have hPnext_lt : ∀ (i : Fin (x+1)) (hi : i.val < x),Pnext i=Pprev ⟨i.val,hi⟩ := fun i hi=>dif_pos hi
      have hPnext_eq : Pnext ⟨x,by omega⟩=⟨v,hvn⟩ := dif_neg (lt_irrefl x)
      have hxn' : x+1+hrest.length=n := by simp at hxn;omega
      have hup := upAvs (rv qM n (2^n) v)
        (Nat.xor (Nat.xor (2^n - 1) (rv qM n (2^n) v)) (2^v)) rest (hx/p2x1)
      have hav' : (upAv (rv qM n (2^n) v)
          (Nat.xor (Nat.xor (2^n - 1) (rv qM n (2^n) v)) (2^v)) rest (hx/p2x1)).length=hrest.length := by
        rw [(hup 0).1];simp at hav;omega
      have hp2x2 : Nat.mul p2x1 2=2^(x+1+1) := by rw [nmul,hp2x1,← Nat.pow_succ]
      have hhr' : ∀ (j : ℕ) (hj : j < hrest.length) (y : Fin n),
          (hrest.getD j 0).testBit y.val=true↔hEP ⟨x+1+j,by omega⟩ y := fun j hj y=>by
        simpa [List.getD,show x+(j+1)=x+1+j by omega] using hhr (j+1) (by simp;omega) y
      have hav_spec' : ∀ (j : ℕ) (hj : j < (upAv (rv qM n (2^n) v)
            (Nat.xor (Nat.xor (2^n - 1) (rv qM n (2^n) v)) (2^v)) rest (hx/p2x1)).length) (w : ℕ),
          ((upAv (rv qM n (2^n) v)
            (Nat.xor (Nat.xor (2^n - 1) (rv qM n (2^n) v)) (2^v)) rest (hx/p2x1)).getD j 0).testBit w=true →
            ∀ (a' : Fin (x+1)),hEP ⟨a'.val,by omega⟩ ⟨x+1+j,by omega⟩↔eM n qM (Pnext a').val w := by
        intro j hj w hw a'
        have hjr : j < rest.length := by rw [(hup 0).1] at hj;exact hj
        rw [(hup j).2 hjr] at hw
        have htb_shift : (hx/p2x1).testBit j=hx.testBit (x+1+j) := by
          rw [hp2x1,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
        rw [htb_shift] at hw
        change (rest.getD j 0&&&cond (hx.testBit (x+1+j)) (rv qM n (2^n) v)
          ((2^n - 1)^^^rv qM n (2^n) v^^^2^v)).testBit w=true at hw
        rw [tba,baet] at hw
        by_cases ha' : a'.val < x
        · rw [hPnext_lt a' ha']
          simpa [show x+(j+1)=x+1+j by omega] using
            hav_spec (j+1) (by simp;omega) w (by simpa [List.getD] using hw.1) ⟨a'.val,ha'⟩
        · have ha_fin : a'=⟨x,by omega⟩ := Fin.ext (by dsimp only;have := a'.isLt;omega)
          rw [ha_fin,hPnext_eq]
          have hhx0 : hx.testBit (x+1+j)=true↔hEP ⟨x,by omega⟩ ⟨x+1+j,by omega⟩ := by
            simpa [List.getD] using hhr 0 (by simp) ⟨x+1+j,by omega⟩
          dsimp only
          cases hbx : hx.testBit (x+1+j)
          · rw [hbx,cond_false] at hw
            have hne_ep : ¬ hEP ⟨x,by omega⟩ ⟨x+1+j,by omega⟩ := fun h=>by rw [← hhx0,hbx] at h;exact bnc h
            have hwn : w < n := by
              by_contra hge
              have hr := rvhf qM n v w (by omega)
              have h2v : (2^v).testBit w=false := by rw [tb2];simp;omega
              rw [tbx,tbx,tb2s,hr,h2v] at hw
              simp [show ¬ w < n by omega] at hw
            rw [tbx,tbx,tb2s,det hwn,tb2] at hw
            have hne_vw : v≠w := fun e=>by subst e;rw [sOKi hqsym hvn] at hw;simp at hw
            rw [def' hne_vw] at hw
            have hrf : (rv qM n (2^n) v).testBit w=false := by
              cases hbr : (rv qM n (2^n) v).testBit w <;> [rfl;(rw [hbr] at hw;simp at hw)]
            have hne_ed : ¬ eM n qM v w := fun h=>by have ht := (rvtbi hqsym hvn).2 h;rw [hrf] at ht;exact bnc ht
            exact ⟨fun h=>(hne_ep h).elim,fun h=>(hne_ed h).elim⟩
          · rw [hbx,cond_true] at hw
            exact ⟨fun _=>(rvtbi hqsym hvn).1 hw.2,fun _=>hhx0.mp hbx⟩
      have hpres' : ∀ a' b' : Fin (x+1),a' < b' →
          (hEP ⟨a'.val,by omega⟩ ⟨b'.val,by omega⟩↔eM n qM (Pnext a').val (Pnext b').val) := by
        intro a' b' hab
        have ha' : a'.val < x := by have := b'.isLt;omega
        rw [hPnext_lt a' ha']
        by_cases hb' : b'.val < x
        · rw [hPnext_lt b' hb'];exact hpres ⟨a'.val,ha'⟩ ⟨b'.val,hb'⟩ hab
        · have hb_fin : b'=⟨x,by omega⟩ := Fin.ext (by dsimp only;have := b'.isLt;omega)
          rw [hb_fin,hPnext_eq];simpa [List.getD] using hav_spec 0 (by simp) v hav_v ⟨a'.val,ha'⟩
      have hinj' : ∀ a' b' : Fin (x+1),a'≠b'→ Pnext a'≠Pnext b' := by
        intro a' b' hab
        by_cases ha' : a'.val < x <;> by_cases hb' : b'.val < x
        · rw [hPnext_lt a' ha',hPnext_lt b' hb']
          exact hinj ⟨a'.val,ha'⟩ ⟨b'.val,hb'⟩ (fun e=>hab (Fin.ext (congrArg (Fin.val : Fin x→ ℕ) e)))
        · have hb_fin : b'=⟨x,by omega⟩ := Fin.ext (by dsimp only;have := b'.isLt;omega)
          rw [hPnext_lt a' ha',hb_fin,hPnext_eq];intro e
          have hu := hused ⟨a'.val,ha'⟩;rw [congrArg Fin.val e,hused_v] at hu;exact bnc hu
        · have ha_fin : a'=⟨x,by omega⟩ := Fin.ext (by dsimp only;have := a'.isLt;omega)
          rw [ha_fin,hPnext_eq,hPnext_lt b' hb'];intro e
          have hu := hused ⟨b'.val,hb'⟩;rw [← congrArg Fin.val e,hused_v] at hu;exact bnc hu
        · exact (hab (Fin.ext (by have := a'.isLt;have := b'.isLt;omega))).elim
      have hused' : ∀ a' : Fin (x+1),(Nat.lor used (2^v)).testBit (Pnext a').val=true := fun a'=>by
        change (used|||2^v).testBit (Pnext a').val=true;rw [tbo,boet]
        by_cases ha' : a'.val < x
        · rw [hPnext_lt a' ha'];exact Or.inl (hused ⟨a'.val,ha'⟩)
        · have ha_fin : a'=⟨x,by omega⟩ := Fin.ext (by dsimp only;have := a'.isLt;omega)
          rw [ha_fin,hPnext_eq,tb2];exact Or.inr (det rfl)
      exact ih _ (x+1) (Nat.mul p2x1 2) (Nat.lor used (2^v)) X' Y Pnext hxn' hav' hp2x2 hhr' hav_spec' hpres' hinj' hused' hstep
theorem dIsos {k M acc s X Y : ℕ} {nxt : List ℕ} {A : ℕ→ List ℕ}
    (hsym : sOK k M=true) (hnxt_sym : ∀ qM ∈ nxt,sOK (k+1) qM=true)
    (hA : A (k+1)=nxt) (hs : ∀ u < k,s.testBit u=acc.testBit u)
    (h : dIso k (2^k - 1) (2^(k+1) - 1) (mkVR M k (2^k)) acc (p16 acc)
      (preNxt (k+1) (2^(k+1)) nxt) X=some Y) :
    ∃ b ∈ A (k+1),∃ f : Fin (k+1) ≃ Fin (k+1),∀ x y,EP k M s x y↔eM (k+1) b (f x).val (f y).val := by
  unfold dIso at h;simp only [lNe,fNLe] at h
  set notAcc := Nat.xor (2^k - 1) acc
  set hdegs := mHD (mkVR M k (2^k)) acc notAcc (p16 acc)
  set hsig := dSig hdegs
  have ⟨hhr_len,hhr_tb⟩ := mHRs hsym hs
  have ⟨hvr_len,hvr_ok,_⟩ := mVRs M k
  have hdegs_len : hdegs.length=k+1 := by
    have htl : ∀ vr : List VRec,(mHDT acc notAcc vr).length=vr.length := fun vr=>by
      induction vr with
      | nil=>rfl
      | cons e es ih =>
        have hstep : (mHDT acc notAcc (e :: es)).length=(mHDT acc notAcc es).length+1 := by
          change (lN _ (fun d=>d :: mHDT acc notAcc es)).length=_;rw [lNe];rfl
        rw [hstep,ih];rfl
    simp [hdegs,mHD,htl,hvr_len]
  have hhr_len' : (mHR (mkVR M k (2^k)) acc notAcc).length=k+1 := hhr_len
  have hhr_tb' : ∀ x y : Fin (k+1),((mHR (mkVR M k (2^k)) acc notAcc).getD x.val 0).testBit y.val=true↔EP k M s x y := hhr_tb
  have run_ok : ∀ (q : QRec) (X2 : ℕ),q ∈ preNxt (k+1) (2^(k+1)) nxt →
      dIsoA (Nat.add k 1) (2^(k+1) - 1) q.rows
        (mHR (mkVR M k (2^k)) acc notAcc) (mapNL (getL q.bkt) hdegs) 2 0 X2=some Y →
      ∃ b ∈ A (k+1),∃ f : Fin (k+1) ≃ Fin (k+1),∀ x y,EP k M s x y↔eM (k+1) b (f x).val (f y).val := by
    intro q X2 hqmem hdec
    have ⟨hqM_mem,hqrows⟩ := preNxt_spec (k+1) nxt q hqmem
    rw [hqrows] at hdec
    obtain ⟨f,hf⟩ := dIsoAs (hnxt_sym q.qM hqM_mem) (EP k M s) (EP_symm hsym) EP_irrefl
      (mHR (mkVR M k (2^k)) acc notAcc) (mapNL (getL q.bkt) hdegs) 0 2 0 X2 Y Fin.elim0
      (by simp [hhr_len']) (by simp [mapNL_len,hdegs_len,hhr_len']) rfl
      (fun j hj y=>by
        have hjk : j < k+1 := by omega
        exact (hhr_tb' ⟨j,hjk⟩ y).trans (by simp))
      (fun _ _ _ _ a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) hdec
    exact ⟨q.qM,hA ▸ hqM_mem,f,hf⟩
  cases hflt : filterQR hsig (preNxt (k+1) (2^(k+1)) nxt) with
  | nil=>rw [hflt] at h;cases h
  | cons q rest =>
    rw [hflt] at h
    cases rest with
    | nil =>
      exact run_ok q X (filterQR_mem hsig _ q (by rw [hflt];exact lmcs)) h
    | cons q2 rest2 =>
      set cands := q :: q2 :: rest2
      set clen := Nat.add (q2 :: rest2).length 1
      have hidx : Nat.mod X clen < cands.length := nml X (by simp [clen])
      have hmem : getQR cands (Nat.mod X clen) ∈ preNxt (k+1) (2^(k+1)) nxt :=
        filterQR_mem hsig _ _ (by rw [hflt];exact getQR_mem cands _ hidx)
      exact run_ok _ (Nat.div X clen) hmem h
def dfsStep (k allK allN : ℕ) (R lowD : List ℕ) (vr : List VRec) (nxt : List QRec)
    (rec : ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ List VRec→ List VRec→ List VRec→ List ℕ→ ℕ→ Option ℕ)
    (i p2i acc sLo dom : ℕ) (accL outL remR : List VRec) (cl : List ℕ) (X : ℕ) : Option ℕ :=
  lN (Nat.div X 2) fun Xh =>
  cond (Nat.beq (Nat.mod X 2) 0)
    (dEmb k allK allN R i p2i acc Xh)
    (match remR,cl with
     | [],_=>dIso k allK allN vr acc sLo nxt Xh
     | _,[]=>none
     | e :: remR',_ :: cl' =>
       lN (Nat.add i 1) fun i1 =>
       lN (Nat.mul p2i 2) fun p2i1 =>
       lN (Nat.lor acc p2i) fun accIn =>
       lN (Nat.add sLo 1) fun sLo1 =>
       lN (Nat.lor dom (Nat.lor p2i e.r)) fun domIn =>
       let accLIn := e :: accL
       let resIn :=
         cond (p2I accIn e accL outL||p3I allK p2i1 sLo1 accIn domIn lowD accLIn||(Nat.beq i1 k&&pTF vr allK accIn sLo1))
           (some Xh)
           (rec i1 p2i1 accIn sLo1 domIn accLIn outL remR' cl' Xh)
       match resIn with
       | none=>none
       | some Y =>
         lN Y fun Y =>
         let cmOut := match cl' with | c :: _=>c | []=>0
         cond (Nat.blt e.d sLo||!Nat.beq (Nat.land cmOut (Nat.xor allK dom)) 0||p2O acc e accL||(Nat.beq i1 k&&pTF vr allK acc sLo))
           (some Y)
           (rec i1 p2i1 acc sLo dom accL (e :: outL) remR' cl' Y))
def dfs (k allK allN : ℕ) (R lowD : List ℕ) (vr : List VRec) (nxt : List QRec) (fuel : ℕ) :
    ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ List VRec→ List VRec→ List VRec→ List ℕ→ ℕ→ Option ℕ :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _=>none) (fun _ rec=>dfsStep k allK allN R lowD vr nxt rec) fuel
lemma dfs_succ (k allK allN : ℕ) (R lowD : List ℕ) (vr : List VRec) (nxt : List QRec) (fuel : ℕ) :
    dfs k allK allN R lowD vr nxt (fuel+1)=dfsStep k allK allN R lowD vr nxt (dfs k allK allN R lowD vr nxt fuel) := rfl
structure DfsInv (k M i p2i acc sLo dom : ℕ) (accL outL remR : List VRec) (cl : List ℕ) : Prop where
  hik : i≤ k
  hp2i : p2i=2^i
  hacc : acc < 2^i
  hsLo : sLo=p16 acc
  hdom : ∀ v < k,dom.testBit v=true↔(acc.testBit v=true∨∃ u < i,acc.testBit u=true∧eM k M u v)
  hA : ∀ e ∈ accL,vrOK k M e∧e.v < i∧acc.testBit e.v=true
  hO : ∀ e ∈ outL,vrOK k M e∧e.v < i∧acc.testBit e.v=false
  hrem : remR=(mkVR M k (2^k)).drop i
  hcl : cl=(mCl (mkVR M k (2^k)) k).drop i
lemma prune1_cm_sound {k M i acc dom s cm : ℕ}
    (hsym : sOK k M=true) (hs : ∀ u < i,s.testBit u=acc.testBit u)
    (hdom : ∀ v < k,dom.testBit v=true↔(acc.testBit v=true∨∃ u < i,acc.testBit u=true∧eM k M u v))
    (hcm : ∀ u,cm.testBit u=true→ u < k∧u < i∧rv M k (2^k) u < 2^i)
    (h : (!Nat.beq (Nat.land cm (Nat.xor (2^k - 1) dom)) 0)=true) :
    ∃ v : Fin k,¬ s.testBit v.val=true∧∀ u : Fin k,s.testBit u.val=true→ ¬ eM k M u.val v.val := by
  rw [Bool.not_eq_true'] at h
  have hne : Nat.land cm (Nat.xor (2^k - 1) dom)≠0 := fun e=>by rw [e] at h;exact bnc h
  obtain ⟨v,hv⟩ := etbnz hne
  change (cm&&&((2^k - 1)^^^dom)).testBit v=true at hv
  rw [tba,tbx,tb2s,baet] at hv
  have ⟨hvk,hvi,hrv_lt⟩ := hcm v hv.1
  have hdom_f : dom.testBit v=false := by cases hbd : dom.testBit v <;> [rfl;(rw [det hvk,hbd] at hv;simp at hv)]
  have hnot_dom : ¬ (acc.testBit v=true∨∃ u < i,acc.testBit u=true∧eM k M u v) := fun h' =>
    bnc (hdom_f.symm.trans ((hdom v hvk).mpr h'))
  have hacc_v : acc.testBit v=false := by cases hba : acc.testBit v <;> [rfl;exact (hnot_dom (Or.inl hba)).elim]
  refine ⟨⟨v,hvk⟩,by rw [hs v hvi,hacc_v];simp,fun u hu hed=>?_⟩
  have hrow : (rv M k (2^k) v).testBit u.val=true := (rvtbi hsym hvk).2 ((eMc hsym).mp hed)
  have hui : u.val < i := by by_contra hge;rw [tblfg hrv_lt (by omega : i≤ u.val)] at hrow;exact bnc hrow
  exact hnot_dom (Or.inr ⟨u.val,hui,by rw [← hs u.val hui];exact hu,hed⟩)
lemma p16o2 {k i acc : ℕ} (hik : i < k) (hk16 : k≤ 16) (hacc : acc < 2^i) :
    p16 (Nat.lor acc (2^i))=p16 acc+1 := by
  have hlt1 : acc < 2^k := lt_of_lt_of_le hacc (plpr (by norm_num) (by omega))
  have hlt2 : Nat.lor acc (2^i) < 2^k := nol hlt1 (npl (by norm_num) hik)
  rw [p16cf hk16 _ hlt2,p16cf hk16 _ hlt1]
  have hnotmem : (⟨i,hik⟩ : Fin k) ∉ univ.filter (fun u : Fin k=>acc.testBit u.val=true) := by
    simp [tblf hacc]
  have heq : univ.filter (fun u : Fin k=>(Nat.lor acc (2^i)).testBit u.val=true) =
      insert ⟨i,hik⟩ (univ.filter (fun u : Fin k=>acc.testBit u.val=true)) := by
    ext u;simp only [fmFl,fmUv,true_and,mem_insert,Fin.ext_iff]
    change (acc|||2^i).testBit u.val=true↔_
    rw [tbo,boet,tb2,dete];tauto
  rw [heq,card_insert_of_notMem hnotmem]
lemma dfsInv_head {k M i p2i acc sLo dom : ℕ} {accL outL remR' : List VRec} {e : VRec} {cl : List ℕ}
    (inv : DfsInv k M i p2i acc sLo dom accL outL (e :: remR') cl) :
    i < k∧e=⟨i,rv M k (2^k) i,p16 (rv M k (2^k) i),2^i⟩∧vrOK k M e ∧
    remR'=(mkVR M k (2^k)).drop (i+1)∧cl.tail=(mCl (mkVR M k (2^k)) k).drop (i+1) := by
  have ⟨hvr_len,_,hvr_get⟩ := mVRs M k
  have hi_lt : i < k := by
    by_contra hge
    have hdrop : (mkVR M k (2^k)).drop i=[] := List.drop_eq_nil_iff.mpr (by rw [hvr_len];omega)
    have hr := inv.hrem;rw [hdrop] at hr;cases hr
  have he_eq : e=⟨i,rv M k (2^k) i,p16 (rv M k (2^k) i),2^i⟩ := by
    have h0 : (e :: remR').getD 0 ⟨0,0,0,0⟩=e := rfl
    rw [inv.hrem] at h0
    have h1 : ((mkVR M k (2^k)).drop i).getD 0 ⟨0,0,0,0⟩=(mkVR M k (2^k)).getD i ⟨0,0,0,0⟩ := by
      simp [List.getD,List.getElem?_drop]
    rw [h1,hvr_get i hi_lt] at h0;exact h0.symm
  refine ⟨hi_lt,he_eq,by rw [he_eq];exact ⟨hi_lt,rfl,rfl,rfl⟩,?_,by rw [inv.hcl,List.tail_drop]⟩
  have := congrArg List.tail inv.hrem;simpa [List.tail_drop] using this
lemma dfsInv_stepIn {k M i p2i acc sLo dom : ℕ} {accL outL remR' : List VRec} {e : VRec} {cl : List ℕ}
    (hsym : sOK k M=true) (hk16 : k≤ 16)
    (inv : DfsInv k M i p2i acc sLo dom accL outL (e :: remR') cl) :
    DfsInv k M (i+1) (Nat.mul p2i 2) (Nat.lor acc p2i) (Nat.add sLo 1) (Nat.lor dom (Nat.lor p2i e.r))
      (e :: accL) outL remR' cl.tail := by
  have ⟨hi_lt,he_eq,he_ok,hrem',hcl'⟩ := dfsInv_head inv
  have hp2i1 : Nat.mul p2i 2=2^(i+1) := by rw [nmul,inv.hp2i,Nat.pow_succ]
  have hacc_eq : Nat.lor acc p2i=Nat.lor acc (2^i) := by rw [inv.hp2i]
  have haccIn_lt : Nat.lor acc p2i < 2^(i+1) := by
    rw [hacc_eq];exact nol (lt_trans inv.hacc (npl (by norm_num) (Nat.lt_succ_self i)))
      (npl (by norm_num) (Nat.lt_succ_self i))
  have hsLo1 : Nat.add sLo 1=p16 (Nat.lor acc p2i) := by
    rw [inv.hsLo,hacc_eq,p16o2 hi_lt hk16 inv.hacc]
  refine ⟨by omega,hp2i1,haccIn_lt,hsLo1,?_,?_,?_,hrem',hcl'⟩
  · intro v hvk
    change (dom|||(p2i|||e.r)).testBit v=true↔_
    rw [tbo,tbo,boet,boet,inv.hdom v hvk,inv.hp2i,
      tb2,dete,he_eq];dsimp only;rw [rvtbi hsym hi_lt]
    have htb : ∀ w,(Nat.lor acc (2^i)).testBit w=true↔acc.testBit w=true∨w=i := fun w=>by
      change (acc|||2^i).testBit w=true↔_
      rw [tbo,boet,tb2,dete]
      exact or_congr Iff.rfl eq_comm
    constructor
    · rintro ((ha | ⟨u,hui,hau,hed⟩) | (rfl | hed))
      · exact Or.inl ((htb v).mpr (Or.inl ha))
      · exact Or.inr ⟨u,by omega,(htb u).mpr (Or.inl hau),hed⟩
      · exact Or.inl ((htb i).mpr (Or.inr rfl))
      · exact Or.inr ⟨i,by omega,(htb i).mpr (Or.inr rfl),hed⟩
    · rintro (hv | ⟨u,hui,hau,hed⟩)
      · rcases (htb v).mp hv with ha | rfl <;> [exact Or.inl (Or.inl ha);exact Or.inr (Or.inl rfl)]
      · rcases (htb u).mp hau with ha | rfl
        · have hui' : u < i := by by_contra hge;rw [tblfg inv.hacc (by omega : i≤ u)] at ha;exact bnc ha
          exact Or.inl (Or.inr ⟨u,hui',ha,hed⟩)
        · exact Or.inr (Or.inr hed)
  · intro x hx;rcases lmc.mp hx with rfl | hx
    · refine ⟨he_ok,by rw [he_eq];dsimp only;omega,?_⟩
      change (acc|||p2i).testBit x.v=true;rw [tbo,inv.hp2i,he_eq];dsimp only
      rw [tb2];simp
    · have h1 := inv.hA x hx;refine ⟨h1.1,by omega,?_⟩
      change (acc|||p2i).testBit x.v=true;rw [tbo,h1.2.2,Bool.true_or]
  · intro y hy;have h1 := inv.hO y hy;refine ⟨h1.1,by omega,?_⟩
    change (acc|||p2i).testBit y.v=false
    rw [tbo,h1.2.2,inv.hp2i,tb2,def' (by omega : i≠y.v)];rfl
lemma dfsInv_stepOut {k M i p2i acc sLo dom : ℕ} {accL outL remR' : List VRec} {e : VRec} {cl : List ℕ}
    (inv : DfsInv k M i p2i acc sLo dom accL outL (e :: remR') cl) :
    DfsInv k M (i+1) (Nat.mul p2i 2) acc sLo dom accL (e :: outL) remR' cl.tail := by
  have ⟨hi_lt,he_eq,he_ok,hrem',hcl'⟩ := dfsInv_head inv
  have hp2i1 : Nat.mul p2i 2=2^(i+1) := by rw [nmul,inv.hp2i,Nat.pow_succ]
  have hacc_lt1 : acc < 2^(i+1) := lt_trans inv.hacc (npl (by norm_num) (Nat.lt_succ_self i))
  refine ⟨by omega,hp2i1,hacc_lt1,inv.hsLo,?_,?_,?_,hrem',hcl'⟩
  · intro v hvk;rw [inv.hdom v hvk]
    refine or_congr Iff.rfl ⟨fun ⟨u,hu,h1,h2⟩=>⟨u,by omega,h1,h2⟩,fun ⟨u,hu,h1,h2⟩=>?_⟩
    have hui : u < i := by by_contra hge;rw [tblfg inv.hacc (by omega : i≤ u)] at h1;exact bnc h1
    exact ⟨u,hui,h1,h2⟩
  · intro x hx;have h1 := inv.hA x hx;exact ⟨h1.1,by omega,h1.2.2⟩
  · intro y hy;rcases lmc.mp hy with rfl | hy
    · refine ⟨he_ok,by rw [he_eq];dsimp only;omega,?_⟩
      rw [he_eq];dsimp only;exact tblf inv.hacc
    · have h1 := inv.hO y hy;exact ⟨h1.1,by omega,h1.2.2⟩
lemma dfs_sound {k M : ℕ} {nxt : List ℕ} {A : ℕ→ List ℕ}
    (hsym : sOK k M=true) (hnxt_sym : ∀ qM ∈ nxt,sOK (k+1) qM=true)
    (hk16 : k≤ 16) (hA : A (k+1)=nxt) :
    ∀ fuel i p2i acc sLo dom accL outL remR cl X Y,
      DfsInv k M i p2i acc sLo dom accL outL remR cl →
      dfs k (2^k - 1) (2^(k+1) - 1) (mRL M k (2^k)) (mLD (mkVR M k (2^k)))
        (mkVR M k (2^k)) (preNxt (k+1) (2^(k+1)) nxt) fuel i p2i acc sLo dom accL outL remR cl X=some Y →
      ∀ s,(∀ u < i,s.testBit u=acc.testBit u)→ Good A k M s := by
  have ⟨hvr_len,hvr_ok,_⟩ := mVRs M k
  intro fuel;induction fuel with
  | zero=>intro _ _ _ _ _ _ _ _ _ _ _ _ h;cases h
  | succ fuel ih =>
    intro i p2i acc sLo dom accL outL remR cl X Y inv h s hs
    rw [dfs_succ] at h;unfold dfsStep at h;rw [lNe] at h
    cases hb : Nat.beq (Nat.mod X 2) 0
    · rw [hb,cond_false] at h
      cases hrem : remR with
      | nil =>
        rw [hrem] at h
        have hik_eq : i=k := by
          have : ((mkVR M k (2^k)).drop i).length=0 := by rw [← inv.hrem,hrem];rfl
          rw [List.length_drop,hvr_len] at this;have := inv.hik;omega
        subst hik_eq;rw [inv.hsLo] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dIsos hsym hnxt_sym hA hs h))))))
      | cons e remR' =>
        rw [hrem] at h
        cases hcl_eq : cl with
        | nil=>rw [hcl_eq] at h;cases h
        | cons cm cl' =>
          rw [hcl_eq] at h;simp only [lNe] at h
          rw [hrem,hcl_eq] at inv
          have ⟨hi_lt,he_eq,_,_,_⟩ := dfsInv_head inv
          have invIn := dfsInv_stepIn hsym hk16 inv
          have invOut := dfsInv_stepOut inv
          dsimp only [List.tail_cons] at invIn invOut
          set accIn := Nat.lor acc p2i
          set domIn := Nat.lor dom (Nat.lor p2i e.r)
          set pIn := p2I accIn e accL outL||p3I (2^k - 1) (Nat.mul p2i 2) (Nat.add sLo 1) accIn domIn (mLD (mkVR M k (2^k))) (e :: accL) ||
            (Nat.beq (Nat.add i 1) k&&pTF (mkVR M k (2^k)) (2^k - 1) accIn (Nat.add sLo 1))
          set resIn := cond pIn (some (Nat.div X 2))
            (dfs k (2^k - 1) (2^(k+1) - 1) (mRL M k (2^k)) (mLD (mkVR M k (2^k)))
              (mkVR M k (2^k)) (preNxt (k+1) (2^(k+1)) nxt) fuel (Nat.add i 1) (Nat.mul p2i 2) accIn (Nat.add sLo 1) domIn (e :: accL) outL remR' cl' (Nat.div X 2))
          cases hres : resIn with
          | none=>rw [hres] at h;cases h
          | some Z =>
            rw [hres] at h
            by_cases hsi : s.testBit i=true
            · have hs_in : ∀ u < i+1,s.testBit u=accIn.testBit u := fun u hu=>by
                change s.testBit u=(acc|||p2i).testBit u;rw [tbo,inv.hp2i,tb2]
                by_cases hui : u=i
                · subst hui;simp [hsi]
                · rw [hs u (by omega),def' (Ne.symm hui),Bool.or_false]
              cases hpIn : pIn
              · dsimp only [resIn] at hres;rw [hpIn,cond_false] at hres
                exact ih (i+1) (Nat.mul p2i 2) accIn (Nat.add sLo 1) domIn (e :: accL) outL remR' cl' (Nat.div X 2) Z invIn hres s hs_in
              · simp only [pIn,boet] at hpIn
                rcases hpIn with (hp2 | hp3) | hpt
                · exact Or.inr (Or.inl (p2Is hsym invIn.hacc hs_in (invIn.hA e lmcs)
                    (fun x hx=>invIn.hA x (lmco _ hx)) invIn.hO hp2))
                · rw [invIn.hp2i,invIn.hsLo] at hp3
                  rcases p3Is hsym invIn.hik hk16 invIn.hacc hs_in hvr_ok invIn.hdom invIn.hA hp3 with h8 | hlt
                  · exact Or.inr (Or.inr (Or.inl (Or.inl h8)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
                · rw [baet] at hpt
                  have hi1k : i+1=k := eqb hpt.1
                  have ht := hpt.2;rw [invIn.hsLo] at ht
                  rcases pTFs hsym hk16 (hi1k ▸ invIn.hacc) (hi1k ▸ hs_in) ht with hlt | htie
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))
            · have hsi_f : s.testBit i=false := Bool.eq_false_iff.mpr hsi
              have hs_out : ∀ u < i+1,s.testBit u=acc.testBit u := fun u hu=>by
                by_cases hui : u=i
                · subst hui;rw [hsi_f,tblf inv.hacc]
                · exact hs u (by omega)
              set cmOut := match cl' with | c :: _=>c | []=>0
              have hcmOut : ∀ u,cmOut.testBit u=true→ u < k∧u < i+1∧rv M k (2^k) u < 2^(i+1) := fun u hu=>by
                have hcm_eq : cmOut=(mCl (mkVR M k (2^k)) k).getD (i+1) 0 := by
                  have h1 : cmOut=cl'.getD 0 0 := by cases cl' <;> rfl
                  rw [h1,invOut.hcl];simp [List.getD,List.getElem?_drop]
                rw [hcm_eq] at hu;exact mClg (mkVR M k (2^k)) hvr_ok (by omega) hu
              cases hpOut : (Nat.blt e.d sLo||!Nat.beq (Nat.land cmOut (Nat.xor (2^k - 1) dom)) 0 ||
                  p2O acc e accL||(Nat.beq (Nat.add i 1) k&&pTF (mkVR M k (2^k)) (2^k - 1) acc sLo))
              · dsimp only at h;rw [hpOut,cond_false] at h
                exact ih (i+1) (Nat.mul p2i 2) acc sLo dom accL (e :: outL) remR' cl' Z Y invOut h s hs_out
              · simp only [boet] at hpOut
                rcases hpOut with ((hdeg | hp1) | hp2) | hpt
                · have hlt : e.d < sLo := nbLt.mp hdeg;rw [he_eq,inv.hsLo] at hlt;dsimp only at hlt
                  have h0 := eD0g (M := M) invOut.hik hk16 invOut.hacc hs_out
                  have heq := eDsf hsym hk16 ⟨i,hi_lt⟩ hsi_f;dsimp only at heq
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i,hi_lt⟩,by omega⟩)))
                · exact Or.inl (prune1_cm_sound hsym hs_out invOut.hdom hcmOut hp1)
                · exact Or.inr (Or.inl (p2Os hsym invOut.hacc hs_out (invOut.hO e lmcs) invOut.hA hp2))
                · rw [baet] at hpt
                  have hi1k : i+1=k := eqb hpt.1
                  have ht := hpt.2;rw [inv.hsLo] at ht
                  rcases pTFs hsym hk16 (hi1k ▸ invOut.hacc) (hi1k ▸ hs_out) ht with hlt | htie
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))
    · rw [hb,cond_true,inv.hp2i] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dEmbs hsym hk16 inv.hacc hs h))))))
def iSpl (d t : ℕ) (vr : List VRec) (cl : List ℕ) :
    ℕ × ℕ × List VRec × List VRec × List VRec × List ℕ :=
  Nat.rec (0,0,[],[],vr,cl) (fun _ st =>
    match st with
    | (sLo,dom,accL,outL,remR,cl) =>
      match remR with
      | []=>(sLo,dom,accL,outL,[],cl)
      | e :: remR' =>
        let cl' := match cl with | _ :: tl=>tl | []=>[]
        cond (Nat.beq (Nat.land t e.b) 0)
          (sLo,dom,accL,e :: outL,remR',cl')
          (Nat.add sLo 1,Nat.lor dom (Nat.lor e.b e.r),e :: accL,outL,remR',cl')) d
lemma iSpli {k M : ℕ} (hsym : sOK k M=true) (hk16 : k≤ 16) :
    ∀ d t,d≤ k →
      match iSpl d t (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) with
      | (sLo,dom,accL,outL,remR,cl) =>
        DfsInv k M d (2^d) (t%2^d) sLo dom accL outL remR cl := by
  have ⟨hvr_len,_,_⟩ := mVRs M k
  intro d t;induction d with
  | zero =>
    intro _
    refine ⟨Nat.zero_le _,rfl,nml t (n2p 0),?_,?_,fun _ h=>absurd h List.not_mem_nil,fun _ h=>absurd h List.not_mem_nil,by simp,by simp⟩
    · rw [Nat.pow_zero,Nat.mod_one];rfl
    · intro v _;simp [Nat.mod_one]
  | succ d ih =>
    intro hdk;have inv := ih (by omega)
    have hstep : iSpl (d+1) t (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) =
      match iSpl d t (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) with
      | (sLo,dom,accL,outL,remR,cl) =>
        match remR with
        | []=>(sLo,dom,accL,outL,[],cl)
        | e :: remR' =>
          let cl' := match cl with | _ :: tl=>tl | []=>[]
          cond (Nat.beq (Nat.land t e.b) 0)
            (sLo,dom,accL,e :: outL,remR',cl')
            (Nat.add sLo 1,Nat.lor dom (Nat.lor e.b e.r),e :: accL,outL,remR',cl') := rfl
    rw [hstep]
    rcases hst : iSpl d t (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) with
      ⟨sLo,dom,accL,outL,remR,cl⟩
    rw [hst] at inv
    cases hrem : remR with
    | nil =>
      have : ((mkVR M k (2^k)).drop d).length=0 := by rw [← inv.hrem,hrem];rfl
      rw [List.length_drop,hvr_len] at this;omega
    | cons e remR' =>
      rw [hrem] at inv
      have ⟨_,he_eq,_,_,_⟩ := dfsInv_head inv
      dsimp only
      have hcl_tail : ∀ l : List ℕ,(match l with | _ :: tl=>tl | []=>[])=l.tail := fun l=>by cases l <;> rfl
      cases hbit : Nat.beq (Nat.land t e.b) 0
      · rw [cond_false];dsimp only;rw [hcl_tail cl]
        have hne : Nat.land t e.b≠0 := fun h0=>by rw [h0] at hbit;exact bnc hbit
        have htd : t.testBit d=true := by
          obtain ⟨w,hw⟩ := etbnz hne
          change (t&&&e.b).testBit w=true at hw;rw [he_eq] at hw;dsimp only at hw
          rw [tba,tb2,baet,dete] at hw;rw [hw.2];exact hw.1
        have hmod : t%2^(d+1)=Nat.lor (t%2^d) (2^d) := by
          apply netb;intro u
          change (t%2^(d+1)).testBit u=((t%2^d)|||2^d).testBit u
          rw [tbM2,tbo,tbM2,tb2]
          by_cases hud : u < d
          · simp [hud,show u < d+1 by omega,show d≠u by omega]
          · by_cases hue : u=d
            · subst hue;simp [htd]
            · simp [hud,show ¬ u < d+1 by omega,show d≠u by omega]
        have hstIn := dfsInv_stepIn hsym hk16 inv
        rw [show Nat.mul (2^d) 2=2^(d+1) by rw [nmul,Nat.pow_succ]] at hstIn
        rw [show e.b=2^d by rw [he_eq],hmod];exact hstIn
      · rw [cond_true];dsimp only;rw [hcl_tail cl]
        have h0 := eqb hbit
        have htd : t.testBit d=false := by
          have hb : (t&&&e.b).testBit d=false := by change (Nat.land t e.b).testBit d=false;rw [h0];simp
          rw [he_eq] at hb;dsimp only at hb;rw [tba,tb2] at hb;simpa using hb
        have hmod : t%2^(d+1)=t%2^d := by
          apply netb;intro u;rw [tbM2,tbM2]
          by_cases hud : u < d
          · simp [hud,show u < d+1 by omega]
          · by_cases hue : u=d
            · subst hue;simp [htd]
            · simp [hud,show ¬ u < d+1 by omega]
        have hstOut := dfsInv_stepOut inv
        rw [show Nat.mul (2^d) 2=2^(d+1) by rw [nmul,Nat.pow_succ]] at hstOut
        rw [hmod];exact hstOut
lemma indep8_of_set {k M s : ℕ} (S : Finset (Fin (k+1))) (hcard : 8≤ S.card)
    (hind : ∀ x ∈ S,∀ y ∈ S,x≠y→ ¬ EP k M s x y) :
    ∃ g : Fin 8 ↪ Fin (k+1),∀ x y,x≠y→ ¬ EP k M s (g x) (g y) := by
  obtain ⟨U,hUsub,hUcard⟩ := exists_subset_card_eq hcard
  have eU : Fin 8 ≃ U := Fintype.equivOfCardEq (by simp [hUcard])
  refine ⟨eU.toEmbedding.trans (Function.Embedding.subtype _),fun x y hxy=>?_⟩
  exact hind _ (hUsub (eU x).property) _ (hUsub (eU y).property) (fun h=>hxy (eU.injective (Subtype.ext h)))
lemma Good_of_iso {A : ℕ→ List ℕ} {k M s t : ℕ} (σ : Fin k ≃ Fin k)
    (hauto : ∀ u v : Fin k,eM k M u.val v.val↔eM k M (σ u).val (σ v).val)
    (hmask : ∀ u : Fin k,s.testBit u.val=t.testBit (σ u).val)
    (hg : Good A k M t) : Good A k M s := by
  classical
  let τ : Fin (k+1) ≃ Fin (k+1) := (finSuccEquiv k).trans (σ.optionCongr.trans (finSuccEquiv k).symm)
  have hτ0 : τ 0=0 := (finSuccEquiv k).injective (by simp [τ])
  have hτs : ∀ u : Fin k,τ u.succ=(σ u).succ := fun u=>(finSuccEquiv k).injective (by simp [τ])
  have hEP : ∀ x y : Fin (k+1),EP k M s x y↔EP k M t (τ x) (τ y) := fun x y=>by
    revert y
    refine Fin.cases (fun y=>Fin.cases (by simp [hτ0,EP]) (fun j=>by simp [hτ0,hτs,EP,hmask]) y)
      (fun i y=>Fin.cases (by simp [hτ0,hτs,EP,hmask])
        (fun j=>by simpa only [hτs,EP,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,hmask] using and_congr (hauto i j) Iff.rfl) y) x
  have hdeg : ∀ x,eD k M s x=eD k M t (τ x) := fun x=>by
    unfold eD;refine card_bij (fun y _=>τ y)
      (fun y hy=>fmFl.mpr ⟨fmUv _,(hEP x y).mp (fmFl.mp hy).2⟩)
      (fun _ _ _ _ h=>τ.injective h)
      (fun z hz=>⟨τ.symm z,fmFl.mpr ⟨fmUv _,(hEP x (τ.symm z)).mpr (by simpa using (fmFl.mp hz).2)⟩,τ.apply_symm_apply z⟩)
  have hsum : ∀ x,eNS k M s x=eNS k M t (τ x) := fun x=>by
    unfold eNS;refine sum_bij (fun y _=>τ y)
      (fun y hy=>fmFl.mpr ⟨fmUv _,(hEP x y).mp (fmFl.mp hy).2⟩)
      (fun _ _ _ _ h=>τ.injective h)
      (fun z hz=>⟨τ.symm z,fmFl.mpr ⟨fmUv _,(hEP x (τ.symm z)).mpr (by simpa using (fmFl.mp hz).2)⟩,τ.apply_symm_apply z⟩)
      (fun y _=>hdeg y)
  rcases hg with ⟨v,hv1,hv2⟩ | ⟨x,y,hne,hmiss,hcn⟩ | (h8 | ⟨g,hg8⟩) | ⟨u,hlt⟩ | ⟨u,heq,hslt⟩ | ⟨g,hgt⟩ | ⟨b,hb,f,hf⟩
  · refine Or.inl ⟨σ.symm v,by rwa [hmask,σ.apply_symm_apply],fun u hu he=>?_⟩
    have h1 := (hauto u (σ.symm v)).mp he;rw [σ.apply_symm_apply] at h1
    exact hv2 (σ u) (by rwa [← hmask]) h1
  · exact Or.inr (Or.inl ⟨τ.symm x,τ.symm y,τ.symm.injective.ne hne,
      fun h=>hmiss (by simpa using (hEP _ _).mp h),
      fun z ⟨h1,h2⟩=>hcn (τ z) ⟨by simpa using (hEP _ _).mp h1,by simpa using (hEP _ _).mp h2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl (Or.inl (by rwa [hdeg 0,hτ0]))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨g.trans τ.symm.toEmbedding,
      fun a b hab h=>hg8 a b hab (by simpa using (hEP _ _).mp h)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm u,by rw [hdeg,hdeg,hτ0,hτs,σ.apply_symm_apply];exact hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm u,
      by rw [hdeg,hdeg,hτ0,hτs,σ.apply_symm_apply];exact heq,
      by rw [hsum,hsum,hτ0,hτs,σ.apply_symm_apply];exact hslt⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g.trans τ.symm.toEmbedding,
      fun a b hab h=>hgt a b hab (by simpa using (hEP _ _).mp h)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b,hb,τ.trans f,
      fun x y=>(hEP x y).trans (hf (τ x) (τ y))⟩)))))
lemma equiv_of_bipartite_counts {k : ℕ} (A B S T : Finset (Fin k))
    (hABu : A ∪ B=univ) (hABd : Disjoint A B)
    (hAS : (A ∩ S).card=(A ∩ T).card) (hBS : (B ∩ S).card=(B ∩ T).card) :
    ∃ σ : Fin k ≃ Fin k,(∀ x,x ∈ A↔σ x ∈ A)∧(∀ x,x ∈ S↔σ x ∈ T) := by
  classical
  have hBiff : ∀ x : Fin k,x ∈ B↔x ∉ A := fun x =>
    ⟨fun hB hA=>Finset.disjoint_left.mp hABd hA hB,
     fun hnA=>(mem_union.mp (hABu.symm ▸ fmUv x)).resolve_left hnA⟩
  have hAsd : (A \ S).card=(A \ T).card := by
    have h1 := card_sdiff_add_card_inter A S;have h2 := card_sdiff_add_card_inter A T;omega
  have hBsd : (B \ S).card=(B \ T).card := by
    have h1 := card_sdiff_add_card_inter B S;have h2 := card_sdiff_add_card_inter B T;omega
  let e1 : {x // x ∈ A ∩ S} ≃ {x // x ∈ A ∩ T} := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe];exact hAS)
  let e2 : {x // x ∈ A \ S} ≃ {x // x ∈ A \ T} := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe];exact hAsd)
  let e3 : {x // x ∈ B ∩ S} ≃ {x // x ∈ B ∩ T} := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe];exact hBS)
  let e4 : {x // x ∈ B \ S} ≃ {x // x ∈ B \ T} := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe];exact hBsd)
  let f : Fin k→ Fin k := fun x =>
    if hA : x ∈ A then
      if hS : x ∈ S then (e1 ⟨x,mem_inter.mpr ⟨hA,hS⟩⟩).1 else (e2 ⟨x,mem_sdiff.mpr ⟨hA,hS⟩⟩).1
    else
      if hS : x ∈ S then (e3 ⟨x,mem_inter.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).1 else (e4 ⟨x,mem_sdiff.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).1
  let g : Fin k→ Fin k := fun y =>
    if hA : y ∈ A then
      if hT : y ∈ T then (e1.symm ⟨y,mem_inter.mpr ⟨hA,hT⟩⟩).1 else (e2.symm ⟨y,mem_sdiff.mpr ⟨hA,hT⟩⟩).1
    else
      if hT : y ∈ T then (e3.symm ⟨y,mem_inter.mpr ⟨(hBiff y).mpr hA,hT⟩⟩).1 else (e4.symm ⟨y,mem_sdiff.mpr ⟨(hBiff y).mpr hA,hT⟩⟩).1
  have hfg : ∀ x,g (f x)=x := fun x=>by
    by_cases hA : x ∈ A <;> by_cases hS : x ∈ S
    · have hp := (e1 ⟨x,mem_inter.mpr ⟨hA,hS⟩⟩).2;rw [mem_inter] at hp
      simp only [f,g,dif_pos hA,dif_pos hS,dif_pos hp.1,dif_pos hp.2,Subtype.coe_eta,e1.symm_apply_apply]
    · have hp := (e2 ⟨x,mem_sdiff.mpr ⟨hA,hS⟩⟩).2;rw [mem_sdiff] at hp
      simp only [f,g,dif_pos hA,dif_neg hS,dif_pos hp.1,dif_neg hp.2,Subtype.coe_eta,e2.symm_apply_apply]
    · have hp := (e3 ⟨x,mem_inter.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).2;rw [mem_inter] at hp
      simp only [f,g,dif_neg hA,dif_pos hS,dif_neg ((hBiff _).mp hp.1),dif_pos hp.2,Subtype.coe_eta,e3.symm_apply_apply]
    · have hp := (e4 ⟨x,mem_sdiff.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).2;rw [mem_sdiff] at hp
      simp only [f,g,dif_neg hA,dif_neg hS,dif_neg ((hBiff _).mp hp.1),dif_neg hp.2,Subtype.coe_eta,e4.symm_apply_apply]
  have hgf : ∀ y,f (g y)=y := fun y=>by
    by_cases hA : y ∈ A <;> by_cases hT : y ∈ T
    · have hp := (e1.symm ⟨y,mem_inter.mpr ⟨hA,hT⟩⟩).2;rw [mem_inter] at hp
      simp only [f,g,dif_pos hA,dif_pos hT,dif_pos hp.1,dif_pos hp.2,Subtype.coe_eta,e1.apply_symm_apply]
    · have hp := (e2.symm ⟨y,mem_sdiff.mpr ⟨hA,hT⟩⟩).2;rw [mem_sdiff] at hp
      simp only [f,g,dif_pos hA,dif_neg hT,dif_pos hp.1,dif_neg hp.2,Subtype.coe_eta,e2.apply_symm_apply]
    · have hp := (e3.symm ⟨y,mem_inter.mpr ⟨(hBiff y).mpr hA,hT⟩⟩).2;rw [mem_inter] at hp
      simp only [f,g,dif_neg hA,dif_pos hT,dif_neg ((hBiff _).mp hp.1),dif_pos hp.2,Subtype.coe_eta,e3.apply_symm_apply]
    · have hp := (e4.symm ⟨y,mem_sdiff.mpr ⟨(hBiff y).mpr hA,hT⟩⟩).2;rw [mem_sdiff] at hp
      simp only [f,g,dif_neg hA,dif_neg hT,dif_neg ((hBiff _).mp hp.1),dif_neg hp.2,Subtype.coe_eta,e4.apply_symm_apply]
  refine ⟨⟨f,g,hfg,hgf⟩,fun x=>?_,fun x=>?_⟩
  · by_cases hA : x ∈ A <;> by_cases hS : x ∈ S
    · have hp := (e1 ⟨x,mem_inter.mpr ⟨hA,hS⟩⟩).2;rw [mem_inter] at hp;simp [f,hA,hS,hp.1]
    · have hp := (e2 ⟨x,mem_sdiff.mpr ⟨hA,hS⟩⟩).2;rw [mem_sdiff] at hp;simp [f,hA,hS,hp.1]
    · have hp := (e3 ⟨x,mem_inter.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).2;rw [mem_inter] at hp;simp [f,hA,hS,(hBiff _).mp hp.1]
    · have hp := (e4 ⟨x,mem_sdiff.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).2;rw [mem_sdiff] at hp;simp [f,hA,hS,(hBiff _).mp hp.1]
  · by_cases hA : x ∈ A <;> by_cases hS : x ∈ S
    · have hp := (e1 ⟨x,mem_inter.mpr ⟨hA,hS⟩⟩).2;rw [mem_inter] at hp;simp [f,hA,hS,hp.2]
    · have hp := (e2 ⟨x,mem_sdiff.mpr ⟨hA,hS⟩⟩).2;rw [mem_sdiff] at hp;simp [f,hA,hS,hp.2]
    · have hp := (e3 ⟨x,mem_inter.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).2;rw [mem_inter] at hp;simp [f,hA,hS,hp.2]
    · have hp := (e4 ⟨x,mem_sdiff.mpr ⟨(hBiff x).mpr hA,hS⟩⟩).2;rw [mem_sdiff] at hp;simp [f,hA,hS,hp.2]
def pM (mask : ℕ) : List VRec→ List ℕ
  | []=>[0]
  | e :: es =>
    cond (Nat.beq (Nat.land mask e.b) 0)
      (pM mask es)
      (0 :: (pM mask es).map (Nat.lor e.b))
lemma pMs {k M : ℕ} (mask : ℕ) :
    ∀ (vr : List VRec),(∀ e ∈ vr,vrOK k M e)→ (vr.map VRec.v).Nodup →
    ∀ p≤ (vr.filter (fun e=>mask.testBit e.v)).length,
    ∃ m ∈ pM mask vr,m < 2^k ∧
      (∀ u : Fin k,m.testBit u.val=true→ mask.testBit u.val=true∧u.val ∈ vr.map VRec.v) ∧
      (univ.filter (fun u : Fin k=>m.testBit u.val=true)).card=p := by
  intro vr;induction vr with
  | nil =>
    intro _ _ p hp;simp at hp;subst hp
    exact ⟨0,lmcs,n2p k,fun _ h=>by simp at h,by simp⟩
  | cons e es ih =>
    intro hvr hnd p hp
    have he := hvr e lmcs
    have hes := fun x hx=>hvr x (lmco _ hx)
    rw [List.map_cons,List.nodup_cons] at hnd
    have hbit : Nat.beq (Nat.land mask e.b) 0=!mask.testBit e.v := by
      cases hm : mask.testBit e.v
      · have h0 : Nat.land mask e.b=0 := by
          apply netb;intro u;rw [nland,tba,he.2.2.2,tb2,Nat.zero_testBit]
          by_cases hu : e.v=u
          · subst hu;simp [hm]
          · simp [hu]
        rw [h0];rfl
      · have hne : Nat.land mask e.b≠0 := fun h0=>by
          have hb : (mask&&&e.b).testBit e.v=false := by rw [← nland,h0];simp
          rw [tba,he.2.2.2,tb2,hm] at hb;simp at hb
        cases hb : Nat.beq (Nat.land mask e.b) 0
        · rfl
        · exact (hne (eqb hb)).elim
    unfold pM;rw [hbit]
    cases hm : mask.testBit e.v
    · simp only [Bool.not_false,cond_true]
      rw [List.filter_cons,hm] at hp
      obtain ⟨m,hmem,hlt,hsub,hcard⟩ := ih hes hnd.2 p hp
      exact ⟨m,hmem,hlt,fun u hu=>⟨(hsub u hu).1,lmco _ (hsub u hu).2⟩,hcard⟩
    · simp only [Bool.not_true,cond_false]
      rw [List.filter_cons] at hp;simp [hm] at hp
      cases p with
      | zero=>exact ⟨0,lmcs,n2p k,fun _ h=>by simp at h,by simp⟩
      | succ p' =>
        obtain ⟨m',hmem',hlt',hsub',hcard'⟩ := ih hes hnd.2 p' (by omega)
        refine ⟨Nat.lor e.b m',lmco _ (List.mem_map.mpr ⟨m',hmem',rfl⟩),?_,?_,?_⟩
        · rw [nlor,he.2.2.2];exact nol (npl (by norm_num) he.1) hlt'
        · intro u hu;rw [nlor,tbo,boet,he.2.2.2,tb2,dete] at hu
          rcases hu with heq | hm'
          · rw [← heq];exact ⟨hm,lmcs⟩
          · exact ⟨(hsub' u hm').1,lmco _ (hsub' u hm').2⟩
        · have hnot : ⟨e.v,he.1⟩ ∉ univ.filter (fun u : Fin k=>m'.testBit u.val=true) := by
            simp only [fmFl,fmUv,true_and];intro h1;exact hnd.1 (hsub' ⟨e.v,he.1⟩ h1).2
          have heq : univ.filter (fun u : Fin k=>(Nat.lor e.b m').testBit u.val=true) =
              insert ⟨e.v,he.1⟩ (univ.filter (fun u : Fin k=>m'.testBit u.val=true)) := by
            ext u;simp only [fmFl,fmUv,true_and,mem_insert,nlor,tbo,boet,
              he.2.2.2,tb2,dete,Fin.ext_iff];exact or_congr eq_comm Iff.rfl
          rw [heq,card_insert_of_notMem hnot,hcard']
def cB1 (k allK allN : ℕ) (lowD : List ℕ) (vr : List VRec) (cl0 : List ℕ)
    (nxtP : List QRec) (r0 r1 t X : ℕ) : Option ℕ :=
  match iSpl k t vr cl0 with
  | (sLo,dom,accL,outL,_,cl) =>
    lN sLo fun sLo=>lN dom fun dom =>
    let cm := match cl with | c :: _=>c | []=>0
    cond (p2F t accL outL||!Nat.beq (Nat.land cm (Nat.xor allK dom)) 0 ||
          p3I allK (Nat.add allK 1) sLo t dom lowD accL||pTF vr allK t sLo ||
          (Nat.beq (Nat.land t r1) 0&&Nat.ble 7 (p16 r1)) ||
          (Nat.beq (Nat.land t r0) 0&&Nat.ble 7 (p16 r0)))
      (some X)
      (dIso k allK allN vr t sLo nxtP X)
def cBI (k allK allN : ℕ) (lowD : List ℕ) (vr : List VRec) (cl0 : List ℕ)
    (nxtP : List QRec) (r0 r1 ma : ℕ) : List ℕ→ ℕ→ Option ℕ :=
  List.rec (fun X=>some X) (fun mb _ rec X =>
    match cB1 k allK allN lowD vr cl0 nxtP r0 r1 (Nat.lor ma mb) X with
    | none=>none
    | some X'=>rec X')
def cBO (k allK allN : ℕ) (lowD : List ℕ) (vr : List VRec) (cl0 : List ℕ)
    (nxtP : List QRec) (r0 r1 : ℕ) (pB : List ℕ) : List ℕ→ ℕ→ Option ℕ :=
  List.rec (fun X=>some X) (fun ma _ rec X =>
    match cBI k allK allN lowD vr cl0 nxtP r0 r1 ma pB X with
    | none=>none
    | some X'=>rec X')
def cB (k allK allN : ℕ) (R lowD : List ℕ) (vr : List VRec) (cl0 : List ℕ)
    (nxtP : List QRec) (X0 : ℕ) : Bool :=
  lN (getL R 0) fun r0 =>
  lN (Nat.xor allK r0) fun r1 =>
  !Nat.beq r0 0&&!Nat.beq r1 0 &&
  allL (fun e=>Nat.beq e.r (cond (Nat.beq (Nat.land r0 e.b) 0) r0 r1)) vr &&
  (Nat.ble 8 (p16 r0)||Nat.ble 8 (p16 r1) ||
    (cBO k allK allN lowD vr cl0 nxtP r0 r1 (pM r0 vr) (pM r1 vr) X0).isSome)
lemma cBIm {k allK allN : ℕ} {lowD : List ℕ} {vr : List VRec} {cl0 : List ℕ}
    {nxtP : List QRec} {r0 r1 ma : ℕ} :
    ∀ (pB : List ℕ) (X Y : ℕ),
      cBI k allK allN lowD vr cl0 nxtP r0 r1 ma pB X=some Y →
      ∀ mb ∈ pB,∃ X1 X2,cB1 k allK allN lowD vr cl0 nxtP r0 r1 (Nat.lor ma mb) X1=some X2 := by
  intro pB;induction pB with
  | nil=>intro _ _ _ _ h;exact absurd h List.not_mem_nil
  | cons mb mbs ih =>
    intro X Y h x hx
    change (match cB1 k allK allN lowD vr cl0 nxtP r0 r1 (Nat.lor ma mb) X with
      | none=>none | some X'=>cBI k allK allN lowD vr cl0 nxtP r0 r1 ma mbs X')=some Y at h
    cases h1 : cB1 k allK allN lowD vr cl0 nxtP r0 r1 (Nat.lor ma mb) X with
    | none=>rw [h1] at h;cases h
    | some X' =>
      rw [h1] at h
      rcases lmc.mp hx with rfl | hx
      · exact ⟨X,X',h1⟩
      · exact ih X' Y h x hx
lemma cBOm {k allK allN : ℕ} {lowD : List ℕ} {vr : List VRec} {cl0 : List ℕ}
    {nxtP : List QRec} {r0 r1 : ℕ} {pB : List ℕ} :
    ∀ (pA : List ℕ) (X Y : ℕ),
      cBO k allK allN lowD vr cl0 nxtP r0 r1 pB pA X=some Y →
      ∀ ma ∈ pA,∀ mb ∈ pB,∃ X1 X2,cB1 k allK allN lowD vr cl0 nxtP r0 r1 (Nat.lor ma mb) X1=some X2 := by
  intro pA;induction pA with
  | nil=>intro _ _ _ _ h;exact absurd h List.not_mem_nil
  | cons ma mas ih =>
    intro X Y h x hx y hy
    change (match cBI k allK allN lowD vr cl0 nxtP r0 r1 ma pB X with
      | none=>none | some X'=>cBO k allK allN lowD vr cl0 nxtP r0 r1 pB mas X')=some Y at h
    cases h1 : cBI k allK allN lowD vr cl0 nxtP r0 r1 ma pB X with
    | none=>rw [h1] at h;cases h
    | some X' =>
      rw [h1] at h
      rcases lmc.mp hx with rfl | hx
      · exact cBIm pB X X' h1 y hy
      · exact ih X' Y h x hx y hy
lemma indep8_part {k M s mask : ℕ} (hk16 : k≤ 16) (hmlt : mask < 2^k)
    (hnoedge : ∀ u v : Fin k,mask.testBit u.val=true→ mask.testBit v.val=true→ ¬ eM k M u.val v.val)
    (h8 : 8≤ p16 mask) :
    ∃ g : Fin 8 ↪ Fin (k+1),∀ x y,x≠y→ ¬ EP k M s (g x) (g y) := by
  let S : Finset (Fin (k+1)) := (univ.filter (fun u : Fin k=>mask.testBit u.val=true)).map (Fin.succEmb k)
  refine indep8_of_set S ?_ ?_
  · rw [card_map,← p16cf hk16 mask hmlt];exact h8
  · intro x hx y hy _;rw [mem_map] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx;obtain ⟨v,hv,rfl⟩ := hy
    rw [fmFl] at hu hv
    intro hEP;unfold EP at hEP;simp only [Fin.succEmb,Function.Embedding.coeFn_mk,Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at hEP
    exact hnoedge u v hu.2 hv.2 hEP.1
lemma indep8_part_zero {k M s mask : ℕ} (hk16 : k≤ 16) (hmlt : mask < 2^k)
    (hnoedge : ∀ u v : Fin k,mask.testBit u.val=true→ mask.testBit v.val=true→ ¬ eM k M u.val v.val)
    (hdisj : Nat.land s mask=0) (h7 : 7≤ p16 mask) :
    ∃ g : Fin 8 ↪ Fin (k+1),∀ x y,x≠y→ ¬ EP k M s (g x) (g y) := by
  let S0 : Finset (Fin (k+1)) := (univ.filter (fun u : Fin k=>mask.testBit u.val=true)).map (Fin.succEmb k)
  have h0not : (0 : Fin (k+1)) ∉ S0 := by simp [S0]
  refine indep8_of_set (insert 0 S0) ?_ ?_
  · rw [card_insert_of_notMem h0not,card_map,← p16cf hk16 mask hmlt];omega
  · have hsf : ∀ u : Fin k,mask.testBit u.val=true→ s.testBit u.val=false := fun u hu=>by
      have hb : (s&&&mask).testBit u.val=false := by rw [← nland,hdisj];simp
      rw [tba,hu,Bool.and_true] at hb;exact hb
    intro x hx y hy hne;rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hne rfl).elim
    · rw [mem_map] at hy;obtain ⟨v,hv,rfl⟩ := hy;rw [fmFl] at hv
      intro hEP;unfold EP at hEP;simp only [Fin.val_zero,↓reduceIte,Fin.succEmb,Function.Embedding.coeFn_mk,
        Fin.val_succ,Nat.add_sub_cancel] at hEP
      rw [hsf v hv.2] at hEP;exact bnc hEP.2
    · rw [mem_map] at hx;obtain ⟨u,hu,rfl⟩ := hx;rw [fmFl] at hu
      intro hEP;unfold EP at hEP;simp only [Fin.succEmb,Function.Embedding.coeFn_mk,Fin.val_succ,
        Nat.add_one_ne_zero,↓reduceIte,Fin.val_zero,Nat.add_sub_cancel] at hEP
      rw [hsf u hu.2] at hEP;exact bnc hEP
    · rw [mem_map] at hx hy;obtain ⟨u,hu,rfl⟩ := hx;obtain ⟨v,hv,rfl⟩ := hy
      rw [fmFl] at hu hv
      intro hEP;unfold EP at hEP;simp only [Fin.succEmb,Function.Embedding.coeFn_mk,Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at hEP
      exact hnoedge u v hu.2 hv.2 hEP.1
lemma cB1s {k M r0 r1 t X1 X2 : ℕ} {nxt : List ℕ} {A : ℕ→ List ℕ}
    (hsym : sOK k M=true) (hnxt_sym : ∀ q ∈ nxt,sOK (k+1) q=true) (hk16 : k≤ 16)
    (hAnxt : A (k+1)=nxt) (ht_lt : t < 2^k) (hr0_lt : r0 < 2^k) (hr1_lt : r1 < 2^k)
    (hno0 : ∀ u v : Fin k,r0.testBit u.val=true→ r0.testBit v.val=true→ ¬ eM k M u.val v.val)
    (hno1 : ∀ u v : Fin k,r1.testBit u.val=true→ r1.testBit v.val=true→ ¬ eM k M u.val v.val)
    (h : cB1 k (2^k - 1) (2^(k+1) - 1) (mLD (mkVR M k (2^k))) (mkVR M k (2^k))
      (mCl (mkVR M k (2^k)) k) (preNxt (k+1) (2^(k+1)) nxt) r0 r1 t X1=some X2) :
    Good A k M t := by
  unfold cB1 at h
  have hinv := iSpli hsym hk16 k t le_rfl
  rcases hst : iSpl k t (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) with
    ⟨sLo,dom,accL,outL,remR,cl⟩
  rw [hst] at h hinv;rw [Nat.mod_eq_of_lt ht_lt] at hinv
  simp only [lNe] at h
  have hs_t : ∀ u < k,t.testBit u=t.testBit u := fun _ _=>rfl
  have ⟨_,hvr_ok,_⟩ := mVRs M k
  set cm := match cl with | c0 :: _=>c0 | []=>0
  have hcm : ∀ u,cm.testBit u=true→ u < k∧u < k∧rv M k (2^k) u < 2^k := fun u hu=>by
    have hcm_eq : cm=(mCl (mkVR M k (2^k)) k).getD k 0 := by
      have h1 : cm=cl.getD 0 0 := by cases cl <;> rfl
      rw [h1,hinv.hcl];simp [List.getD,List.getElem?_drop]
    rw [hcm_eq] at hu;exact mClg (mkVR M k (2^k)) hvr_ok le_rfl hu
  have hp2k : Nat.add (2^k - 1) 1=2^k := by have := n2p k;rw [nadd];omega
  cases hpr : (p2F t accL outL||!Nat.beq (Nat.land cm (Nat.xor (2^k - 1) dom)) 0 ||
      p3I (2^k - 1) (Nat.add (2^k - 1) 1) sLo t dom (mLD (mkVR M k (2^k))) accL ||
      pTF (mkVR M k (2^k)) (2^k - 1) t sLo ||
      (Nat.beq (Nat.land t r1) 0&&Nat.ble 7 (p16 r1)) ||
      (Nat.beq (Nat.land t r0) 0&&Nat.ble 7 (p16 r0)))
  · rw [hpr,cond_false,hinv.hsLo] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dIsos hsym hnxt_sym hAnxt hs_t h))))))
  · simp only [boet] at hpr
    rcases hpr with ((((hp2 | hp1) | hp3) | hpt) | hi1) | hi0
    · exact Or.inr (Or.inl (p2Fs hsym ht_lt hs_t hinv.hA hinv.hO hp2))
    · exact Or.inl (prune1_cm_sound hsym hs_t hinv.hdom hcm hp1)
    · rw [hp2k,hinv.hsLo] at hp3
      rcases p3Is hsym le_rfl hk16 ht_lt hs_t hvr_ok hinv.hdom hinv.hA hp3 with h8 | hlt
      · exact Or.inr (Or.inr (Or.inl (Or.inl h8)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
    · rw [hinv.hsLo] at hpt
      rcases pTFs hsym hk16 ht_lt hs_t hpt with hlt | htie
      · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))
    · rw [baet] at hi1
      exact Or.inr (Or.inr (Or.inl (Or.inr (indep8_part_zero hk16 hr1_lt hno1 (eqb hi1.1) (nlb hi1.2)))))
    · rw [baet] at hi0
      exact Or.inr (Or.inr (Or.inl (Or.inr (indep8_part_zero hk16 hr0_lt hno0 (eqb hi0.1) (nlb hi0.2)))))
lemma cBs {k M X0 : ℕ} {nxt : List ℕ} {A : ℕ→ List ℕ}
    (hsym : sOK k M=true) (hnxt_sym : ∀ q ∈ nxt,sOK (k+1) q=true) (hk16 : k≤ 16)
    (hAnxt : A (k+1)=nxt)
    (h : cB k (2^k - 1) (2^(k+1) - 1) (mRL M k (2^k)) (mLD (mkVR M k (2^k)))
      (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) (preNxt (k+1) (2^(k+1)) nxt) X0=true)
    (s : Fin (2^k)) : Good A k M s.val := by
  unfold cB at h;simp only [lNe,baet] at h
  obtain ⟨⟨⟨hr0_ne,hr1_ne⟩,hall⟩,hrest⟩ := h
  let vr := mkVR M k (2^k)
  set r0 := getL (mRL M k (2^k)) 0
  set r1 := Nat.xor (2^k - 1) r0
  have hvr_len : vr.length=k := (mVRs M k).1
  have hvr_ok : ∀ e ∈ vr,vrOK k M e := (mVRs M k).2.1
  have hvr_get : ∀ j < k,vr.getD j ⟨0,0,0,0⟩ =
      ⟨j,rv M k (2^k) j,p16 (rv M k (2^k) j),2^j⟩ := (mVRs M k).2.2
  have hk_pos : 0 < k := by
    by_contra h0;have hk0 : k=0 := by omega
    subst hk0;simp [r0,mRL,mRLA,getL] at hr0_ne
  have hr0_lt : r0 < 2^k := by
    dsimp only [r0];rw [getL_mkRowList M k hk_pos];exact nml _ (n2p k)
  have hr1_lt : r1 < 2^k := by
    rw [show r1=(2^k - 1)^^^r0 from rfl];exact Nat.xor_lt_two_pow (by have := n2p k;omega) hr0_lt
  have hr1_tb : ∀ u : Fin k,r1.testBit u.val=!r0.testBit u.val := fun u=>by
    change ((2^k - 1)^^^r0).testBit u.val=_;rw [tbx,tb2s,det u.isLt]
    cases r0.testBit u.val <;> rfl
  have hall' := (allL_iff _ _).mp hall
  have hrow_eq : ∀ u : Fin k,rv M k (2^k) u.val=if r0.testBit u.val=false then r0 else r1 := fun u=>by
    have hmem : vr.getD u.val ⟨0,0,0,0⟩ ∈ vr := by
      simp only [List.getD,lgEl (by omega : u.val < vr.length),ogs];exact List.getElem_mem _
    have he := hall' _ hmem;rw [hvr_get u.val u.isLt] at he;dsimp only at he
    have hbit : Nat.beq (Nat.land r0 (2^u.val)) 0=!r0.testBit u.val := by
      cases hm : r0.testBit u.val
      · have h0 : Nat.land r0 (2^u.val)=0 := by
          apply netb;intro w;rw [nland,tba,tb2,Nat.zero_testBit]
          by_cases hw : u.val=w
          · subst hw;simp [hm]
          · simp [hw]
        rw [h0];rfl
      · have hne : Nat.land r0 (2^u.val)≠0 := fun h0=>by
          have hb : (r0&&&2^u.val).testBit u.val=false := by rw [← nland,h0];simp
          rw [tba,tb2,hm] at hb;simp at hb
        cases hb : Nat.beq (Nat.land r0 (2^u.val)) 0
        · rfl
        · exact (hne (eqb hb)).elim
    rw [hbit] at he
    cases hm : r0.testBit u.val
    · rw [hm] at he;simp only [Bool.not_false,cond_true] at he;simp [eqb he]
    · rw [hm] at he;simp only [Bool.not_true,cond_false] at he;simp [eqb he]
  have hedge_bip : ∀ u v : Fin k,eM k M u.val v.val↔r0.testBit u.val≠r0.testBit v.val := fun u v=>by
    rw [← rvtbi hsym u.isLt,hrow_eq u]
    cases hu : r0.testBit u.val <;> cases hv : r0.testBit v.val <;> simp [hr1_tb v,hv]
  have hno0 : ∀ u v : Fin k,r0.testBit u.val=true→ r0.testBit v.val=true→ ¬ eM k M u.val v.val :=
    fun u v hu hv he=>((hedge_bip u v).mp he) (by rw [hu,hv])
  have hno1 : ∀ u v : Fin k,r1.testBit u.val=true→ r1.testBit v.val=true→ ¬ eM k M u.val v.val :=
    fun u v hu hv he=>by
      rw [hr1_tb u,Bool.not_eq_true'] at hu;rw [hr1_tb v,Bool.not_eq_true'] at hv
      exact ((hedge_bip u v).mp he) (by rw [hu,hv])
  rw [boet,boet] at hrest
  rcases hrest with (h80 | h81) | hout
  · exact Or.inr (Or.inr (Or.inl (Or.inr (indep8_part hk16 hr0_lt hno0 (nlb h80)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (indep8_part hk16 hr1_lt hno1 (nlb h81)))))
  · obtain ⟨Y,hY⟩ := Option.isSome_iff_exists.mp hout
    have hmap : vr.map VRec.v=List.range k := List.ext_getElem (by simp [hvr_len]) (fun j hj1 hj2=>by
      have hjk : j < k := by simpa using hj2
      have h1 := hvr_get j hjk
      simp only [List.getD,lgEl (by omega : j < vr.length),ogs] at h1
      simp [h1])
    have hnd : (vr.map VRec.v).Nodup := hmap ▸ List.nodup_range
    have hflen : ∀ mask : ℕ,(vr.filter (fun e=>mask.testBit e.v)).length =
        (univ.filter (fun u : Fin k=>mask.testBit u.val=true)).card := fun mask=>by
      have h1 : (vr.filter (fun e=>mask.testBit e.v)).length=((List.range k).filter (fun i=>mask.testBit i)).length := by
        rw [← hmap,List.filter_map,List.length_map];rfl
      rw [h1]
      have h2 : ((List.range k).filter (fun i=>mask.testBit i)).length =
          ((range k).filter (fun i=>mask.testBit i=true)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        congr 1;ext i;simp
      rw [h2]
      refine card_bij (fun i hi=>⟨i,mem_range.mp (fmFl.mp hi).1⟩)
        (fun i hi=>fmFl.mpr ⟨fmUv _,(fmFl.mp hi).2⟩)
        (fun _ _ _ _ h=>congrArg Fin.val h)
        (fun u hu=>⟨u.val,fmFl.mpr ⟨mem_range.mpr u.isLt,(fmFl.mp hu).2⟩,Fin.ext rfl⟩)
    let Af : Finset (Fin k) := univ.filter (fun u : Fin k=>r1.testBit u.val=true)
    let Bf : Finset (Fin k) := univ.filter (fun u : Fin k=>r0.testBit u.val=true)
    let Sf : Finset (Fin k) := univ.filter (fun u : Fin k=>s.val.testBit u.val=true)
    have hp_le : (Af ∩ Sf).card≤ (vr.filter (fun e=>r1.testBit e.v)).length := by
      rw [hflen];exact card_le_card inter_subset_left
    have hq_le : (Bf ∩ Sf).card≤ (vr.filter (fun e=>r0.testBit e.v)).length := by
      rw [hflen];exact card_le_card inter_subset_left
    obtain ⟨ma,hma_mem,hma_lt,hma_sub,hma_card⟩ := pMs r1 vr hvr_ok hnd (Af ∩ Sf).card hp_le
    obtain ⟨mb,hmb_mem,hmb_lt,hmb_sub,hmb_card⟩ := pMs r0 vr hvr_ok hnd (Bf ∩ Sf).card hq_le
    obtain ⟨X1,X2,hone⟩ := cBOm (pM r1 vr) X0 Y hY ma hma_mem mb hmb_mem
    set t := Nat.lor ma mb
    have ht_lt : t < 2^k := nol hma_lt hmb_lt
    have hgood_t : Good A k M t := cB1s hsym hnxt_sym hk16 hAnxt ht_lt hr0_lt hr1_lt hno0 hno1 hone
    let Tf : Finset (Fin k) := univ.filter (fun u : Fin k=>t.testBit u.val=true)
    have hABu : Af ∪ Bf=univ := by
      ext u;simp only [Af,Bf,mem_union,fmFl,fmUv,true_and,hr1_tb u]
      cases r0.testBit u.val <;> simp
    have hABd : Disjoint Af Bf := Finset.disjoint_left.mpr fun u h1 h2=>by
      simp only [Af,Bf,fmFl,fmUv,true_and,hr1_tb u] at h1 h2;rw [h2] at h1;exact bnc h1
    have hAT : Af ∩ Tf=univ.filter (fun u : Fin k=>ma.testBit u.val=true) := by
      ext u;simp only [Af,Tf,mem_inter,fmFl,fmUv,true_and,t,nlor,tbo,boet]
      constructor
      · rintro ⟨h1,hma | hmb⟩
        · exact hma
        · have h2 := (hmb_sub u hmb).1;rw [hr1_tb u,h2] at h1;exact bnc h1
      · intro hma;exact ⟨(hma_sub u hma).1,Or.inl hma⟩
    have hBT : Bf ∩ Tf=univ.filter (fun u : Fin k=>mb.testBit u.val=true) := by
      ext u;simp only [Bf,Tf,mem_inter,fmFl,fmUv,true_and,t,nlor,tbo,boet]
      constructor
      · rintro ⟨h1,hma | hmb⟩
        · have h2 := (hma_sub u hma).1;rw [hr1_tb u,h1] at h2;exact bnc h2
        · exact hmb
      · intro hmb;exact ⟨(hmb_sub u hmb).1,Or.inr hmb⟩
    obtain ⟨σ,hσA,hσS⟩ := equiv_of_bipartite_counts Af Bf Sf Tf hABu hABd (by rw [hAT,hma_card]) (by rw [hBT,hmb_card])
    refine Good_of_iso σ (fun u v=>?_) (fun u=>?_) hgood_t
    · rw [hedge_bip u v,hedge_bip (σ u) (σ v)]
      have hB : ∀ x : Fin k,r0.testBit x.val=r0.testBit (σ x).val := fun x=>by
        have hx := hσA x;simp only [Af,fmFl,fmUv,true_and,hr1_tb] at hx
        cases h1 : r0.testBit x.val <;> cases h2 : r0.testBit (σ x).val <;> simp_all
      rw [hB u,hB v]
    · have hu := hσS u;simp only [Sf,Tf,fmFl,fmUv,true_and] at hu
      cases h1 : s.val.testBit u.val <;> cases h2 : t.testBit (σ u).val <;> simp_all
def chkP (k : ℕ) (cur : List ℕ) (nxtP : List QRec) (certs : List (ℕ × List ℕ)) (j : ℕ) : Bool :=
  match certs.getD j (0,[]) with
  | (d,xs) =>
    lN (getL cur j) fun M =>
    lN (Nat.pow 2 k) fun p2k =>
    lN (Nat.sub p2k 1) fun allK =>
    lN (Nat.sub (Nat.mul p2k 2) 1) fun allN =>
    sOK k M &&
    fNL (mRL M k p2k) fun R =>
    fVR (mkVR M k p2k) fun vr =>
    fNL (mCl vr k) fun cl0 =>
    fNL (mLD vr) fun lowD =>
    lN d fun d =>
    cond (Nat.beq d (Nat.add k 1))
      (cB k allK allN R lowD vr cl0 nxtP (getL xs 0))
      (Nat.ble d k &&
      lN (Nat.pow 2 d) fun p2d =>
        aBl (fun t =>
          match iSpl d t vr cl0 with
          | (sLo,dom,accL,outL,remR,cl) =>
            lN sLo fun sLo=>lN dom fun dom =>
            lN (getL xs t) fun X0 =>
            let cm := match cl with | c :: _=>c | []=>0
            cond (p2F t accL outL||!Nat.beq (Nat.land cm (Nat.xor allK dom)) 0 ||
                  p3I allK p2d sLo t dom lowD accL||(Nat.beq d k&&pTF vr allK t sLo))
              true
              (dfs k allK allN R lowD vr nxtP (Nat.add k 1) d p2d t sLo dom accL outL remR cl X0).isSome) p2d)
def chkR (k : ℕ) (cur nxt : List ℕ) (certs : List (ℕ × List ℕ)) (lo len : ℕ) : Bool :=
  lN (Nat.add k 1) fun n =>
  lN (Nat.pow 2 n) fun p2n =>
  fQR (preNxt n p2n nxt) fun nxtP =>
    aBl (fun off=>chkP k cur nxtP certs (Nat.add lo off)) len
lemma chkRs {k : ℕ} {cur nxt : List ℕ} {certs : List (ℕ × List ℕ)}
    {lo len : ℕ} (h : chkR k cur nxt certs lo len=true) (j : ℕ) (hj1 : lo≤ j) (hj2 : j < lo+len) :
    chkP k cur (preNxt (k+1) (2^(k+1)) nxt) certs j=true := by
  unfold chkR at h;simp only [lNe,fQRe,nadd,npow] at h
  have := (aBli _ _).1 h (j - lo) (by omega)
  rwa [show lo+(j - lo)=j by omega] at this
lemma chkRa {k : ℕ} {cur nxt : List ℕ} {certs : List (ℕ × List ℕ)}
    {lo l1 lo2 l2 : ℕ} (l3 : ℕ)
    (h1 : chkR k cur nxt certs lo l1=true)
    (h2 : chkR k cur nxt certs lo2 l2=true)
    (hlo : lo+l1=lo2 := by rfl) (hl : l1+l2=l3 := by rfl) :
    chkR k cur nxt certs lo l3=true := by
  subst hlo;subst hl
  unfold chkR at h1 h2 ⊢;simp only [lNe,fQRe,nadd] at h1 h2 ⊢
  rw [aBli] at h1 h2 ⊢;intro off hoff
  by_cases hlt : off < l1
  · exact h1 off hlt
  · have := h2 (off - l1) (by omega);rwa [show lo+l1+(off - l1)=lo+off by omega] at this
lemma symCR {k : ℕ} {cur nxt : List ℕ} {certs : List (ℕ × List ℕ)}
    (h : chkR k cur nxt certs 0 cur.length=true) :
    ∀ M ∈ cur,sOK k M=true := by
  intro M hM;obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hM
  have hp := chkRs h j (Nat.zero_le _) (by omega)
  unfold chkP at hp;simp only [lNe,fNLe,fVRe,baet,getL_eq_getD] at hp
  simpa [List.getD,lgEl hj] using hp.1
abbrev z (x : ℕ) : ℕ × List ℕ := (0,[x])
theorem lvGd {k : ℕ} {cur nxt : List ℕ} {certs : List (ℕ × List ℕ)}
    {A : ℕ→ List ℕ} (hk16 : k≤ 16)
    (hcr : chkR k cur nxt certs 0 cur.length=true)
    (hnxt_sym : ∀ M ∈ nxt,sOK (k+1) M=true)
    (hAk : A k=cur) (hAnxt : A (k+1)=nxt) :
    ∀ p ∈ A k,∀ s : Fin (2^k),Good A k p s.val := by
  intro p hp s;rw [hAk] at hp
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
  have h := chkRs hcr j (Nat.zero_le _) (by omega)
  unfold chkP at h
  simp only [lNe,fNLe,fVRe,baet,getL_eq_getD,
    List.getD,lgEl hj,ogs,npow,nsub,nmul,nadd] at h
  obtain ⟨hsym,hbody⟩ := h
  set M := cur[j]
  set d := (certs[j]?.getD (0,[])).1
  have hallN : 2^k*2 - 1=2^(k+1) - 1 := by rw [Nat.pow_succ]
  cases hbip : Nat.beq d (k+1)
  · rw [hbip,cond_false,baet,nbLe] at hbody
    obtain ⟨hdk,hsubs⟩ := hbody
    set t := s.val%2^d
    have ht_lt : t < 2^d := nml _ (n2p _)
    have hsub := (aBli _ _).1 hsubs t ht_lt
    have hinv := iSpli hsym hk16 d t hdk
    rcases hst : iSpl d t (mkVR M k (2^k)) (mCl (mkVR M k (2^k)) k) with
      ⟨sLo,dom,accL,outL,remR,cl⟩
    rw [hst] at hsub hinv
    rw [Nat.mod_eq_of_lt ht_lt] at hinv
    have hs_t : ∀ u < d,s.val.testBit u=t.testBit u := fun u hu=>by simp [t,hu]
    have ⟨_,hvr_ok,_⟩ := mVRs M k
    set cm := match cl with | c0 :: _=>c0 | []=>0
    have hcm : ∀ u,cm.testBit u=true→ u < k∧u < d∧rv M k (2^k) u < 2^d := fun u hu=>by
      have hcm_eq : cm=(mCl (mkVR M k (2^k)) k).getD d 0 := by
        have h1 : cm=cl.getD 0 0 := by cases cl <;> rfl
        rw [h1,hinv.hcl];simp [List.getD,List.getElem?_drop]
      rw [hcm_eq] at hu;exact mClg (mkVR M k (2^k)) hvr_ok hdk hu
    cases hpr : (p2F t accL outL||!Nat.beq (Nat.land cm (Nat.xor (2^k - 1) dom)) 0 ||
        p3I (2^k - 1) (2^d) sLo t dom (mLD (mkVR M k (2^k))) accL ||
        (Nat.beq d k&&pTF (mkVR M k (2^k)) (2^k - 1) t sLo))
    · rw [hpr,cond_false] at hsub
      obtain ⟨Y,hY⟩ := Option.isSome_iff_exists.mp hsub
      rw [hallN] at hY
      exact dfs_sound hsym hnxt_sym hk16 hAnxt (k+1) d (2^d) t sLo dom accL outL remR cl _ Y hinv hY s.val hs_t
    · simp only [boet] at hpr
      rcases hpr with ((hp2 | hp1) | hp3) | hpt
      · exact Or.inr (Or.inl (p2Fs hsym ht_lt hs_t hinv.hA hinv.hO hp2))
      · exact Or.inl (prune1_cm_sound hsym hs_t hinv.hdom hcm hp1)
      · rw [hinv.hsLo] at hp3
        rcases p3Is hsym hdk hk16 ht_lt hs_t hvr_ok hinv.hdom hinv.hA hp3 with h8 | hlt
        · exact Or.inr (Or.inr (Or.inl (Or.inl h8)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
      · rw [baet] at hpt
        have hck : d=k := eqb hpt.1
        have ht2 := hpt.2;rw [hinv.hsLo] at ht2
        rcases pTFs hsym hk16 (hck ▸ ht_lt) (hck ▸ hs_t) ht2 with hlt | htie
        · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))
  · rw [hbip,cond_true,hallN] at hbody
    exact cBs hsym hnxt_sym hk16 hAnxt hbody s

def lev0 : List ℕ := [0]
def lev1 : List ℕ := [0]
def lev2 : List ℕ := [0x6]
def lev3 : List ℕ := [0xe4]
def lev4 : List ℕ := [0x5a5a,0x7888]
def lev5 : List ℕ := [0x9a28b2,0xba2e94,0xf84210]
def lev6 : List ℕ := [0x56a56a56a,0x4e850b924,0x5e85e8a28,0x7e0820820]
def lev7 : List ℕ := [0xa6a2aa8a8ac2,0xaea2ba8aea54,0xae82ca04e244,0x9e8282f22448,0xbe82fa142850,0xfe0408102040]
def lev8 : List ℕ := [0x51a452a8154a258a,0x53a854a8542b8484,0x55a855a852a20da2,0x55aa55aa55aa55aa,0x55a856a856a82982,0x57a857a857a8a8a8,0x57a058a027888888,0x4fa0502f90909090,0x5fa05fa0a0a0a0a0,0x7f80808080808080]
def lev9 : List ℕ := [0xa7a82a2a0a82bc221108,0xa3a82b2a0ac2994e190c,0xa5a428aa0294a4288b12,0xa9aa2a6a8aaaa2a82b42,0xa9aa2aaa8aaaa2a8ab02,0xabaa2aea8abaa2aea954,0xa3a4292a02b4a12e2914,0xaba82b2a0aca814e0904,0xaba82aea0a4a206e8944,0xada82baa0aea8540a302,0xafa82bea0afa8542a150,0xb7a02e2814023c221108,0xafa02c2804f884422110,0x9fa0280bf20904824120,0xbfa02fe8140a05028140,0xff804020100804020100]
def lev10 : List ℕ := [0x310c4c0b020180601b393e406,0x360d8c1b0607b21c84e13841e,0x32068893066080ec44d11c40e,0x2c0b05415064e2c90cac53e0,0x5068848a24340294504a21612,0x1d07413382c2b0a2c7811c40e,0x1b06c1b382e080ee47911c40e,0x1a03c0f214e09c2e05c10c40e,0x3a0e8c5314c18cac44e10c40e,0x1d0741d382e0b8201b891e406,0x55aa855aa855aa8546a1a840e,0xf83e0f83ef07c1f07c1f043e,0xf03c0f03cf0bc2f07c10c40e,0xf03c0f03cf0bc2f0bc10e406,0x781e0781e07be1f87e1f841e,0x1148941a0a0340e5c2b034722,0x1906419382e080601b991e406,0x1904c133828280e6c7911c40e,0x6226090995448688544a2944a,0x320c8c1b060380ecc4f13c40e,0x1304c133820380eec7b11c40e,0x3108cc0a0a0380e5c7313c40e,0xd0340d034f0bc201bc90e406,0x2308cc080e0380edc7713c40e,0x701c0701c073e2f8be106406,0x380e0380e0380efc7f1fc40e,0x14050140300c0300f821f3f8,0x140500c0300c0300f023f3f8,0x4060200c0300c0300c037f2fc,0xc0300c0300c0300c03ff3fc]
def lev11 : List ℕ := [0x6a0d4614c280f3211c2c827041880e,0x886440684886468a06862428806c42,0x620c4612cc42504a161c0a1a8c281a,0x32064068c49c14c882ce2434806862,0x540a86882258882c6a524a0686281a,0x68498e488b068b2228630c0e42ce06,0xc8a644c8642c524a06a6221860888e,0x660cc642c444a068e24c8a068c282a,0x694d2e50ca068b2418a06b8282ae0a,0x6c0d8645c8a6c32564a06a6281a98a,0x740e8622c45824cce240c8068c2862,0x3506a058c15c882c72134b8286281a,0x330660cce05c080700ee63cc47880e,0xd0a544a868b2418906862a22a1288a,0x906480d16154a02932418806450d06,0x720e4624c49818c500ec627443880e,0x9221a0740d9609c130a922e043880e,0x644c8e48c906440c66634e0600c648,0x1e03c06c0d9e0bc1606f026443880e,0x710e2631c638c4e51ca06982c1a1c4,0x710e2632c65884e4189069828c2852,0x38c718e3e19c338600f1e03c388710,0x1f03e07c0f9e0bc1782f03e043880e,0x1f03e07c0f9e0bc1782f05e043c806,0xf81f03e07c0fbe0fc1f83f07e083e,0x6a0d4646c8c6a32902cca2644d080e,0x1b03606c0d9e0bc100ef23e443880e,0x344688d1e15ca02972418806450f06,0x3a0740e8e29c53830cae223841880e,0x1d03a0740e9e0bc178200de243c806,0x6c0d864dc9a6c326e423446880e9a2,0x6a0d4656cac6a32b1a8ca2684d080e,0xf01e03c0780f3e17c2f83f041880e,0xf01e03c0780f3e17c2f85f041c806,0x780f01e03c0780f7e1fc3f87f081e,0x460c46224a42a0a8ca4c8a068c282a,0x34068058c15c882c72534a0686281a,0x510a26280d1a44ca86832588806862,0x2a0540a8e280d3a08c9e2430806832,0x620c4661cc2658cb068c2e1a034188,0x32064068c49c54c8868e2430806862,0x1a0340c8249c174882ce2434806862,0x340680d0e45c284c7250ca0686281a,0x190320640c9e0bc100600de643c806,0x1a034068059c17c882cf2434806862,0x520644846638d4640c8c64508068c2,0x678cf660cc0604c0e01c038070087e,0x2c0580b00e01c03807e083e3f87f0,0x1a0340680d1e47c284cf240c806862,0xd01a0340680d3e17c200df241c806,0x1fc3f89f2c1a0340700e01c0380700,0x604c0e7ccf8604c098130260802e7a,0x3fc7f8ffe01c0380700e01c0380700]
def lev12 : List ℕ := [0x348348c24c2406cc8238200ec9139107100e,0x384384c48c48c113210540a8312c2200d0c2,0x288288c21068c44191314068d120a200d242,0x1881880d0c54e253290d0322c4218201d0c2,0x510a48510aa2148492118a654a501a14501a,0x2a4384c41431c122329481c8035c0a0c530a,0x348268c1483406cc8258230ac9138107100e,0x324324c88c182540a8c511a2343c8301c02c,0x388388c61c61c113143140e2c06069019386,0x258258c2406c06cd82382c06d8139107100e,0x345345c88c90322c280d4129252c2208dc12,0x388388c62c62c143143180e1c250ca30501a,0x384294c60870c2130938a50a074c0a0350c2,0x384384c62c62c183183180e60e1c1131100e,0x321321c98c983410b8c46346346039039c86,0x328328c14c1403c03ccc23c2cc13c103100e,0x198198198e06e0601e01ee61e611e11e101e,0x1a81a81a8e14e1403ce421c2e411c103100e,0x5a0a415a0a41a46598a18061066089089516,0x588a60588a60a42595512068a1504a0a504a,0x321321c50c50070389c8a386064019031c46,0x390390c28c21c410b8346c4624103103118e,0x1a81a80b0c11e410b0e4634ec1103103118e,0x350350c84c24230c281c3c8b05430b034034,0x314314c88c482501a4058ca3323c4301c01c,0x190190190e42e291290d2e250c401a1250d2,0x6889419416869306380c10c1846109109636,0x290290c410d1d0a328052d240c40190a1306,0x590a60590a60a4558a515a2a0550aa0550aa,0x350350c81c25234c221c8c8a03518a05530a,0x540aa1540aa6540a99518066066119119446,0x288288c620e2d143143180e1c250ca30501a,0x492a245422949412a8451928056509a090a6,0x341251c88898321c280d2524346019029c86,0x508a424a88a1344491312068a1508a42514a,0x1c4344491c31a22c321c8348035c0a0c530a,0x384384c41c31c322321c81c8035c0a0c530a,0x1c81c80e8c21e11e143140e2e06069019186,0x318318cc1cc13303300cacc6c24019031306,0xe80e80cc0ccf02f02c0600ef113310f100e,0x3a03a0c52c52c14324c493890340ca305032,0x3501518a1ca8312c2a344c8c1510310c160e,0x581a58581a58a285260d1526586059059a26,0x348348ca4ca4348c91319064ca231200d062,0x588a61588a61a61596596068a17068068588,0x384384c4ac4ac323340c80c8331c4138100e,0x350350c8cc8c350ca4058ca332334301c01c,0x6089228c44c432a3124940688913214c100e,0x328328c81c5125018ac121a4c44019061306,0x1d81d81d8e06e06e0601ee21e211e11e101e,0x349349ca2ca2350c843140a9c1406a305c12,0x368368c92c92324c14c81349c140ca305032,0x318318cc4cc43313310cccc2c2332301c0cc,0x58aa6158aa61a6159459406aa14069a11586,0x331331cc2cc2334334cc8cc80330c330cc0c,0x394394c61c61c6139238ac49034c0a065392,0x351351ca8ca8351ca8346c86345038031c8a,0xec0ec0ec0ecf02f02f0200ef11f110f100e,0x1e11e11e1e14e12e0ce0a1880711420a5e0a,0x1e81e81e8e14e14e14e061cae111e103100e,0x354354ca8ca8354ca8354ca8353ca300c00c,0xfc0fc0fc0fcf01f01f01f02f02f0201d0e2,0xdc0dc0dc0dcf02f0201ef21f21f210e101e,0x176176176e88176e88e88e88171e81e8100e,0x355355caacaa355caa355caa355caa355caa,0x7c07c07c07c07cf82f82f82f81f8107100e,0x7c07c07c07c07cf82f82f82f82f81079006,0x3e03e03e03e03e03efc1fc1fc1fc1fc103e,0x350350ca1c25254ca2348c8a03518a05530a,0x168168168e14054e82e0618ae111a107100e,0x348348c92c92324c260c830cc310d134100e,0x348348ca2ca2350c853150a8c16068309062,0x350350c8dc8d350ca105cca232232201d342,0x3f03f0cf0cf330330cc0cc0f00f00f00f00,0x541ab0541ab0541aaa54450a054029051a86,0x330330c8ac8a330038cc6cc534503832101a,0x7f07f187278278d80d80d80d80e00e00e00,0x1e01e01e0e0ae12e0de150a8150062185062,0x1b01b01b0e42e0a118e09e450e401a185032,0x4418900d10d170ab280527240c40190a1b06,0x350350ca1ca1314c2534ac8b0340ca034350,0x348348c32c92168c8628430cc9107134100e,0x311311cc8cc8311311018ce6327018018cc8,0x1ce1ce1cee30e30e301c11c1e01e01e0103e,0x355355ca0ca0348c82312c28095c0a065c0a,0x350350c8dc8d350ca5058ca232234201d342,0x350350caacaa341c84314c2931406a305092,0x382382c55c55c283280d23280d530ac2530a,0x330330cc5cc5328328cc3c0a0d530a034328,0x1f81f81f8e06e06e01e01e01e0118118107e,0x348348ca6ca6348c92318064ca131134100e,0x328328cc6cc6328328cd202ccd131132100e,0x7f07f0fc0fc303f00f00f00f00f00c80c80,0xd10d10d10d1f0af28052f240c40190a1f06,0x328328cd4cd4328328cc5309cd232200d032,0x341341cb4cb4341cb434134100534a005cba,0x1de1de1dee20e20e201c1e01e01e01e0103e,0x1fc1fc1fce02e02e01e01e01e01e0118107e,0xfd0fd0fe0fef00f00f00f00f00f00301c02,0x341341cbccbc341cbc341341341342005cba,0xff0ff0ff0fff00f00f00f00f00f00f00f00,0x520ac2520acd510510a180e512211240d112,0x288288c500d0d2232a0d0325c4501a0c501a,0x4419080c8484331a340c80c863214200d882,0x190190190e41e09128051e260c60190191a6,0x2a02a0d422a0d0a228d5502a0d502a29502a,0x1901900d0c48e2a3220d0e2518501a0c501a,0x190190118e22c4a0b0149e452a401a185032,0x150150150e28068e82192e2518501a06501a,0x288288d21288d420a825402ad5502a09520a]
def lev13 : List ℕ := [0xa90a902a42a40a45a2286c149544a01a862806a18a,0x51028861081a188819118a01a1a250a2806890a01a,0xa11a4224863406445240648c2506804aa4280cb40a,0x621250e44232064852406470306660d30064033846,0x9108460c309a14425110c901b1221610b10430201e,0x5a01d0c845889854c090c8b09058801a8c2818ac0a,0xc129844c219a0cd01910c881b1325612806a18a01a,0x6283146607302650328062b0241a4c2200640c2606,0xa90a90aa42a44a44a2286c149144a01a862842a88a,0x911a422944b0924251414a01a542806aa82824b40a,0x611308e0a32902a10ac0a84aa58a43430064053946,0x5282946304383a1031818c318c1cec0880c406260e,0x3212c0a1a219184450a1c4a8240e830a86280cb80a,0x71038862871438483240644c318660d30064032646,0x4c834464412a0621c10c8843b0626c1300640321c6,0x708384630718383031818c03921c6c130064032626,0x494348650528a630c1418a038590a06ac82806a60a,0x5502a86220391a22319688438988530280e830a05a,0x688344648b0c44c8c8a0c50c280eac888384c2200e,0x5a12d0e1201d1844d0a1c4b4240e830a86280cb80a,0x6a83546447222644c2206c708464ac0a062c068644,0x69034861070820d1c851ca00a59240620064142706,0x6c43626427212630c1860c039a1c2311608803a622,0x38e1c70e47881c40e100c841a442cc08e04704244e,0x1bc0de0970b43a40d20160b405c01e00f0040c221e,0x2de16f0b47a002e1e80740023dc20c10e08704250e,0x6903486523290690c9118881b1925312806818a01a,0x3941f00f83803c01e00b049819048018c08808a38a,0xb08a182c228454c209804c158a8caa0a80a862a02a,0x9529520b45a0528168450910a342804b2126412526,0x7403a0628714382a3256250e280690ca01a830a612,0xb10a502c4294144552a868149548a01a862806a18a,0xa24a84290a9228911a212a20a432842ac22884a30a,0xc829844c218a4ca48a88a902a42a860a852a44a08a,0x610308628b2902a22a40a48a318651528068a8a01a,0x890a112920a202a28a41249231265252806928a01a,0x3442322622151421321624562406830ae02814a14a,0x888a112910a102a28a21249228068908928528200e,0x6881c445130c8c21c211a44624068c0a982814a14a,0x7081a441871438a21a23248e28068c0a82a828a60a,0x3901c80743091c09e1098841b1c2619300640321c6,0x650328620724229229460a858990c06880c428260e,0x3901c8074308bc25e1418a0385c0a06a8c2806a30a,0x4a40e245201d0c21d08b84a6240e830ae0280ca18a,0x63031866072826282340a5330d84a0c8818406260e,0x5842c261a01d1861d089c48e240e830ae0280ca18a,0x72439261230a38910b41a0b12432824ae0280ca30a,0xb01a542c0695145452a06a14a21a25230624033426,0xa90a922a22a44a48a2086914a302a28aa12842a0aa,0x72239161630b18880a91a8708868538280eb10a05a,0x708384624b1258623340650328661c4281a8e0a01a,0xa26ac0a89ab02a5852c069a8b01a10d0d106882a1e,0x6a0350650b284630c289a3321a18c03901c8c1a0a2,0x6a0350650b0944a8ca09a5322a06a18a81a8c2a0aa,0x6a035065070924a8c8a18d32840ca18a0324062606,0x6903486523290690c9118c8191945312806818a01a,0x6903486507282690c8498a00a392606300640326a6,0x70838462471238613340640320666c430064032706,0x5841c2482188584ac190cd01900c8298e10470200e,0x644322644313048819260a01a06231a1e20c03801c,0x3901c80e43883c09e1408a01a3c260e30064032326,0xa30aa128c2b10a3011120a2b8b50a12a80a912a02a,0xa2aac228aab08a5152886aa8a21aca28a84e8881ac,0x651328e61330866833466083258280ca98280cb80a,0x3681b40da3829c1403a720b90438ae088e040e200e,0x3a81d40ea3829c14e0a00f38843c2e208f0406200e,0x68e34765072826b0ca09ac029c14dc1860c3042692,0xaf057855c2ae6a8ca81aa32a06a8ca87803c01e00,0x710388630718382c31618b03a38220e1070803a622,0x6a83546447222660c20866320c646c2300e4072686,0x64832460d306807c03e6608f04782cc09e040e200e,0xa26a44ac0a8904a44a80a862a00aa50a4426822846,0x661330e4231144a21a2624322806a30a02a4623806,0x29819408e38888548320e29905502e208e040e200e,0x6a1350e513288628c241a4b2240680ca98280cb80a,0x70c38662471238613360640320662c41620803a702,0x628314650b18449019218d3182149c0a0328c0a032,0x708384628b1458443260648c28068c488684c8200e,0x3c01e00787053c0ae097050c280e918a01a830a612,0x3881c407a30c5c12e0a1850c281e1e0283a860a01a,0x6c83646447222628c10e0843a4624c8300640526c6,0x6c1360e4a3250611c1860c0d8c1ce30880c406390e,0x52429263401a989139418a718470a06a682c068144,0x7483a460c70638a10ac6288e88686c4300e40b2706,0x7443a262c31618a13a16224e1460903a602814a152,0x3a81d40ea3823c12e2102c7888344e0280e830a24a,0x3681b40da3829c1402e720b80c382e408e840e200e,0x69434a64270924d0c908c901b1922311610803a682,0xaa4a84aa92a82a92aa08aaa8a012942a502828aa92,0x7843c261870c3861c181c48f140c901a60280ca712,0x711388e2a315184432a06a0ca98a2321868c03980c,0xb40a452d0292548959250901a422948a0325442116,0x6a1350e14b2a02a2ca21a2321860c03882c4a0380e,0x7443a262a31518a13a16244e2406830ae02814a14a,0x39034824930c9442c310e24d1380903a182830a072,0x6c1360e4930684d0c916428d1230903a182818b832,0x6a835465072826a4c8898d32840cac0a0524062686,0xb28a60aca29834c15912c5a92a068a0b01a0192b22,0x7483a460c70638a10ac6288e88686c4280e00a270a,0x72439263431a18d03911c8b19270901a602818a032,0x721390e2631318c839104cb18864538280e818b81a,0x72839463071838c13861c5302a068c49038801a722,0x7483a462871438a13a86218e2c0a8c0a81a00c270a,0x6aa3556507282694ca09ac308a14bc0a04ab0286b0,0xad0a90ab42a42ad0a90d49159550a01a0124062a86,0x6a1350e5432a06a1ca81a3b21c68d03801c00c3912,0x7f03f8e1c8f047823c6e03701b80dc07003801c00,0x7443a2622711388939a60c41900c8399620801a742,0x7503a862871438a138a6090e9588a01a0324062706,0x5a41d24821883849c248e530220682c9610801a3a2,0x72839461470a38810a81a2b0246a4c2200640c2706,0xb30a60acc29834c158a2caa88b48b02a02a80a8b30,0x6a1350e523290631c2c1a1721818435101c801b942,0x6a1350e5232906a1ca41a8729000935b0024013956,0x1dc0ee07703b9e02f01780803de21f10f8843c201e,0x3b11d88ec7891c48e240e1b80dc061c281e00e3c0a,0x3b81dc0ee3883c41e208e1b80dc05e0281e00c239a,0x3e11f08f87825c12e0a7033818388038838860bc0a,0x1e30f187c03e1e04f027823c10603032862b029818,0x3b11d88ec7891c48e220e8b889c0a18a02a40a3c06,0x3f01f83f01f80fc3819c0fe01f00f807c031818c0,0x69a34d65072826a8ca09a902a5824c820167042686,0x72839463071838c139a1cd31840cac0a0324062706,0x6c636364272126d0c90e48419c10f31860c30606d0,0x71838c63071838c139a1cd01938c2c130324032726,0x3a71d38e9f8a1c50e280ea38a03a802bf023811c08,0x6c636364472226c8c9064801a262808b6027012626,0x708384638b1c58e138a1c50e280e9c0a03a8c0a112,0x3b11d88ec7889c44e240e0f815c0a05a8c280e9c48,0x71238963a31d18e83889c44e238e4382806b00a0ea,0xf0686cc3661b30d97903c801bcf207904086042f06,0x3b11d88ec7889c48e240e8b891c060d288600a3c0a,0x1e60f307983cde18f0c7863c301e10f0f807c0201e,0xfc07e03f01f80fcf817c0be05f01f80fc041c201e,0xfc07e03f01f80fcf817c0be05f02f80fc041e200e,0xfc07e03f01f80fcf817c0be05f02f817c041f2006,0x7e03f01f80fc07e03f7e07f03f81fc0fe07f0207e,0x2e91748b97a042e5e887443a200eac0a142842bd02,0x2ea1750bd3a022f4e80f407a0250ac0a14270222e6,0x7b07d03e81f80fc780fc03e01f00f800c0f809084,0x3f03e83f01f80fc381bc0be01f00f807c02181880,0x7f03f83f01f80fc381fc03e01f00f807c03101880,0x649324e693348649324e650c22068cc9190801b9a2,0x7d05f03f01f80fc780dc0be01f00f807c01083082,0x6a835465532a86a8caa1aa32a86a8ca99a8c01800c,0x1ee0f707b83dde10f087843c201e1f00f807c0201e,0xfb07d83ec1f80fcf807c03e01f00f800c0f809c04,0x1fc0fe07f03f9e02f017807c03e01f00f80430207e,0xfd07e83f81fc0fef807c03e01f00f807c00e03802,0x7f07f03f81fc0fe780fc03e01f00f807c03e01080,0xff07f83fc1fe0fff807c03e01f00f807c03e01f00,0x4a40724520390622d0938472220e830ae02830a06a,0x7081a4418b1458a11a83214e280aac0a81a8c2a14a,0xc28920ca05a282a22aa22a22a22a882b0a24212c26,0x68834464870c24c8c888c50c280e2c8301a4032686,0xa88aa0aa22a84a90a9228901a212aa0a832842a82a,0x32813409a382905402e360b80c382e408e840e200e,0x660330660b114468318645330a0c918a01a8c0a032,0xac0a84ab02a14aa0a8ad0902a20aa50a032842a8a2,0x690348651728a6a0c8518a02a582906a182814a612,0x6a0350652b294690c8298930a212a30a8328c2a0aa,0x2a81540ac380a0b4ea082d3a8454ac0a8d2806a28a,0x68834465872c2688c889850c280e2c8301a4032686,0x70e38761c30e18e008f1c04e02681c40e20710207e,0x3c01e00f03815c28e12f05432406818a832844a0ca,0xc509844c2194aca51a842886a10ad6090c4809a312,0x650328662331065030964880b19a5312806818a01a,0xac0a90ab02a24ac0a8ad4a90a82a802a82a848a88a,0xaa0aa0aa82a82aa0aa32a62a320660330264132a26,0xa90aa0aa82a12aa0aa322a0aa30261230264132a26,0x6a035065072826a0c8898c329c0ce01880c406268e,0x54419248a18a38910b44a0992432824ae0280ca30a,0x6903486507092498c9098c01959461920064062686,0x6481a44443064ca20ac6284688685c4300e0612052,0x3951ca8e578c1c60e300e28715c0a03af0280ebc0a,0x71938ce28b1458a43a002e4e81844c220468c0b842,0x69634b65072826a8ca09aa02ad8280a8e08704268e,0x721390e3531a98483141c0b1246280ca98280cb80a,0x70438263871c38e138d1c68e340e4072606c1c8704,0x72439263471a38483141c0b1266280cae0280c8628,0x6a035064130aa451c090c8b09038801a982818a30a,0x3902c8291281384dc1094c0199842191148803a382,0x3902c828a2883869c120c50b0584a28a0324062306,0x7403a0629714b8283246248e240680ca98280ca60a,0x690348640b0d4468c120c5070384918a0328c0a032,0x690348658728a688cb11a2092982a0aa88a812a60a,0x3a01d00e83825c15e2282cb89034801a862848a18a,0x3901c80743093c0de1298901b1c22191070803a382,0x71038862a71538483280684ca18a63830064032646,0x650328642b1544a018a609068388930a0328c0a032,0x5282946240361a4532286c348464ac0a862806a18a,0x328314271318b41131818c31841cac0a982806a30a,0x3951868e4b881c20a240a902a3428449610881b822,0xac3a8c2b0ea30ac4a9054801b6a24512046e849424,0x6601384253308270310e427314d0a03a182806a0c2,0x1c407207201d1422f0978456220e830ae02830a06a,0xe40720720390622f0978472220e830ae02830a06a,0x3501a80d43905c2a1147024323c240e2006860a062,0x6a0350653729a690ca11a4302216c309184811a622,0x2ed1768b47a002e2e80740322042cc09604821bc02,0x481240e4401a0448d140c841a06260c30064033846]
def lev14 : List ℕ := [0x16049214a122243123048a14038250480a80c54c0a019700a,0x3280ca0c81311121444c4c448322c12068800d490a031460a,0x28c0a30c520348d208ca20d40c85c41708a305406a0c5406a,0x3880712854b044c1218880590e8182458280c5448a601406a,0x1a406900e47141e110c24e0a0628070b80a035430a00d4c0a,0x3608d82c8632183183060c18039a0e14c45311403ac11403a,0x641244182852a41506212314928830601a1019a4090625a16,0x3140c50cc2b30a3280ca00d4b0a80d17085311403a321403a,0x3514d45c843210320b0a00d230a00548c28025700a089700a,0x45268925190a89154a2a45502a802445228905090a4816422,0x34047118a4b0c261130883490628034582805582893027026,0x35005608a830892527214315328260481a9185018a0194612,0x2a20e80c51114cc188ca2c444e110c500ea9044c210c440ce,0x485a8a15148a2c95042b24530aa055029081246481a40520e,0x34807248a13091614704831a0382c248628065580a019460a,0x1a806a00e87141e110c14e048632e1201c800d430a0314c0a,0x5c028525c02849a2528a10d294a4054922912502494284516,0x1a406900b13144e0a04a8e404c310d0b04a0c54c0a00d40ca,0x15048c24c46292311288854932280344c2805582895026826,0x5406844520aa08150a28424c123003240c910d110a2816032,0x44822481520a2152128850d4188290480a8605430a019450a,0x50c2a88550aa885488a9055148b0891614a50540aa28540aa,0x26809a0c9083623223409c914c90d0500690c500aa3014192,0x42aa15411689a407196089841a209105881a405601a80403e,0x50a2882494229034282a055148a88548c25891409a489409a,0x2940a50c490364d024c8105a3482324b0290a58c0901a4316,0x450a8a05520a221622a11494688450501a828580699024186,0x59029215902921a2614980d068a651603260c980590165486,0x3290ca4c84b30233044d1cc20328c144928035b0093024326,0x1b106c40d07111e048c88c48b8280344628055b0090a24c26,0x1448a12451224452068810ca0c2803470280358c09c024326,0x44422241490a9051068c114a0328630a40a035580a00d430a,0x59229815922981a489614514a8a409441a8a0581490a25426,0x3a20e88c487061c488a50c14858438501a9c05006a0a14c12,0x5286854528ab081254465a901188a44122811493022036302,0x3620d88c18b06206a3212c910c913854168c8540aa341406a,0x64226219885892665224219201a16150628825422a141584a,0x451aa8154508ca41aa88854826100a508611c06821980501e,0x48928885490a889444a4851441a4a1442a2540e84300702ac,0x59028925902924a44868944928291349229055048a4894152,0x1c407100e4b0a2e0a384831201a119138050e1403a301405a,0x5492a905492a90550aa8955082a9a149429055280a0a94152,0x26849a1c8503943107442d028328c150c2a0344c21064720e,0x3440d10c9070c5265322118a0c28070b20a035460a00d4d0a,0x5482a415482a42522288a0d81494a25406a0c5406a145502a,0x58429415842946a2a14a80d054b00d1a8490c5842910a5096,0x3288ca2c8231482580692c510691c85416830540aac41406a,0x2d20b48c2900dcc2530943c0b4022068721d084f01038401e,0x3484d21c943250323308c0d84c8ac248c2c0d44312019708a,0x1e047810ea302ce113850e04832a31441ac3144612031702a,0x3244c91cc1330431a0c68c1903920e4b0680c54c8a019700a,0x3320cc8c0d303403d00eccc0b3023c08e0ac444f0103c400e,0x3890e24c7031c0c308c2a3824e11c44406a06530090c440e6,0x3490d24c94325032170910d80c8ac228d0a01d720a01d430a,0x187861e1a9b940e5006a125606a125630a1c287801e00415e,0x3700dc0c0a72281707224c85321234480e9305018a0194a12,0x3504d41ca2328831870a834532140c500e934480e20037212,0x1c887220ea3089e1078503148384e0501a9305006ac214612,0x3520d48c8870a1262321419530a131501a9c8481a20034c52,0x3198c66cc073013228c940d87098c2601630997108c840c98,0x621262198c194465086908580689622890901d240a0895052,0x6a4a5249491a819521a8195202a261420290a5180a8114512,0x31446518a13184648064831a31820a4b0280654c0a019700a,0x2a806a29409848c520a14c150681c0441a818581896024066,0x1b206c81b23824e0900e4e40b9021c2800ee0c471103c400e,0x3888e22c643190c640e4439101a1c120e0900d018ac014052,0x1d207481d23824e09382401b38821e0800ee24479101c400e,0xe603980e60068e093824e0904141e0b842f0043c100c400e,0x3158c56cc073013290ca80d4b0a80d470a8055b209c224c26,0x3528d4ac85321432870a10d1b0a10d60c23c094c88c240358,0x58869905886990a45164251181a1a12160900d82890626856,0x3a18e86c543150c520e81c4a0e210358c280a47021c08414e,0x1b046c11b07824e0a00e8e4539121c480e80c5448a019780a,0x3580d60ca1b28635832113147288c82418801d8c0930241a6,0x3600d80c8a72253503212c1502a931481a9215048a0494c52,0x3500d40ca57295348320a31230a20954c2a0654c2a0554c2a,0x5602a485602a225442a25a1610a215602a5429411a111411a,0x57415d0ab42ad35432a035432a0350b282f00bc0200f7c02,0x3884e21c643190c640e4639181a1c120e0900d81890627056,0x58069485806948a2c14b00d194b00d1834950580a902a6816,0x3290ca4c5231480710e22c848e11c4440e8305720a061406a,0x3448d12c8a3228330b0c80cc033033170c5341403ac81403a,0x5502a215502a1152228940c8a82a435052a09501290345406,0x584290958428a1a5112a215202a1155282a425022a0455442,0x59029115902891a489288149282c0b4542c05480d20835422,0x2a20a88c510344d084ca1c508c910c48068c054c0a029434a,0x59029215902921a22948a0d86894525006a0c500690c45486,0x2a80aa0c444331d110cc4c448332d120cc800d430a0314c0a,0x3110c44cc233083244c910c930310320342308f083007034c,0x3820e08c513144c244c910c90c310320342c08cc83007034c,0x48824411985908a2284a20d11890a45006a18500a90c45806,0x1604a8144922245142850c0a0329330830a0350c0a00d7042,0x344071088a30a8620704119401a831470a631180190064326,0x3508d42ca13284314709134a322803443280358c09c024326,0x2c48d12c2912a491070c1342032831470280358c09c024326,0x32486928c231486110c81c49062103630213098289c024156,0x50aa89154a2a8110d889655000b9a901340a1103098c05446,0x5442a215442a4252228a80d484a845128850d1403a121501a,0x3480d20c82b0c2234305118a4704c25032a225006a3054182,0x31446518c831246210c4809a3182324f028065460a0193028,0x5502a115502a2252128890cc283413250ca04d024a1055122,0x1c407100f430c1e02782830a0c2807478260f180190064626,0x1a206880c43130e084c49c1441a01918c86c41803900e4386,0x59029245902928a2a94920d128915844168185508a0c1406a,0x5422a425422a5052a28a50d414a50d404aaa85414a405414a,0x490a8885488a9094a0a9055160b0291454a48540aaa0540aa,0x36209c8c8462513613221c8894260760c26c0982590364d06,0x1c907240e8b08ae1238503140385e0441aa185704a305406a,0x3920e48c253184c604652388b1210360921c098c090624256,0x3510d44c2a30a80713221384721234480e8305720a019418a,0x38a0e28c607181c504e1431502a8c1441a2c1181890064e26,0x5512a285512a28524a8920d128a15148328505688a0c9404a,0x5522a905522a905506a84548aa220361425a09411a031421a,0x690a5819605a509611a1868a2428034452607182198065826,0x1e087820e47051e123828e0906240748c280c540cac094c0a,0x581a9505a12948a4a168125494a109590a81846821828414e,0x3a08e82c493064c1a08c8c45071138440e80c58c89c024066,0x38a0e28c60b181c304c503850326c1441aac0540c8214462a,0x13805c01d0380922a582ac84b8148c500e91c5006a0614612,0x34a0d28c90b24232430920c90c34c304349c0500ca3414032,0x32906a48c431506104ca1c508688c428c0a01d300902c4306,0x1b206c81b23824e0900ace40b8061c0800ee44475103c400e,0x28a0c28c5093429240c900c90c34c304349c0500ca3014032,0x32c0d503a80f4051c2b8f403e003405502a411608a843220,0x38407108613064c28586129085881c2b00a01d0c0902c4306,0x3884e21c643190c640e483920191c060e6606980190067046,0x3620d88c907241328b062c844d140c500e8c0580690c24c86,0x1b04cc14c13114a0c0c28c0a30340f0864a0654c4a00d700a,0x608660498218d064482c11488528835062921590290a26116,0x54428484c42248328a8a20d614a10d1288552180380c24052,0x2548d42ca05291351328834932280346428055428ac014c2a,0x2a90e84c521168c508e81c448e1190440e8305b0090a24166,0x34a0d28c90724132630910c88c32c310344c8180390324d06,0x3484d21c92305824c72880544ca2c91068634180390167286,0x3540d50ca0b0a221c30a435232851c2720a02d014a3054062,0x3c04f01c1a3064c3230c40c88f123240069285050a0317012,0x1c84d214a130c4a1230c83444712c0480e80c54c0a019708a,0x1a043c10f0a152e051c24e0a1c28074462803583093027026,0x31c0d903a80f4051c2b8f403e0034055026412608a843220,0x1ca0d2849070c1a2430911c90c34c30834ac0500c900c4d06,0x4986c0a4a85164a4206822512490b04006a48504894446806,0x2a84aa1c520348d040c31c160ca2c5103863214038014710a,0x5a829485a82948a541685a449622a1542a8505412a031412a,0x1e407900e27049e10b822e090624074702a30500ca0c54c22,0x3444d11c2a3228164724429101a8315722231081a20077222,0x34a0d28c30724116a32112848c32c9101c4c8180390324d06,0x58529095a42942a5056a025146a80556828414a0a210352a2,0x5642a605642a60560aa28a91548a545682a05540aa09540aa,0x2548d50ca812a231530a43507288342720901d830990240b6,0x3680da0c1472501687214c920c86c828d0a02d414801c4a0a,0x3a20e88c507141c184ca4c508e940c48068c05414a0294e0a,0x32208c8c0d207403d00eccc097023c08e0ac444f0103c400e,0x59229815922981a445628514a8a405482a4a41805902a5606,0x344cd13c8a328435072a015242b22517048225042ac1132a0,0x3904e41c6831a0c680e19386703839181c6071803900e7186,0x3524d49ca132a0344b2a035430a215502a9c0588290927016,0x584a984584a984a62166159881980662865099541aa21411a,0x3538d4eca832a035072a03507290344406ec047011c0442ae,0x3a04e81c583160c580e11c148e8c383818c01c4071028710e,0x3604d81c9832603607260c8c0d1236380cc00c4031018720e,0x3a80ea0c507141c504e2ac128e94c45006a06500690644e06,0x44424411241a24150a2a425052a8154682a015050908450a6,0x1e407901e43848e123848e038716007b8611e840e1038401e,0x544aa885542aa05542aa05514aa21562a25409409a811409a,0x1e207881e23844e113844e01870a003800ee1c47b103c400e,0x5452a215522a825542aa01544aa4454a2a8205604a109508a,0x3504d41ca43290312709834872300328d460c9001900c7286,0x2a843a185003c1d049c14d030c2ac15032903401a30913414,0x3cc0f303cc0fc03f00fcfc03f00fc03f001c0c703e03380c,0x1c4c7131c4f82ce0b382c007c02f1d438a01f007c0e3038c0,0x54b2ac154b2ac154b2ac15449512a8480eca846a11038550e,0x3a28e8ac587161c584e84c440e1438480e9c05014ac094e12,0x38e0e38c3130c4c31003c3868e1ac40b1c1c704f01038401e,0x1c607181c63864e19386401d078a1e2b882e18478101c400e,0x5702a295702a295702a29a846a1654580e8545806901a5586,0xe7039c0e7039cf00bc02f00801e007bc61f187c610f8401e,0x3840e10c70b1c2c710e2938a4e290753029075022a30141d2,0x18ac7291ca78c0e3018c21c44714e0500eae05006b8453884,0x1da07681da3814e05381401b3882e20870ae24478101c400e,0x3650d94c88b2223607248c9201b2312704906d300b3110234,0x1c687581d638a0e2838a01d058861c17805e01407881040ba,0x1d447511d47884e2838a01c2b8280d1b80a035042902c7806,0x3524d49ca432a0341b2a035130a2154482ac0502890947026,0x59229a159229a1a685644586291258580e1a21812901a5616,0x36c0db0c81b2413623241c9045a4c12b00e08c485120c458e,0x3584d61ca43288341b2883513092c05886814442a1098700e,0x17145e21793a101793a10e823a08684452a0356a0a405602a,0x3520d48ca932a43543225314728234482a8c054d0a019418a,0x1cd07701dc3881e2078811d21886e02b80a02d204901c4706,0x3a20e88c587161c584e18c0c0e123a181c5c41803801a4e12,0x3e04f81c14b052c133034c0b0e200704d080a44382301702a,0x3550d54ca07089252328234832220353029185302a0514c12,0x3544d51c2932a015132283123282344b02c0644a11018700e,0x3890e24c3470d1c4402c134a0d28c308e0a035300900c4d06,0x3a04e81c543150c0a0ca9c450c240d08c8a0c500c900c7106,0x68825489509a1192118a40d21895844446842483422034462,0x3704dc1c84b2143427224c0ab02c0744c280b405422217222,0xe201ec07b01ec8193c02f009e02780800ef045e1107c400e,0x3884e21c563158c240ca10d20ca2c510e063214038014710a,0x15585560b5b288348728834878210b63821149b809e0242d6,0x1f807e01f83806e01b809e027811e04406a065060918441e6,0x17185c61787a101787a10e823a0828585280347021c084a0e,0x71c1f807241d20793e00f803e00480d405601a21890a2830,0x3a20e88c507142c188c24c194e900e40069c05018a1814892,0x650a6909a41922649268865160b0192584d04c829290340b2,0x5a029215a02912a455648a1201a24150628065422a111520a,0x3a04e81c583160c1a0c8ac540e8638500aa0c500690547006,0x3a20e88c507141c504e2cc090e140644068c4481c20034e22,0x3940e50c48b122c608e4909a71843253029065006a3814192,0x5622a515622a51560aa21a8914240749428a0580c908a5506,0x31e0c78c6131840170c1a306b202c01b381ce04e21078401e,0x1c887220eab089e1078503140384e0501a9305006ae014612,0x1c887220e8b089e1278503140384e0501a9185006ae014612,0x3540d50c8930a4264320919270a431672220688c4300701a4,0x551a8b8551a8b8057aaa05506aa055056015806a01a8040be,0x3180c60c82b18a26806541953181c8541aa30541aa305406a,0x3540d50ca830a2250b2283123285345702a065406a185406a,0x3908e42c623188c0c0c7031c31850e1438a305406ac05406a,0x3480d20c90b0c6261321118c4c31c3201c800d860930241c6,0x3940e50c60b182c488e4931a71840a53029065006a3814192,0x3380ce0cc233083308c92cc17215c04816830540ca0c940ca,0x1d547551d578a0e2838a01d0b8881c2b80a01d780a02d780a,0x3940e50c60b182c608e6939a71840653029065006a3814192,0x3840e10c4a7129c320cd00c84321331b106381803900e4cc6,0x550aa89550aa915492a9154928280b4452a415028aa055522,0x5a0e9685a0e968a5a1690a511690585016b58500aba052814,0x3544d51c893288340f288149b026234702a14548c80b43228,0x3644d91c893224360b248c9201a6314702a0654c48094702a,0x6e038803f00fc41d3044f008f02b80ae02f004f0103c400e,0x1c947611d8780ae2238900d0d894e048169185204a1293890,0x3604d81c9632583607214c8a0c250340d2232181480067242,0x5a1694a5a1694aa5416a0a5416a005542aa505682a505682a,0xe1c3870e983a6f063c18f06001f30643e00f83c40f103060,0x1f207c81f23834e0d3834e01b8061c2870ae0c47c103c400e,0xfc03f0f0c3c330f0c3c30f0c3ccf033c0cf033c0f003c00,0x1d507541d538a8e2a38a81c0f8031c178091c4b82203300f0,0x3e10f84c1e3078c1e3019c188e813a04f023c0b0030270164,0x38a0e28c70b1c2c708e3438d0e34c7041c9c0501ca3814032,0x3cc0f303d40fc03f00fcfc03f00fc03f001c0cf02c033808,0x7e01f807701dc0773e02f80be02c01be01f804e21078401e,0x3660d98c9872613663261c984d92361b245c81803801a4d92,0x3ec0fb03ec0fc03f00fcfc03f00fc03f00fc00703e013804,0x3cc0f303d40fa03f00fcfc03f00fc03f001c04b02d013808,0x3c20f08c3870e1c38b0e23c50f143c500e9c0500ea0c14c12,0x3cc0f503e80fa03f00fcfc03f00fc03f003c05302b013008,0x3d40f503e80fa03f00fcfc03f00fc03f003c07302301700a,0x1ce07381ce38c4e3138c41c6871ae01b8c1e304721038401e,0x3914e45c6a31a8c6a0e5139471a839441ac394b01200371a2,0x7d01f407d01f40433e02f02bc0af02bc0a0bc7e0107c400e,0x1fc07f1e0c87c21f087c21f3780de03780de03780e003800,0x36a0da8c95325436a3254c950d89c844da2c908d830070064,0xfa03e80fa03e8f053c14f053c14f0183caf0443e100c400e,0x7d01f407d01f407d3e02f80be02f80be02001be0907e4006,0xf1c3c70f1c3c7f063c18f063c18007c3e00f83c20f083c20,0x7f01fc07f01fc07f3e02f80be02f80be01f807e01078401e,0x3f80fe03f80fe03e40f9fc03f00fc03f00fc03c01f004306,0x3f80fe03f80fe03f803ff807e01fc03f00fc03f00fc001c0,0x3f80fe03f80fe03f80fefc07f01fc07f01fc07f01fc040fe,0x3f40fd03f40fe03f80fefc03f00fc03f00fc03f001c07802,0x3f40fd03f80fe03f80fefc03f00fc03f00fc03f003c07002,0x1fc0fe03f80fe03f80fe7c07f00fc03f00fc03f00fc02080,0x3fc0ff03fc0ff03fc0fffc03f00fc03f00fc03f00fc03f00,0x17185e21787a101787a10e823a086850529035a029c024a16,0x36c0db0c817205342b241c1241a6c12700e0ac0c500944da2,0x35c0d70c817281342b281151b089c03b00d09c08b00a84d52,0x1dc47711dc7884e2238881d0b888e01b8060d1443802c780a,0x1dc47711dc7884e2138881d0b888e01b80a055462802c780a,0x31046528a4b08864042c83493124034582814580c96026226,0x2520d08c2892621623212285241430501e1c8140ea341401a,0x4c0a8885848984a31245158843280348928415460aa09418a,0x61223109448a4852898a80d424a10d11885941403a281405a,0x44668a254508a904eaa8055000b55902a40981084a4816442,0x1940a505412881c614a6018a310a064b0290350a0a0194612,0x62126109841921650868885442a811518aa055602a085448a,0x1a80ca04947055a4102b0c424c28c508d0a035060a00d4c82,0x640a640982189164962d014911280b48528215428a809460a,0x615a4a19285b0812584666902188644222811463018c0580e,0x3500d40ca070892523222318b294065006918580690624c16,0x3500d40ca0b092254322931a72840650629065006a3014192,0x5502a815502a2151228894582a9612580690c5806901a5516,0x18c0a305206904c6146602980192c62b04800d460a0194a0a,0x3500d40ca07281350322931a32960658069065806901a4d16,0x5112a115502a8a5480a8515428a1092908a10d610a10d514a,0x3860e18c6831a0c680e4539141b8390b042c11418a00d418a,0x1d847611d87888e2238841c4b812e0500e9185012a0317812,0x1da07681d93881e2078811c53812e0480e9c05088a0194712,0x1cc47311cc78c0e3038c01c2870ce03380c03c4072021780a,0xfc03f071c1c7071ce3838e0e38c7031c0c703e00f803e00,0xe6039803f00fcc193064f008f023c0bc01f004f01038401e,0x3288ca2cc133043344cd1cc20328c1443280358c09c024326,0x3984e61c05b092c43027211b3180c600d080a44a81340700e,0x1a60a98510a904c5186a0c404a210563021c09860928240d6,0x58429a058429a0a61564a59281b0511684a065422a065422a,0x3880e20c60b182c124c693140384c4500a90c5006a3014312,0x510aa105422aa05514aa215422a815410a5211421a841421a,0x58829425882944a2254a90d11490a4480690c5048a4094312,0x3a20e88c583160c580e12c148e8538541a8c05406a061406a,0x3834e0dc643190c508e2131282950478c60c2830600a87142,0x1940c504c93125a204c4809a3182324b0290650c0a0194612,0x2a94aa5d120a92d4002c9d400922c140429245300a1117112,0x3140c50c893125260464809a3182324b0290650c0a0194612,0x58829425882945a2254a80d09490a4500690c5042a4214612,0x1c40b105086888c2a704819401a129430a61c180190064a46,0x3120c48cc933243240c900d170a2314432ac054c8a01540aa,0x6422602988189165522a115102a82548628815428a409450a,0x3440d10c8230a9228704119401a819430a631180190064706,0x4a128215450aa09444a4291481a15120a8800da8090625246,0x2d08b42c2401d0c22342838974250740c2a0c540cac0540ca,0x5242a245442a455420ac28490528434682a095548a045442a,0x3518d46c88722132630980c9b03833003410d07081c204c1e,0x490a8885484a9094a0a9055160a8295052a49540aa805488a,0x3884e21c62b18ac140c5031403aac110385311403a311701a,0x60a26809a01912649464861441a489484a8845424a109428a,0x1a806a00c47115e110c28c1242b0c508c4a065060a00d4c82,0x2980a60c620388d048c52318b185c254328305406a0e1406a,0x3440d10c8330cd230702118c063007330c23088c220074702,0x2c087029111891c3570881c80a2803486280554a0ac09460a,0x3480d20c8470d5231304818a0702c248c28065460a0194c0a,0x5602a125602a245602a48a9541a211450a8045448a41140aa]
def lev15 : List ℕ := [0xa462b202918ac80a285450d0c10e0ca49832c5026a04c036406c8706,0x2908a2122848908a4228840630306180c00e701c10c426087010801e,0x5440a8862210c43a210cc262420ca40684c246089006c18240c49856,0x924a9842862213301a502aa0a592805a00a884a2058080c2a8028f02,0x2a20928248988a26483090864ca0c8a608349282ca22406480369a02,0x3404a90a888a0c589202d1625024a2361150a01a8282c01a4504e086,0x892a84a292228982a4a2921219485320c496025409300a806a0081c6,0xa91aa80aa48aa02a8a2a4828b0068d42c02a30349282d02a6054a816,0x3420a14230184438240c4c50500c8206894220706c40c00e402c9886,0xc30260a4c216610cc206510cc4862304a892a20aa18a28484128908e,0xa12ea882a22aa20a910a44a8a106a512808a6288c846010ce8424304,0xc48a6424c846442c920689424860a2168a42a02a80a2ac0aa122888a,0x52107424a0160a184458900648c0d026081490c28032b8028032940a,0x4c04388cc102540c293422602818920ac06a1304a0328182801ae082,0x9442840a85026110920640c821447050880e25086190c00e402ca306,0xa28aa882a44aa20a920a4928a1869052860aa2a29092c40a61048156,0x6a80d506148c2900ea32211c12c82268c722201c4380a00e818280ca,0x4e809d064410e82629340a6812c8a46223204838900e818280c29832,0x5a04b40e1440789852340c1c12d044708406c03210c4c60240c4e056,0xb042842ac08a44545904a2069142c01a28648c12a20aa982842aa12a,0x6520ca46620cc406308c4960920e5190c0c628345c10a00e8382803a,0xc422610cc426520ca406a242a11a884aa10aa0c2a80aa0aa880aa10a,0xa50aa442a30a910a888aa442b0528b0ac0aa2914a542a02aa20a80aa,0xa22aa80aa48aa02a8c0a4328c4866044c826284c9a0280ca2120a832,0x35206a40650c461c088c45609206c1c2146429905c40a01e8382807a,0xc8866444c846444c5064a406a462a01a8a4a800a944284428422c412,0xc4126114c416520ca406a442a11a904a890ac0c25054b0069022911a,0x39207240670c161c20b88102b01a83c210c82990ac02a01a830a80aa,0xa22aa122b01a8a0ac04a4514d0864824a9068892c84a2824e122142c,0xaa82a82aaa0aa0aa942a852a50a090168a82a852a052aa0a812aa82a,0xa4a2a482a21a920a884ac44242548a06a2a2a282a84aa02a808a948a,0xb0429052c20a50945054a0868812a41a9082d40a5424a2169052861a,0xc222510c4614a8068292880a8582c4625184a026a882a05a824ab10a,0x1d04aa0aa20229182a284268140ca3a208a0901a8182a0c28032e08a,0xc4426114c48650aca146b0428a1ac04a4914c4065224a30690a28c1a,0xa1caa822a11aa10aa08ab02a810ae10a16144d0881068812a2029162,0xc10a4824a1068422d08a42249006c11224445110900e888262108856,0xa486a242a22a910a848aa0c28412c28a4a84c0465504a0468a22c29a,0xd1065844b0869032889a2a30a212a90aa02aa02a960ac0aa4284c816,0x6988d316504ca086a072881a880ac5826304c026502ca606b042841a,0x6a04d40e150ca802a4b21418aaca0860901a89428062a0328282e02a,0xb4069182d01a4614909644508406a212a1422a88a04aa04a820ad0aa,0x6960d2c6520cb00680f2c01a051447808c86c6025c04a046826205d8,0x6a40d486520ca40630b0a11a18c85018e0c62e145038a00e8302803a,0x5440a8862810d23a0a0c9462413090068832268060d0c00e402c9906,0x6a20d446510ca2062870909a42c88406e03221845c08a00e80c2861a,0x5288c5162444c892440c4884c1c61064a3028862801ac60270048326,0xb082908ac20a49546294c206500ca0268682a21aa182a08a860aa04a,0x31406280718c615c088c5018a006a582a03a2f085308a00e8642803a,0xc482620cc426510ca40682c28a1ac0c25204a846a122a09a888aa22a,0xc48a620cc816450c8486a24290228c8aa242a052910ac0aa6244b016,0xa906a482a48a940a41688a06c05215448842aa22a212a18a806ac42a,0xa84aa242a82aa10a2928920a5128a2869032941a8502a192a812818a,0xc1466844c886484c890688a2a422a522902a942a8602a1528452c20a,0xa90aa502944a940a826292128a52a1422550880ae0aa048460888466,0x584058a49446111072306134221c4258840ea6029182cc0a418480d6,0x4d049a0e4880d10618741860b032859250383034a302a01a0058e40a,0x39207240710c321c21384118451c43848806a182ac02a14a812a818a,0x35406a80741c503c220c14702418c9c2081c960290c2c06240349816,0xca226124c2464a0c50a491068882a0321590888aa822ac12830a806a,0xaa82a20aaa0a882a46288c0681a28ca2a282886260c8c026404ca926,0xd0424924a8268912a04a94224228c82645148c06a142882248888466,0x5c043a0c848264382a344268140ca2c20860901a8282a0c28032e88a,0xc2424854c2164884920688a2a0828a32888aa422a482a22a902a928a,0xc22252246504a2062198910ac88a42c48416a1829822c90a430480d6,0x51407284a01624184858440c4a04c5861064a602a062801a40c89406,0xa15aa80aa14a902a8a0aa122a412a50aa02a8d0a808ad4426144a826,0x8526c4121314c5023444a952804a091880c221608902802a9102d402,0x7240e486142c681891065118a4c61270a41a8602901ac142490480d6,0xc2426814c216488c920688a2a0828a32c08a5424a086a222901a928a,0x8a4a830ad02216249462901284928092215044c0400cc0466804ac06,0x5420cc460514c2323104e262214c4458880ea1828c02c18a40649906,0xd41650d4a606b012889ac04a4814ca4648a4c2065424b0269222c09a,0xac06a212b01a80caa42a3450a00a928a5018b0469052c21a5414d096,0xc8866424c886484c48a488064560a226a222a02aa20aa84a860ac18a,0xa842a042941a908a88a2a092a012944a5028ac06a412a21a824a922a,0x7204e40e340c6818940e431896c65070a406b052901ac0ca4194e056,0xa8128492c08a2a04a862a80aa24a902a842aa2a29212d00a50848456,0xa906a882a22aa20a886a44288406a502a0a2a28a904ac04a4844c416,0x6258cc36640cc406604c84a650c890468442b4129052d80a70148656,0x6b00d606520c2504b232109891ca0d9058d0b0168182c03a40748306,0x7204e40e340c6818d00e4b1c96c65070a406b032901ac0ca4194e056,0x6a58d4b6540ca806a072901a09c890628412b6029032d80a70148556,0x6a04d40e540ca806a072a01a29c8d06a580cb0069032c01a4034e516,0x4a88d5065404a8462930a21a30c8a06a27284818900ec18264048076,0x6a04d40e540ca8062270a41a21c8c06a580cb00690c2c01a4034e516,0xa892a40aa18a884a4a28a0869042882aa22289122288b022840aa22a,0xa212a10a908a884a8402a292a282a22aa10aa04aa20ab08a848aa28a,0x890a4880d4265024a4661030a11a894220186240c00e202ca8028d0a,0xd02a5904b1469832c51a60b4c116542ca906a142981a850aa0628b12,0x36846d08da1e411c1284617044e4281c4380900e918280628312f012,0xa836a812ab0aa80aac2aa02a882a8a2ac8a26944d826502c9026c0b2,0x39c47388e71e20dc41b8830e8802edc223844708802e23a04740f00e,0xaa0aa882a82a860a906a8622a1a29812c84a6284c05620ac6820850e,0x7120e246321c6438680c421c540ca38608e0901a8c02a0c28032988a,0x7140e286122c3438a042b11a0818958a10d0a6029032801a49408c16,0xa056b0128c4ac40a42548886c42216444c407c2480961448107046e0,0xa442a02ab00a854a900a48d0c1064814a8468c22a10aa822842aa32a,0x4a20d4061214a122a8322098c0ca2c0c58a0b00e9902c03a40749a16,0x4940d2065014a2260930429888064580a8268c82a02aa182806a9a2a,0x91068882a22290328a0aa222a812a10aa0aa8a0a60a8c086480cc826,0xb0428512c08a44945044a106b042881ac14a4c149206c22251048436,0x4b08d6061244a442b132941a90ca139044d088168052c502640480e6,0xc8420d249c02c482742461340a6c1258a5429442903a8a02419080d6,0x6640cc86242c88826888d26641cc1264a0328602901ac2824a048196,0xb0929c82c24a7214e416242c48588a0e8a828ac2a062b422802a80aa,0x908a8842a4129112814a8822c112444492068822a502a112a04a952a,0x2a0894225428a8862430a81a20c8c06a240c4860900eca0268048076,0x2c0898224c289886443068646034426c240c4060900eca02680480d6,0x91128882a8128912a08a90228a2aa9228412a20a9122902a82829052,0x9082842a908288528442a212a142a02a860a5048a206a882841aa54a,0x5240548cb016085051581214a2c21030a01a8e02a01aa182848ab42a,0x65105a24601c822628185860b10e1980a03a10b0a01a3820801a990a,0x4d10da0608849082d23210e49132459048148016c28232044060830e,0xc282500c50a4a906a112a81aa18aa02a8a0aa02a9302810a4820a116,0x7880f106185c30b862b0c51e503ca006ab02a81aa0caa60a832a982a,0x7140e286285c50b8490cb0069132c18a28345610a00ea702803a990a,0x36446c88c71e409c8086c46260c4c046308c5700c04e22148212f00a,0x3e047c08f81e049c0938247048e0240c8862800a906283028062f012,0x8a12c2825084a106a862891aa18aa082882aa22a9302d00a41248516,0x8a42c02a5204a406a2a2a09a8a8a820a90c28c02a0a2a812828aa2aa,0xc2424844c4064444a2068822c08a44449446c4225484a0168442805a,0x5a04b40e0500da1a4234140461d04864181c918290c2c0324034e116,0x6910d226488c3144d0b2180c3030e192041c2838a302b80a860a806a,0xa90aa122b10a910ac42a4414c116450491068942a142a812a04a812a,0xa442a112a90a894aa10aa442a22a822a910ac5025144a1169482809a,0x6920d2464a1c942644304904ca36098490c29062cc2220344190980e,0xa442920ac0aa4824c8164a44850690a28822ac22a212a0ca882aa92a,0x5a00b406124074984474289c42d0140ca0c28862a01a860240c88626,0x5820b0461500aa1a0870c09a2404c862082c91829c02c06240348616,0x7420e846241c4838940e1160a102a4721018a04a9c02c01a41449916,0x7204e40e308c6118140c681861c4441c180ca0629302c01a4064e116,0x7108e216320c25188c0a44189006c58260e428545148a00eb042803a,0xb282980aca0a6034c056222c6aa0940e4288a0069032808a80c2ac12,0xb112990ac44a6434c456442c8806c3424944b0468062d40a4034ac86,0xc9126884d106582ca2661130c21a4924a0168b02808ad02241848c26,0xaa86a8a2aa1aa28aa86a2528aaaa800ad6aa0284a062aa12818ad44a,0xa90aa902a88aa28ab06a8a2ac12a4514a106a8a2a20aa28aa04a852a,0xcc1a254c4a9074ccc42620cc4170a00ea1c2804a6608d206640cb306,0x6688cd16608c89066408686444cc0a2c8702a062a302a06ab00a80ca,0xa14aa10aa44aa02aa20a818aa40aa542850ac40a5084e44621442a58,0xc4226214c246520ca406a0c2a41a948a908a88c2a812a452904a822a,0x3240a60231186838814e441824c444a0a80e8d02a04aa142806a9c2a,0x2a2095025098a4263030a09a90ca0c185940b0169a02c03a40749a16,0x69007814522c150c32305230c41e231444d0880ea18280c2580880e6,0x7140e286122c3438a042911a4818958610d0a6029032801a49408c16,0xab82a882a22aa02a912a80aa88820f102e806a00f02e012c08680af0,0x6a88d516514ca286a072841a41c89006c3022984a052a60ab00a852a,0xd42a548ca916a812891aa04aa0621828a82a8b02c81a2124a022b02a,0x6a40d486448c89062d301600bcca046058381654136021d04070801e,0x7840f0861a0c34186170a29e0a38940ac0c22e04a032a18a80ca862a,0x9b06c0b26c14c936442c900686a25160901692429112c8525094d816,0x64c0c986680cd006514ca2e60a30941ac3022e04a032a18a80ca862a,0xca12690cd216510c922688b24690a4168582b02a8182d04a40d4b246,0xb48e9682d23a5a14b4168252885a08b0a282a2c2802a60a8e806500c,0xf0c1e283c507940f2be087c10f841f08006a832a182ac0aa60a7028,0x6684cd0e650cca06614cc2e642cc1464a702a182a01a818a80cae642,0x3b447688ed1e20dc41b8840e21e049c0a00e9702804ac3224614f106,0x70c0e1861c8c39187200f41e163c2c785b10361c13c0207840f0801e,0x1cf039e073c0e79e00bc017802007c00fbc60f8c1f183e3043e0803e,0x2f845f08be1e8142f87a05740ae829d053a0a00ea162803a4588f406,0x7850f0a61e1c3c387870f09e123c147830f06610801e381880c29e0a,0x1fc03f807f00fe1e00fc01f805f015e033c06780c01e205c83420708,0x1f0c3e187c30f87e0e3c1c7838f071e0e03e207c40f8800efc027804,0xf981f303e607cc0f9be0c7c18f831f063e0c03e107c3f007e00801e,0x3f407e80fd01fc03f807f00fefe01fc03f807f00fe01fc00780f002,0x3f407e80fe01fc03f807f00fefe01fc03f807f00fe01fc00f80e002,0x7f00fe01fc03f807f00fe7e02fc05f80bf017e02fc05f8040fc8006,0x3fc07f80ff01fe03fc07f80fffe01fc03f807f00fe01fc03f807f00,0x7480a90e28485138920e88624630a4168702b02a9182c44a40d4a856,0xaa0aa142912a890aa162a812a88aa02a950a912a5520a116a812845a,0xb0929c0ac24a7034c256282c5050d00e1a8490329092d4124034ac16,0x6d44da8e406c9406c2325064a016898228589602c08a24244830e00e,0x6b44d68e508ca10690b2901a84c2459090164e00e30600544248e026,0x7840f0861c6c38d84230609c21345068a00e86026098c6064c0c8306,0x6b24d64e114ca202b132811a20c84590c00e4984ac0685024148e026,0x7220e446341c6838d04e181c30c0e072181c30389c02c01a40349c16,0xfc01f803f038e071c0e38e381c7038e38e071c0e381f803f007e00,0xb0869c82c21a7214e416252c4a58940e868222c05070a00e81c2d05a,0x6504ca0e608cc106288c5160240c8b8240388806a302a062830ae0aa,0x7180e306282c5098230c8402e23a23844708880ec0c22304888280ea,0x2b0094424448a1062830920a42c825444430880e8502a48280c2806a,0x8c1a2448c862612c88262048a062800a44288806a50294026808a866,0xa1128482a22aa202a20aa08a884ac30a4884a28690a2d00a48248296,0xc40a4444a4068402a08a8442a04a80425448a806a442a01aa20a806a]
def lev16 : List ℕ := [0x4609891219092612644098809140628005240a2400d15028a01400ca5005a022,0x4911a42251442a1294484a841521a288055228a1425490a80916242950898246,0x5212a1415824a48825121a4185244a88115444a2225188a81116228988494426,0x15212a2145128a125184a2845448a8480c5103a2c05430a803150c2a3045c08a,0x15202a2045848a845118a2185441a841305103a8c0420c820c45300a0035038a,0x5112a4445211a8481684492129228688095250a10654a0a81116482982892446,0x628898509850650a65051aa085121aa0854560a2055862259025089a1245089a,0x5111a4225284a84815124a4425218a88215214a1425488a81116242948898246,0x5212a1445822a48425111a4885214a88115244a1225488a805165029a0890a46,0x5501aa805501aa805501aa805516aa685469019601960269019602690269a896,0x5516aa805501a8885421aa404509a2a051410496091680691216806980692a96,0x5618a8a15618a8a15606a941a94106a6515806a65158a0a6a0a6095909595606,0x5921a6125921a612a48458485184a2480a5105a2a05450a805150a2a5045a08a,0x5860a5045860a610a700588a188548910760a08aa095112a0455422a0455032a,0x150825204a098a213140c2413480c88103160c16501600e9a01600e900e93516,0x16082620490989213240c141c881348203140c16501600e9a01600e901693616,0x5404a11148888a5034228b1014a144c2231411280a5454aa205580aa0915420a,0x35012511c2408a101541c8823085c8240628282a01d1502a00d5030a0455ca2a,0x5410a224490888a134428a24454122b011440ab0554a814a2035448a0835120a,0x4910a2885420288a94412a84454282a455510aa8215180aa50540509121108a6]
def lev17 : List ℕ := []
def cert0 : List (ℕ × List ℕ) := [z 0x1]
def cert1 : List (ℕ × List ℕ) := [z 0x3]
def cert2 : List (ℕ × List ℕ) := [(3,[0x0])]
def cert3 : List (ℕ × List ℕ) := [(4,[0x0])]
def cert4 : List (ℕ × List ℕ) := [(5,[0x0]),(5,[0x0])]
def cert5 : List (ℕ × List ℕ) := [z 0xffff,(6,[0x60]),(6,[0x0])]
def cert6 : List (ℕ × List ℕ) := [(7,[0x0]),z 0x11f1ffffff,(7,[0x2d0]),(7,[0x0])]
def cert7 : List (ℕ × List ℕ) := [z 0xa1ffb40fdf16a0c57b1ff,(8,[0x21c0]),z 0x7fffffffffff,z 0x3b8bfffffffffff,(8,[0x1680]),(8,[0x0])]
def cert8 : List (ℕ × List ℕ) := [z 0x1ffffffffffffffffff,z 0x2fffe87fffffffffffff,z 0x1677f41c0e10fff6a05c96fabe3f7fffd07ff,(9,[0x0]),z 0x222bfffdf407fe74ff0d062bf63f97ff,(9,[0x97e00]),z 0x3ffffffffffffffffff,z 0x6fcd3ffffffffffffffff,(9,[0xc4e0]),(9,[0x0])]
def cert9 : List (ℕ × List ℕ) := [z 0x17fff40ffffffffffffffffffff,z 0x726be5258ba1206f5ee72172506084f742a8734aaae87ff8484ad631c7d2705eb7fffb469e9d01911c2ba7f6a0ffffff,z 0x707eb23ffffffff13fffffffff,z 0x169d1e20610845791a3c4237f0847246f2cc6e39d0e3ab7fc865fd7e750f8682e5ec7ff,z 0x11ffffffffffb87ffff87f87e1f87fe1ff0ff0fc3ff0fff,(10,[0x0]),z 0x47151ddf19a7fffff90885ffffffffce757ffffffffffff,z 0x8ffffff71ffffffffffffffffffff,z 0x5ca31a3c964dc3c66f14c4e76caa61361612e5e7b687b7feba0decb419e72f7fffffffffff,z 0x34d6823245f976cc8fc43bbb1db26f1d9e4ce3f7a17edfffff,(10,[0x1baf800]),z 0x1fffffffffffffffffffffffff,z 0x13fffffffffffffffffffffffff,z 0xeb055ffffffffffffffffffffffff,(10,[0x6]),(10,[0x0])]
def cert10 : List (ℕ × List ℕ) := [z 0x7296ca96fca778c615abcbc36b717d528711b976cfff,z 0x13981d6fd2384843bab4110e097428e04adbf83da0acd45eac173bf8f245f870e2c0385d8c435b271902c3a4b00c947e6a7d0ab6c2eca0a1379ffffffbb5390b24b1524fa17f1947ab8b42f14aefe3717d07fff,z 0xc7fffed8fffffffecfffffffffffffffffff,z 0x12fbfed506aade5fffffffcc3ffffffffffffffffffe9fff,z 0x1fffffffffffffffffffffffff,z 0x7f89d55ce0367fffffd47e30b4d923bc6fb45f50d029ad817108dffffffff,z 0x18271798d4a3b03b80f89850db10e5c80811a1791ab3e75af11014ca81a02b945bd1359a133ef0ca515021a238fff38f74ffffff,z 0xccdaea72a8378ffffffffd857627fffffee5ee7ffff,z 0x81bf0ffffffce537aad37ffe72be9e44035ffffc1ffffff,z 0xd7fffff287fffffffff,z 0x1c1d59b9e37e5d4ddb7b028fe1cd8fef0d122ea1a42dbd8147f0e6c85342b629681f4625d8eeec519a2bbb1e630461138e5795635dacd9550ffff,(11,[0x276b61c000000]),z 0xee70ecf662fe169391d10f5a9da4c6a7c19e4379e984a2ae890019fccf116205c2a0b76c09d8e6d90e3cc77740fff,z 0x247dbc5ba2b24a055bb9aaf3e2a8ee3ec7e0eba3fffff,(11,[0x58f7b02c00000]),z 0x706f1fffb7fffffffffffffffffffffffffff,z 0x25e5fffe07e9ffffff,z 0x11c4bdd4facb9f9f9fffffffffbebffffffffeafffffffffff,z 0x1c83e27fffffffffffffffffffffffffffffff,z 0x287e02e0d5025e306f59ff97cc5511f9b905acf47ac56caa48dfcb31426be907ffffffffffffec94c3fffdefd3fffff,z 0xadec03bc17a07cc777186a6cce0fba89458e9ffffffffffff216e944bffd678a4ffffffff,z 0x3d4f2d7d75007393fd9995ffffffff5c27ffffffffffa4d9ffffffffffffff,z 0x11ffffb83ffffffff,z 0x20ff97c44e6199ee1f0ee79d5f3e17996aed31695088a974d7dc192cb5a45a173ffffffeee07f7b5fff467476fffffffff,z 0x360f8e834e0ebf8a8d4995e8cae3af7369a711d05ffff,(11,[0x2760]),z 0x5c58ca55f85d27498153c7f,z 0x1d7a1418420c440b63be9bcdcffa5ef29c23f,z 0x237fba63d79243de5e716953499210e6aaad95b3e2e5771a101f73f,(11,[0x0])]
def cert11 : List (ℕ × List ℕ) := [z 0x1ffc1fff83fffffffffffffff03ffffffff81fff,z 0x7ffffffffffffffffffffffffffff,z 0x1e9ffffffffffffffff2a7ffffffffff91ffff,z 0x17ffffffffffffffffffffffffff63fff,z 0xc1da8fcb07fffffffff8b7fffffffffffffffffffff,z 0xe1bfdd4a0121e2cfd41aa0c0714f3dfa07d00c2bfe18f6c5c59d6770e65c9c15c6e77a2fffffff8c862ee455fffffff617affffffffe3e7f0f23fffffff,z 0x782f807ffffffffffffffffffffff8baea8db832498047fffffffffff,z 0x11ffffff45fffffffc1ffffffffffffffffffffff,z 0x16400b017fda224fcf3724bde146aaa91178efdeb02ff78e5707b3598888fb27dffff4195130c5fffffffffff0efea590ffffffffffffffffff,z 0x34f9bababd8b0e848545e372a43d2ba940d7f246b8f204998984e2ac15b1ccddadeb71fdf2ed1489dc0da4382801e0386e749acb85021d2c839a27400a7e342773291c987373a4e11de7fb3652c2032329adefbf8f8b2693af116763b9f1e144e5ab15b544c7b9e8297f073835eef9c6f539370e6f2ca889613261d67ffff,z 0x47ffffff87ffffffffeb7ffc9fffffffffff,z 0x159fd6f005bc9fffffffffdedee85525fc390ff0abfc0157fffffffffffff,z 0x2c6d32c366244fd965cb2596e016728f2aa96241446ca07d9c9506a0ef95548e77fdf056071629280fedfe920ebe0740ab32cde6f2abedc537bc191d1389620c23fa60aaf3fe77f9edc6b82b9f195246af80b4eea5cb5fffffffff,z 0x5ab535410fc2eeffffc0ffffffffffffffffffffffffff,z 0x3ffffffffffffffffffffffffffffff,z 0x4660622caddfeafaed6edc447228e2fb18bfffffffda769aaf90126547fffe80ffffffffffffff,z 0x3cb1a7ffffffffffffffffffff93ffffffe4ffd93fffffffffff,z 0x26e1ee7b402d34ec43fff92153ffff,z 0x1468aa46f0b6f4daacb5cbe4f327fef0c6d3bb1768a9df28df573b2ef3e59001dc0076d6cb1b1659deffffffffffffffff,z 0x10b9e40b38e1316feed179b8766176d49703179d72949c94c1e0125fae1bf5397c47819eb2cabb0441368c4cdeb188004774da8657029a11cecb5c595000e1a8d14804f3e87ffffffd310c07b8ffff,z 0x719435cd89cffffffffffff552933ffffef43ffffffffffdbffff,z 0x4b28083759eae20861ac7b63d3f859f4f7b1441cc29186d764ddf30ea99a7ad17b0a35da1197e78574217bae8d1cc17db246ca11361b2028647b18dddc120c67945af6cd32ee3dad47c7201998248c823b6bf652591fc885971cdc9109c1d24d689a0431ed5b80d5681facc4ce1c9754e4ef9fc2e48059f672a28a6c2482c2bfffffffffffffffffff940fff,z 0x62b470efa56800f4f26d2af2643b82a7c3c20accaa1bb41563f8867d25271dc1222b62fa9883df12ec2c8234b31345fdf3c3ff52b7b5de07b43c242ed65b410efbd6b811cd0ce67d9a139d092a07cc9f6482c895359086ba0f1fa59e429bc6c3cfa6d19ffff,z 0x767f9de5e52bd842a5ac51bd3d75263e196bce505f1bb980170887cd0dcefe2e1fffffff,(12,[0x1ed2bc57dc0000]),z 0x77ebf852ffcaba4f2df3e2cd9132d785df9ee4d40f981e17ec68e22b21b4c732148fffffff,z 0x2d13c2aaaedb4c0a104405416db518dd53ec0bfb07ecce062551617e648a6c8c61a21c32ff6660385801007ee5e216c71b1d4670ae7ac9b6abde2fc665157ba7cce8ed37170b11af9d6a05275ffffff,z 0x49f5a1455ca9fdcdc40ff596969b17ca12180bfffffbbfffff,z 0x3a02171251fffd41a8b9f5219fc24bff8421b4e7523f33feb7ffffd1fffffff,z 0xd7fffffe507ffffffffff,z 0xc0f7dc48b7eb6db68cd8d751f4086b302316fd7012101b64453290583c4ddf23d79ee9c61303966e59f5dd263c1abbdab546c6ab37f7bd47cf3d79ac38ec71481f0da306695678e49262bf5939ea2afc21649a9b0f11c10c8a79a976116e5187b27c7107ade6682130c8d57c2b56dc64c3bf9e3321a1bf47af9ad85d23c216554b54ce634f83b5887c9e535eb54003897af63ea87e2bb884dfffffbde3ffff,z 0x1b0e728c27aa6c478b58ba863dbb61b0db947899f57a4e2eb88f5635bbd11f9b2d01054807f45681c995f53a6ea73a02902505bec399788d2af37c0a493da89833905b089b85ebadfd58dc533a669b1f99777e93ffff,z 0x94840beb01487c600f5010b9ccdc99406bb72403263b89a568f7599e51ac8e8fd5606c223bca375cef1c4ffa11313ae385121719bb2b8ed51383729c078dc1aabf395881fff,z 0x99f27328c51d549cd2be31d6f27cc8e3eab13adb74bf0f37caa2e2f41ffffff,(12,[0x215ef80000]),z 0x1fffffffffffffffffffffffffffffffffffff,z 0x16e478ab6fb82cad47ffffffffff5a7fffffffffffffffffffffff,z 0x747337e9746927ef82b8db2cffffffeb5ffffffe87fff,z 0x1ee7209e57dfe2f0b873df4883fffff33fffffffff,z 0x13f0b4b8f48c43a699d50655f69475cc47619401b2084e5c4141e0312796b5be22f99e8a6be997b3b1f705f5a5434377c71466861389d9a6f41213efb6ff0c473227fffffffffffffff,z 0x1337aa07f0a70138c3a3fffffffffffffffe83fff,z 0x167ffffffffb01ffffffffffa6fffffffff,z 0x2b3d849eb1b4425aa2ed61984dbb78da87022292f94275db3ffe8ca4ffffff6245ffffffffff,z 0x169f10156fe7fffcb985ffffff,z 0x4f09bf7bbed0d0e5eeab5bd1000abbb660e28d1fadfdf13e051e09feddf92041c03a3d5f676ff5fa5fff,z 0xe6a574fbec64e80438ef0848179dce8130328ffff99fffffffffffff,z 0x147c882c0b129b16adea68b2e65c8d6c1125b43beee1f1d61814a80c4920cef72da1a5332416ee296bfffffffffffffc34d3ffffff,z 0x17f3cce2ea39fd8e2b13a1b34600db622b7fa9431a736e56c0ea07754961deb7043f03c8825bcda8d70cfa5d3042cd6e34e09905bd04e97d24c2156cedc0df244b79658a74e935a5518a1ab6738d05e3bc598139ca320f5a2e459b137103c3ee906802e63bfcaff,z 0xe171b1d1c54dc74ae15b1df6851fad40c1ba5473f55ae2e3a1734e27da1370ca3ebf5b06f36bf46eb78768fff,z 0x4e8046b8e1d9b5dbbe224fec8eceffff,z 0xc7e513b1384be61f364be8812af9a525ad17b50f42a8b8fff8e93b7d803ba7a7353f879772c81466faaaf70dbd2ef1585bc29daa58e2b583f1ecb7fffff,z 0xfaabf5328748bd23cfb7ed0a32c6c635774db14bb486e4c47f,(12,[0x0])]
def cert12 : List (ℕ × List ℕ) := [z 0x13f2762984d64dbc369ffb637fffffffffffffe971029ffffffe2c1fffffffffff,z 0x7fffffffffffffffffffffffffffffffffffff,z 0x869b7ec6545ead4f9003528ed2a0f6e9816f7218dae2b5ffe83fff,z 0x14d4fea7a85728edd091d5dac39859167d8f14016b15737fffffffffffffffff,z 0x27a6d1c00524c7e1cea89c68214bb28f6e9551d71f21a7ce54393960d4c6d5b7a097f381798a0f215c0eda5fc300a05700ef2a5f96bff96b53,z 0x2f87ffffffff1adffffffffffff71ffffffffffffffffffffffffffffffffffffffffffffffffffff,z 0x3fffff7ffffffffffffffffffffffff4ffffffffffffffffffffffffffff,z 0x46de982bd12077a14cb27bec6bbd8e980d31b9a59ebd0d2a40fffffffffffffffffffff69cb7,z 0x27f8cf65451eb3ddff274d44918b36403ffabf8afa82027fffffffffffff920fbbffac5fe9bfffffff,z 0xbbf7421ca518264a61f8e77e2cd010e500e564b88a3fe2168270341add977e5e3cdfbfffffffc508567ffffffffff,z 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,z 0xf45919bfffffffffffffffffe1dd9540bffa675ec8cc25fffffffffffffffffffff,z 0xbd2b73fffffde3ffffffffffffff357d3fffffffffffffffffffffffffffffffff,z 0x2855d1a139510372c44889bf1a8969e4e5a5b1a3e5f94408820498b16f5339e0e0feafc814ffffffffffff,z 0x116ef19c2140f3c80b42a55617f47182b3507c52c27873f9a8c1884b88b4ea6e9be7fe1595ef1bf001413ae3a37ae32509debad12a9601994605388fe90ad34018e82da44213b5264a62cee730f8255cd0d85bc461fa14b95bf09337d3b1004005cafe30b1431b8ea179e72005adbb86faadb73e983cab70b00144bf63d8964096902637c4fffaf212464149cbeb36fafb06814be81e7fefed39da8281ffffffffffffffffff,z 0x1ba6f160dd0af5100f0440a9b4592359f3965efaca0d09f446f0db22b2b4b51b9471f2305c66811ce772d62703e258e81d408b2b4b5fc6803ff,(1,[0x5f6743ef316fec43199c591e4cec2fbfb8baaec079215cd4a158058e6bb64f779a626a13811444ef6bb0b8590df1df31544b6e52726969a6f6f52635e167987ae9e400b55ea6714080272fd1aa0c461d8ff275ec87a9156be431fb11b6da542f8a9ba9c622641377c6ec99444499c490826fe20b780358d32decb673bc374efa080e370d8e6f6e1c706e1f125e11cf9e5fed107e09e2dcf88d8f5da22e175d8a56be56ce0a48b89ab0cd069f7ac29430915a19761b78536207076d5e95ca3e70a55cf3f599e0e1c0a0c84106ec96ccd10848001e2157bba49eb38fb60041468dca80cc021c217255f97c87dd883ff,0x70f543494b5f784b91aadf2f9a3beedc4ba1311de9ed0705e6aa9424711306fa8e2751c83668822fcca45551b4f4ffd2edb285acd89cc630a1be5963486be04c9948e080b376ec579adfd041d6791949f16cf69a8497ee9824eaa41c937a03aeb21b1ed76657020d6f7c085c7fff]),z 0x3cd0155e88a649add50fac55d939d35cdf7a5a1a4b194550d69f3c38ec0fd6ffff,z 0x15d3a0d11dd667fffffffffffffffffff7f93a0dfff6ff7fffff,z 0x2eda9fe883af059d144ef55f71c44caaf32dc5fd65b28a4d5ef073ffffffffff8d1c3,z 0x2a18d1da99580567137785feaae8985f4fec3bf7216853e41f2b79b5fadb517a26df0e347db0b74da8b,z 0x2b0df3ecd4755289497038057d885e7ffffffffffffffffffffffff72b5e3bcaab24f81cb1d6a9fff,z 0xddf59cf92e96af2d96f1d9fdf39e7fc0be70c08f4368b1079df0c92dfd21aaf378c3e50c83bda553cffa48e3f9e6ccef9734d0b6121d0e49f0b14ffe48fcdee75cdc9848f07f062fdb805353a3,z 0x8700a086fa3d47363c7e6b5b8df5bce0846ea011c99a3c9a3f3e0a9a5a31459af8dbe34bffffffffffffffffffffffffffffff,z 0x1951f1e96779c1397ff816034c06f927c231cd04096fabf11faf6da61eb7fa735ffffffffffffffff3b067,z 0x6118d7232639db99b858585ebf794ec63cefdcf6f0440d7080215916e0a7a2a0212eabd9edd2ecfc1d13d61b2161b631b7014d6bb3,z 0x3dc30743b37ffe22b0cc66c08b72dc985c46302fccf4ea364a342dc365f9bcbf47de9f1fb9f6e21d7de656d49d2e6d126bd7733ffff,z 0xccbfffffffffffffffffffffffffffff3c8b,z 0xe897bba13544dfbec598de12dbf46d00f416740ee5482a0ef938ba22ea8a24e5b31a27602d40249a9bb0d541892574d956018475637d17a3d76fe02ffdab91cba6f536fecac1c20183c5f3fdec3001d2a9737ca078e75c18c38a3dfa29e4effffffffff,z 0x214bc92a81effffffffffffffffffffff35513c0c5409d90cffd002ffffffffffffffffffffc1ffffffffffffffffffffffffffffffff,z 0x1737ada91a0f70ca04d0ae5b826bfafee7015a252d81b1561fb555c611632b26b281db4d7654b9926772a671562ee8bb03efff28605c7581ebd79cfb3b745dff8cbba9cb0f05275d28684cfcb8995d6a3,z 0x4cc7b004fffffffffffffffffd3be7ffffeef5bffffffffffffffff,z 0x247dbc44fbc27ffffffffd6b57ffffffffffffffffffea0ffffffffffffffffffffffffffffffffe53fffffffffffffffffffffff,z 0x149fffffffffffffffffb25ffffffffffffffffffffffffffffffff,z 0x11ffffffffffffffffffffffffffffffffffb8ffffffffffffff,z 0xfd3afc3ec1ffffffffffff6b7ffffffffffff627fffffffffffffffffffff97fffffffffffffffffffffffffffffff,z 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,z 0x174377fffffffffffffd74f023fffffffffffffffffc9bffffffffd17ffffffff,z 0x3dbb1eed127c7b77fffffffffffffffffffffdde01fffffffff,z 0xea068e0b18376b579ef8eb5fa2d9cad5459e286afddd88a68ed2df6b069f7f41d9c2a6c4842ea08973275467424939501eba0e98dc88a9bffffffffffffffffffffff,z 0xdfffffffffffffffffffffffffffffffffffffff247ffffffff,z 0x3f2af17d83c2a9d5ae2431fb9b7a1628f16760866399668ddff3e6f0b13f4d88f1c9fea25b86d828ff295ea83717ffffffff,z 0xc32714cd0b6da91fd8cc179c3deb4c92436c5794926f6bd36878a33b1674d672558ca1e8242c17660b77d68916e99cf917dbbe11c2792351733ea27a0368bdc5581ec40b52dc246eb09604074ae5c099743e0e8e3b5fd0ab9d347e973aaab4cd130f3dce5258d1b06197929b5f9002365c515f91bac6bd16cf298a0e7e650b8ca98a9ddd3369ffffffffffffffffffffff,z 0x1db81e801ed0bd1245c8965af8088f524c6b68f603fffffffffffffffee3fff,z 0x3708307de13b4b905b881a6b5adb7d0cb091729ab595c09db1cfa9660bb6c4b6f3d8ac44816138f4e42da0899f8d33c628d7ffe93f9e872bf9edb46e10e97e8d221897014593f296b19ed673c00d754fa215d0fd26ad6b21349567f887937c5ade4f85b7bca0cb684680c4e7b936be9230c437662005d75c56c63b6ce5c73fb0fffffffffffffffff,z 0x13a8656dd232d4ffffffffffff21fb6127ffffffc0594ffffe3915fffffff,z 0x638979f061a571371f8ac56197b3a643adeac34cb7d55d1a8bcb9255ab887424c7edbe7f198664f9ec12a0fbc422c00ffff4d357fffffffffff,z 0x5fb9fffffffffffffffffffffffffffffffffffffffff,z 0xfffffffffffffffffffffffffffffffffffffffff,(1,[0x25145d715b9232eddb633004f892b0140f0429856037386f3cb7c759ffe130b80c292cba53363f4d6269117c2b71c5e2d97dd3a335d8d3cca54922321122ab7449eee567a9db827174aff5b53ace10450243a4bc71bb6aadd1cab5c944bbcca6ba4b2f4370022959dd3fa30fc3ccc800f1c1627b3460450aa82b486e64e6741c1741f9f1fbf20d58516011dc244409ecbbc978600499fd39ec335bd7702af791e75d30561e3322a8b798a480cbaf577aeea4e3e8778d6ac886c10a9cdec51f6477e9d713d2df2b5cf1f9b58ef04b2895ff7b65ed9ec416cac12ee6bd0f5f0405dca9ce48bec36d5e998e991e7e36686d3d94aa29ebd6ca8ce6df1dc291829571ff9b0793ed7d75262894476f6e82941d38559ad0fc1ea9a4d0329d0ce7b83edeb5b05f6c71bba041f83cfeca905780fff,0x18545a5860b98648e1b1c39115903c5d76cb6e6faa12b090101de09d2163af506a89d3404acb2df25f1a761bb60ca624176533fc6c9152680c8b1a83c1161bea663aecc140c0601394ef4e9a77397355a1c56502c9c7acf0d0e186e7a5ae9de10c4265e9a5598f006960001afc46c6fa30d788fb80ffff]),z 0x754c81c6ef37ee3087fea483ed5ba872d021d220e7cb2f50ba8e3a91c97023983317c20a46237b311f30ee68ccc947753029f0bcb0a0f6f15b312d847be057693486621773583f683a33ffffffffffffffffa57fffff,z 0x16c5af1bebffffffffffff38801d57fffffffffbe7fffffffffffffffffffffffffffffffff,z 0x6a3d48a0e9022fc7f829cc40e37456d35c457fe13587fd4216d460a756516bc4fbed699e8b4aea696af2868c227af74b2c2e6ff0fffffffffffffffffe0194ca5f8a9f95427dbffffffff,z 0x84d22258bc965fef1b977b7b310980b9e057e7101ef567e6a9600ae2a57c1044867351edeaf3a3ff772dbebd5bb57e16eed8679449d0486dc759001ff476dda66470e3a636165b285e2fa70303f41f32ed73232882bba81da4dbc31d6e985aa5c256115fa68a5d6deaaf9d823aff41935995310c4fee315f6f2ab471a9c60c873761b8c2bc435f06fc83a25dda7106375d353d0493b811bef8c8cfe33e31bff3e089f3b5fe6f1ed8aa56af21b24b757c197bab9f9d1adabfc371781b0dbc9762e4b11a2ffeed22e962335d9ffff,z 0x2a6225c01f5868ccc05eeae21b9b634c0c300c0ca040ff7897b429e64c5c2d17a832d8871ef2c94c9c17815cdfa26763b66c532287cd689c66808f643f0b7a09952be78f5438380332110174cc200d69f34b4a4fffffffffffffef4b78a7521cf441ffffffe7bff0e3becd6ddefffff,z 0xea6eae1f0ffb2b2f53fa14d0477dad6b4f39ea5e4c563c6539695c6ca50f07fa8cf29cb8df8a2170c2b4f968bca4a960f9201b2816481f3f4acd403f2d1299e143f5062bd8ffffffff,z 0x252b6ca4308509e485a140bf3f0f9ffb645cd5f6a64e80b2596483fb7c1492367ebc3035dcc51505ae52dc67fffffe5c1a0ff457ffffff,z 0x5637d390e728e2f40ff4de97d348e6450c699aef1da7f12b6057eebb6ecc9e8cdc5b2f31a87a5565bf50cd0b77563fac57f6b1249e22b4ab479af22238aec4c39f2e75960c9a392b356bc8442eefb653ca17d14b3a4d3d6b1b332220a98b57a839afefec2decda53ffffffff,z 0xecfbeb997e0b5ada9835c65d99bb38481e08790ed947de3c0b82086a28a4d1d20757fffffffffde79571fffffff,z 0x143ffffffffffffff6787d406787d40f6787d40fffffffffd7c7fde1e2f1de1e2f1fde1e2f1ffffffff70fffffffff,z 0x35fffffffca01ffffffffffffff,(1,[0x5558f443710ed452ec42f6694c10cb143e7c97af8fb7e44635a0ac6f2e67714ca8da36919bc65010a3749eadf51a87a5f398d3e581a973a3a999ff77ace67e89d393da868b50f0e0d3d4765ab059ca49ce1a2544fc3991f2658260f67e7a2a0a3a5c4602796209d4d4a740e9fcd997bdd1cb9a06c2dbd21f2b27c3ba25f8a27ce90cc28d71cb41fb5b1ed69f70e7bbc29d4dc00ec9422ce2188e460a92f181e0ead54e7d7b01f4598a57f21b8163fbacafdf74c9b74114b0dc7249d09c61d445ea00558fab901ae4d26570af792350b5124d1f0896a8e04bb85a800402412249938864fded305c6f6fa6ca91a072f34ac4c832b41d09ab87921870de026b87c463cc77e067bc344c0366d519919a56c3a3c604140fff,0x38911270941b440d1f0edfa9514bdd5aa90614f20f9e763895e7aaf900072f9a414a8f6237dc34f2e57014e503fff]),(1,[0x27ec3dd91d4a6b027dec073e1c61e4ac6d8eaecebe86865434e7f167abd19f05afdba437d816e021cbd527478378f0b1b690936d6265905828020eeacded641d0e610810da47202cd88e5a1523f3a5054135faf9096e460545e54cc57a27981e3e31ba4a5fdc44830c6789048b5b6f53acf031563d7e747813508131d6e623d1ee2764cea60bc7688507602aff198b477e5aeea58b690d574a960fad1748b3768bcd953b5834808a2a5d3a429f5026c31cb9ada7c72672922d92556c833a96be07b1775dfa9f8cf5ef33a5403284568cbfffffff940fff,0x1e3b6aed28fbd0d832755aee79414271b5c0f1427290058c75e5faef1cab5fca819ad0154e20701eb1f22df6791002deba5100f8677a5db33662b0e6572a7e4831051479e57d04b51af0227cbf49a9c84fceaab459c3823bfffffffffff]),z 0x515a54dae3f936c57231a8f7435d857772b54c010aa0e3851c32f52ab5550ec714d223fe807a87f763d6deb85abb1d720a7e731130894219a5be2cedcc5389979e5137577dc61e40fa2aefdd023fd7875e4550ce07912d04735ee8cba1e3072e1aae403027f53f6f2e54f76095efe5c061a4c3011adf61df505f4f6145c0a516830fba3fffff,(13,[0x1960207b342000000000]),z 0xa7d8529becc2d2a428cee86fd5708d56e7c2b5e083719d6b4cfeeb283d26747c11a03669bf83f888f3d36110f136dbabc9373831fea1276bed87f824c267a49ea87711d61abcde5343905034bfe5cd8484da63f7ebb1b3460943f19d7fb797875ca7e083edd34019e58fde0463aae583fd5f50d3bfec8b2573e82d2ec8f0849422f2c927dba033cf9f78a13a48b1b0da31e45dcd3e714e837ffff,z 0xed43bd93826b14dd7da5033decb84b91945b90056d656edea0c68e9dca7683df07e111f1a0a7c5cb9e8dc1ffffffff,(13,[0xd32e89d3a00000]),z 0x4391b8ff0a2f830418b96f288d7e4fc7b0d4c5901786e4ac4e45ed11195267faff872f6cedf5c5f35be2d521d2eb8e5c4c11c346c5b9a49100b2f2cbffffcda9dbf7abec673a1127fffff73ffffffff,z 0x82553740a74fa720cd499a1508f62bf52d9da03c6a99a29e8ff30ffd602e99b557fffffffffff,z 0x1a930998394f03fffffffffffffffff9b4984b6b8182636dddfa6cbffffff,z 0x7ad1ebfffffffffffffccd3a62bffffffff800b7ffffffff,z 0x4c92b7402f6f3301933f2283b89237317b3e5c5a370292f43612e8c02767a00dc39647927cac0a1d416e9c067bc41b23978298ca19ddbb621206fa7167e1f2674e273e1156c8b102ab10e13a000e07b8473dad1c652c0a28bb641b24471d05bea8b128abf12c8453d9578d37e65b6b527a0526d61d50e556121cc7002d09941a64a387e77ce4d6158394939f3ba0b3a99eda9f8dc97ea3484e4887d206433fde59c2931ab2923fffff951fffff,z 0x47d402daa1fecc599e54e5c2c4b084d567821cf711e8ebc7176e40bef772f4fb4f863e14c2a7b2ad75a4c39258cf543f1e02c006a56e95bafe77103a5df47b77aeba1d73c58771b93de92f4296ea2d0c48061a3fc8019bf0ebbdde2a684965e398a2394b6aeba9a2cf4a65680c9df3e10ccac36f4728744c6cb8eb930e52fd328434c31bf20291f78a57009d6e917c7d9254e76de1e67811ceb828f328a69e2d0ba3706c95c40b12c117b4702766c4dd1abe607ee5a4836bca32fe6e2e09f896e8e8a83156a9313b84d2974fd505a54dcaf92d4b1005ffffffff,z 0x1ce9cb0837c9a72fc176f6b843b057a821770fe0e9eac42744f047067455a43f958626e1b38fff,z 0x238eb0a8ff47523c3128a0faa68934e26f9ac70a015934ff94fc2e269c0dd5563bfb37137364be69ce9e4ed5a65deb96ca58ed201a457e466129308e18f56bea4fe6686fffffffff,z 0x3e76ce60e4049568ccd31e028863f37476a35f7fab9b7a22a13a8f6b6c3006ede1d721fd3f729adb648712c1e3becad44fc56608a76a510fa3817963d9ac7c4de89c02ca001219d7eec9c30ee05a4aeab0bc7bb3fbb3533d592682b5770b2612b45eee447c29111ff44ae7373df7da9076a1acf70b2bfffff69c1fffffffffffffffff,z 0x196a77553b91f51275df1ed0fd9bee690e50abd8d22ac4723b63cda5bd6c4f81263b40d1fffffffffffffffff,z 0x11c4ec58582bbaf2e1c758301f4a8f14ba98d08b8b0f9e177be4b03e88b63f4bda2a321042dc4d17fffff,z 0xc235ad55f87b4e6f1457a6d16d7f58afa9a760923fc34bda0c84f0631a6c1b935c837ec8954e59efff,z 0x15d1dd391fd61bed6d76e1a0ae65597361e1b410cacabb93d7e075f273ca30626879e7f02929a3f49b024023e72b0f4ca692c9ffff1130f88ba3ffffd2a47cffffff,z 0x67a11f1ffa60b3fa5ffffffffffdd74f59ffffef8d06ce5483ffffffffffff,z 0x28512da4186c53d4535fffc7889ffff,(1,[0xa66b8468b9c2a86aceb9838bb8858de06c4d26db077f689e0dd31c2e9b7570e66cffbe0fbaab0aa5a30fec9e8eff6ce85c19ea6441503889afd2c971fa7e0faa216de49f739e7430c05acb8453a9dae65c47be5424d3a187b2a06680be436c02224b016bcc8270d987173876fcfe1f5f52c2c998916f428f044cea4e65e6f5ae125e6f2e3ca16caa9b5150e673d79a14689ff17b5d40acf9a1b8d0ce52a4e5443fa13e1cc3a19c783b19b457c4045c8c6a4513373b6073930460cf6e08438c8b00178b10b379455d333913862d0d437c35e6441982154a140fcd44d2d299c65e848cc89ae1890382dd04c664a99bbe2e6bd2194b306395167738cbe4797fffffffffffffffd5d01fff,0xfbcece73d13d9155f943f845112bc4790f991efc39b0f39e6c03fffff]),z 0x33711f2b9c237748904cdf369f00569f0b945c8072718f54248cdfdedfabdae546efadf2f86bc304e365e2ccf5bfe31af7bdab2bd1df9ac3c936d52bbd57f7109ed34ad865b3dfd15a27cf64780fe9b73cc1ffff76cd250c175ffffffffffffffff,z 0x6650a5e7592aaa3f644b38ed62b9a7b8515eae6e7f8e573325f17e3f1b350cc470971fb8676dbfe1df19748db10c7399c4ad272a62849a5948f502ce7baec79b69a30fa6ef5ef7ff823e7e0a808a3d404ef3d3fd9225f9ffffffff,z 0x2f62c9189d3ca74a6d184603a441fa46fffffffffe87fffffffffffffffffffffffffffffffff,z 0x2280e6e43786323eec4655f85dbe8cbf9ae2c727cc60bd51bea062193a62ef79cfc83bba58004cd6e9d3ea159b94fdd78ae88cc52a354a1015d498af74bda5a9879f2a939273993511ee86cf6b9dbc97baee05244dd1b6d78387c55462b90113cb0349ee0ce7454196b0098a6907df83d94568a623d9cb0a7cf1f4fa4f9b58d2e803ca3ffed14c0ee3ff9006111ffffffffff,z 0xb8f5233095578173734646896bf22073fb9a5c52f49b498cd5a6bd586b856cfb2e700be894c56fc0439b8cbf0175db87bd0509c3c05baed356f33fdbecca6b494840fd479a02a1f38716779cdddae57bf9e90604bf2e5e7b5e779b0d7ffffff,z 0x424e7a22f5467fef4a757bf7ca77a5ddcfd657c16446802db7b65d000d5badf43e9fb9a14f8f11d339c933650008d50bf3c54798ce8367ffd8663ff,z 0x58e71b0da9a98ddf0261b5a86704bf92e07e07d4d5defa3bdccc0b5843ecbbbf2fd8d0a73b344ba1bca21cac30379ea88487d192de1ccf7f43c3fffffffff,z 0x20ba93cdf7f8d1e34c3cea7f0592ccd0152b380ac2a3c01bf9d385284f664d8a63080892e30c5d5101baca207fce52b8f3069938c259535906f1f4a2f6c60e12340ef51f97dd8a29b89f823ff,z 0xac5b824283d9308faa44eecaa1fc39ee0b963a7b1054db2b8300ab3f64b02725a27e12aa48949e74cddb3e5780c2b2975cd49106dbc8f3621c8c1c1bfd55c376e911ecaa451bc23aa3114dbb05aedae7103ccc82d5d50c004d0f01cccc1e07045ef6e3bfad7e7fcaff,z 0x94662a8874c054bf7658f3e681445d745f1043ffaf55e9d4f48c993f9a1746143352a016d2e18c2dbfbd32cd494e59efff,z 0xb13828fba84939cca1f1fc34f8a3a1ccaa76850a955be2cc918fe0b134fc2619854dd5628c16538e4119bfe44cbcfbb2f228d374630f1fff,z 0x194a41bf1975cfa1dec7b0bf4273a8c734f17ff,z 0x58639519c5e81ff8e68f28b25c24a8f3750b1e563d74f932cd923511c4f0179fa96e427fde972f7805c8ac1fb2fc87847f5f86df0a88d55a59bb7a8c1fbff09acde350d94c8951aa813eefb5ceb7e31b9533a849caad505010bb41087240b0c2b9d37ead5c98157a4713a1d56125f3c867ac6fa912401aeacb6b5fb65e051d1c363d80bfb1baa562ed1edfa8e6db2297bb3f69f50f04ed96d66baf7fbaecd110e2e46b92da97f0a762a46e528e18d55afb167ff30e2ac0b599d23a053c6e863e7df019e264c1d244acd3083f715d268e8f08bd84e81f24df04b9267e3771fa7ffffffffff7b0f3ffffff,z 0xa4de554cc74ffffe2528fb5f628e75bbd17d5643d61e8003650f2249b3d7d71d5baca74e6b7ba6b0225ac05fe54b55a40295460f6dfa2a8164c056238b5d501fd85fff9e837f,z 0x1ca4252c7b5d37cd9dd791ce9348f56e2cb76d2d224673f8e2b476b00c6074ca883e7ca3fba186b2ec86cff42769d2caa694e6c343233374f9e95f66bac30a2764635992fa47699176fc1cab29947e4c25c269fd17e0c6a0a43ace2d100d338190ee36e6f07f,z 0x1bde174a6334437dd1b59fac79df8c09c4e277984f962316f70963537a4d21d47f,(13,[0x0]),z 0x5d3e852e8f8e826719daf3953ce620493741adf01fde1f9aa74e1fdce845fc08eac30f591b8a373c9087c036bc15863c943c5263,z 0x20a6cf3cca46c6c72d869867510e798533924a64523e3cf53a6f091e2dde8b73,z 0x1b3a0d3d58087e1c19e8be289f7da68b2eeec03522059db5fb2bc845096e6b5bee95cf5e621ac783,z 0xbadf8ae1bf4f45026755aedabda9937455586e15c5ee393b357d73e61dd85221fdd8dc42fb063,z 0x6ba8a6241915eecff032a4e7db1c32ffd00207f8314104bc12cb6248b39d73c51b9e25b9497728238f28ecfe37e1172e79e0dde0d95045ca1925d09f8c3386dab,z 0xba8b4125a71867b0d0140e792fcefaffe0fd7b519d5355e416209b7e1f0e375a1b4ef1b,z 0x2fa826b8602f268eb770cbe6879645fcc37a13d7c10af2b943588dd26c547457251ffff5f72d9db,z 0x1e47e3f9a67036769949c841b0125a1d7e9e8bd8175f8b87cbc04d827ab3c97c15f7a77e6bb3,z 0x381090eb451a59b4d3b2e4b8a4f2b67e0e9358bd6972a7c89bcd50e8ecad1b3c668ceb9dd25272a6dfc61003b39d6ad4863]
def cert13 : List (ℕ × List ℕ) := [z 0x7ff59a872dbd20f4de1364d452123dbe10702693e2e6e0abffffffffffffffffffffffffffffffffffffffea637f71860481ffffffffffffffffffff9b5d91b2527fbd4c345607,z 0x1ecec67f8552b8b1151b2c66a0da144676fa7cd0fb5cd906b4e01ba2e57af05fc9cef7daecbf9e4a4b577fa474b,z 0x3fd068eccec76fd106ee1e01455965bd9f5ffcff369462d17cafb70d6e308a434690d263a4993792ff96dd11aabfeb1a8c45f9e51b67fffffd82cac9ffffffffffffff91f83fffffffff,z 0xac3c1685c453e18d03bc83233b81742cace306578771305c59c3917cd78182ad6a23899f0356ea8ff08ebf79e3a37a00d21dc65629c820315be27516af757f3b0785e6a3fab8a5d479e6ba9c568775b3,z 0x2106115f6bbfffffffffffff7c14a8a466d9fffffffffffffffffffffde709c59a5cb3a002cd7,z 0x63396bbc9194588bfffffffffffffea20f882615e7ffc989a45f681530b07e59a5ffee93fffff83fffffffffffffffffffffffffffffffffffffffffffff,z 0x66ec38bb854c1db256eef22c55c8f67409d493dd84c51ef226245884069fbbefd47d1e5de7ac75549bb19826677714a007aa07bd77964c2abd356df480e7db55f107493d072f725f5b301d5bffffa474b,z 0x3e7d920c8b521f13abe165db942fdabe2b32dd3ffffffffffec4380c7ffffd22f9fff,z 0xeca622081e9859e7170ee5898255e0bfffff7fe9b4fca42bef9605a70944ee152cdf4c90fc06dd98743a175b64f1c4ef52f1a71516919b95d86664001ba27,z 0x1c2b1518e5a2d8daac4026058114dcf8f02027de6983fff35e4bea815ffffffffed6662d2d4fffffffffffffffffffffffffffffffffffffffffffff,z 0x3aa0fccf00851c374e15da40d55e66b0a8a1c4eeaba8f5be0a412d0556aada0b0e28012dbe9e4b14521a59107b74515583f418054a367efffff0c367,z 0x209107839d3039a04f855d99e0225150f6a5044b3f1f78ef2da8a16a3ebfa60da2362a57c0668a44997160936da45fccb7e309b5bd6c33f6ded3bc6a9c80eb2940fc4894ef503beab5bfee702ab14a7b627d1eece3c2125ce3,z 0xee512e597f8ab09d27e561abc9b87096e9f211b1c7e94ee923a555266cd6b75ce7538cd6bff919b7f9cebd6c16bd78746726f3ffffffffffffffffffffffffffffffffffffffff,z 0x32c86540f010d47328d833961034d34a0d356f1fc8266b37fed917d916949662455a959a3199ee563462e8ff511094496c9b0c699a057929ca86aa3eb308328f56775b3,z 0x12f2e2ece49a069721040eeed2e8577f6e4ef9f80b500aa7ae8af62c2649da7ad5492898a5633d00ede64a2002e21d7b741368aa82b3087a2a1e9ff3c82c3fffff,z 0x2e5b468aed769c7aec902727cc94e15e240e5bc91a09e375a76706d1f77bea15381fea18b400c7e4167217ce7ef65ac16e5fb,z 0x635fec1ac2f898e598ccbc920657bdd207a0fead8fffe7e19914c93cd16149339a5be198f1a376922fdf8b7906ec8343488374e867b141f0d6c7f8be3925ae83ccac769c9026317ffffffffffa525b7d7cc605ff,z 0x4c0e8c5f8f6153a0ffbd6afb5697bc002c6a1eff056f381c394b7d467f526c9719bf3aa0253112ee0d4b5ba248cff57905bf136e1bf82485bdcef61029c35c8a9714360737c60694c7ba393042415cb4acff870605ec47f45244c8cf3f74807,z 0x585d43461617b000038a9bfd97c0b25a885bba798092bb9a1bd9d77475cb8ff6cef247a745156fa47d77bfffffffffffd20cff,z 0x117a43865fa8cb77ffd567af3bb50d8e4e652e80dd598fa609aa5ac2646d3096ef8ff0f8fe9e60f8d2ff6a9c3cb60d7c8e7131d90302e4379f542d38a1139d2b55b69c526306690be6c7a9f449316c39fe730d9cce348b2eeba7dc50e4c380c598de33fff897ef25fffffffd331b,z 0x33939415a10ca8c85bea482923ec1cd5fe9b98147e236edd1aa3bdad69ddee7f613ca8a0ec73cd29e41cbb93216d4c6e2ba529531c8139851d844b431dbfdfa1abd81f34ef218802fe94f1fffffff,z 0x14aa5a287c9b0669f18215068302d573d466352621c6af1e6a9b0fa68cebfecd6bcc1885cf7b3f6b6415a3750ff132aa8a4d5ad83,z 0x51456e809b32554ff0fe31cbe7fabebe23b00513539a571fe7756e1a9b656c53057d57cdfecc4d2a471bbc4934f2b6db1d4c3435bedbea5503c4d948b703bf274c6e932a7cfff2db18d7ea64f420bbe90fe348bf672d705587ffffffffffc42643badf8b,z 0x85ea31de07cb59035df74dd6e05871b88e7a0632e4bd0412b7d136a917f1178191ebc1f6443904084dcf1712c6b5dae619a486b7f26a9a7f7ad6166cee77e4d16961cf8cc3ea097cadbeff405c928f0cd64d03e2237b88cdbb3634adcacf066f811f2e4dfc93bb6c7b784129b4825a89736a576eb64a6abf6685b91a6feb743d2fcf03b1f4fa6ceba1317dc53a0f6d1d7,z 0x1017bde2a8140e66a769843ddd91a025508ca2a49c6a8f9d9cb74e99d7b512cc3b3373e4dd0c55c7840882a25ab91bf9aa6744ca237229c62039fd73eecbef097112fcf9cbf58c18ab4bf27b3736c7823aed003f4be6f6afe1ab44a9cb86b8792dfe5dcf72e6421acb262c99f63,z 0xb59060c8f5a46b3de4f96620a1a58507c1cca736f787a006f9399f4334458a5096a91b01ccfc766ae29045787d8cf03398e3aaa8ab3b3cf35cfd47c09a7d4f26225c5928bd6bc53ccf5ae540dea82bc0e3c6050e844f5dcf68cb68d25d5ce6ac857be5a52ac3facb9c222a266c884f90b2de01bf0bdb09d48f6fd8809131bf4c6ccee4ed51215350d84ddfc28d630261f063c51f3072c9f8b131f18ffe4c0fe2cb451c32fea0a25eeedf1f5586ac911ce55ccc9f61774a9097738890eebdddb21dad06ab42ca1cdf045fd71ea1c9f19fa95fd01d76373b4eb9052f162a4c193d42debef10c0f3409b,z 0xd4b8728788ba5f9f4dbdc235d86400e1718c5a0f08c18121f4cc9d2923cdd9c2f4704b158f840975a7f7ad1d206dbf3db5618ee85a5f2e6758fff1a5eb,z 0x1baa0846bdf33e555eda41a98ef6f5ef698da9b2c7c4dc5bb0ef6a7065f0bf2816e2e96b3d0b33a8976401fea5bc6013986dd94eefe1f13eb7eac702d563232e2c9bbe9cfa23ff,z 0xa424a3ef908071839deec8a70b851fd3b58b7cf4460813d1ef19bafaa13154eb7ef62abf7a56e6cac56d5a0622a5963f84744bb,z 0xcd8930f43a4fcd91727825baeccc1f0f582caf32fb491cd0328094643c46b379f31ba36258d2580679d74e6a785c5b69e99ccbafe4adeaf8101aea56f38cf49b8dafc1ef5b10cacc271d418ef50367defcfffffffff,z 0x3e131e0ee9e128a50d3c69a9231c1de3083ee2e3819212f0919a2d913ff5e73728bcac8bed3a1ebbf7a1a001d7b9863a6b0697d3b91d7830f2478155b3bd9fc1114f7c5778523e93dcdba284ebf7f53266064fe3ed192c5ffffffd93db2e2b9e6747,z 0xfebc669641d7a9310207b6feda7725baf74b9fac0d6e45be54e8ace8304fd216e2319dcc3211fcc7b2ced8d07c4a6de3463ab57d3ea87fb03c3c333b,z 0x3012e9fab468678688c46e4c5116990ce5e283f0a42affffffffffffff8ea7da4be8829f0bd2cd35319b3ffffffffffffff9aaa3fffffffffffffffffff,z 0x55ceae8a3b06302edd3f04275e91fa09ccbe06954b5ee004e8d0bb398b88c09906a3a2cda5c716daaf4afb4fe87ffffffffffffc3d08fffdc36ff,z 0x15a8073c5c381e6cc1694c47427ac7ae0f7290525be775a600e3ea15a2159e0d5ccf6d5c282ae89b19f42accff7530596d15f7e06fcb3f929373f7530f039f0ccd4e40590db7ffff8d7cb,z 0x13eac7de96abac171554baa8c9072abc910cd3cf69b1505f6287d116775b9df47f099407f7863cb269c1be13eebc6f5940d329c7a6faba27fb062677fa1d2bfffff8200b,z 0xb5b9b58dddcb16a2c0d760ac19923d3fddb093bc698163847dca4868257ff8b34f583ffffff84223fffffffffffffffffffffffffff,z 0x230ddacffffbff5f5861fffd75b37bfffffffffffffffffffff199fffff,z 0x93e2731d7fffe75d9576389960345affffd61a57fffffffffffffeefffffffffffffffffffffffffffffffff,z 0x8e67ef1c434550921befbd2fbffe85747ff4642cacb8cf78e7448d20b589785ae5a5535510096d06e2f302d49e76bbffbce485be87d0f9ae8d5e60fffffff20aa7,z 0x56a5bf1fd307ba5044c3ebea2705b0eae0a079dc1aabe006c50a4e1893d956c8901d5c32aa05035a6400388610f77cad69bda20400e8efe8bf3de93a7074023044865f7e392fe71183fa4d45124073,z 0x1862a113dfe4d2bb11c4ab25df81ed3bfffffffffef7b85e535d8fd323149bcf000ab39e3e8335507fe661ff33a3,z 0x8088500608d84491355fddbda67e37f47bf0e94f6fcb7d0335ed1806229d7d83a1d9b9834d0496e56da785c7a0dd8d9ffee06a6f6ec51a5d769bc87f0dfd68a2dec472903c24850da77b8230c79fec25072b793ee941dbf344a5fffffffffffd9dea214993252b407,z 0x8dbbfaa8cf0866b3f6fb1a8d3a07a2c38a5414d6e62f75ddf276aca64f494688d1baf6508e6a4b5522e2739bda87b6500e443397560cb9899f1c655326efe78679d7acdefbc2597d983091a0d33bda103f4ce10de31c86857cb3380a6b4bee14e5c7aecd44721cdd5cbf7826c248a47511906fff5c387,z 0x3a153803da112fd2dca53cf415d8ba0323f4e6b8327ffef5e940bf9c861b5f2bac62610c7b0b512f2ff00fd9025ff49196db965ef32f7f18665c1e4f0181e73,z 0xe2862ca589f18857e7f02e65e1d897492ebb2cc9ab476f4cf58640cea49682c3ee9063aa5b6259be5f62801d2d709c2a1daae2c182d481aa5dbd858768d0b2c8003ea0df86a57572a14903696d63e3d9a7ee7dfbb8c512d3c8986840a870ad0ced4aaec4cee10e1eae04a3d2edfff5c387,z 0x1eefe8c907165981ff4cf440c701f2c7e94a0fd60a80c8c4f377ba352da924b83cec819a8e61287a8663f164b06a550c833f6565fffffffffffffffffffffffffffffffffffc3efffff,z 0x1fc4531b8f28cc0cc14e0155fa6a5a7f4bcf3f50558e1b2486cdf498594794c6780927b6d7f280a1d99576a454884f3d8b13e5d76b8f4a218ef12c0a990689f22a7bba8138039f7e97c4296ee00be6fa93a26b478e6f27e1c0d7a1bf8dc4190492037,z 0x6fa0993423c066cea788117d979d49858c6dd0fb24c29dffffffffffffffffffffffffffffc705d3c1f6df8fc971feffffff67008fa57ffffffffffffffffffffffffffff,z 0x46870a75beca7c29e7aab39b42138effa495886d86f10737013530b23d1f3f4e94a225b6c4f8aee1380fc3e209bc9357d045cc411a006ff93c1a950d8af4d467383948242880da288265688d3aaad753ebf55cbbad7e970111b871552c61695008bad78927e218b94c56d3d7a3bfbb78dfeddcfc4b75770c4771213d36946a3f8e9621cbea898d178a384d3107affffefea8e0490c77fc6039b51ffff,z 0x12ea79e40a77a8f77c3e19e27aaf21fcb5e5d242c1e1f3c214108586c06937599592fdba22aa8b79c48b81100476d8d141859759ac6757b405d7fffffffffffffff26767,(1,[0x508f4ca088d32ccc48c95a588853d0ec42b5aea5732bf0880fd2716d096fbd3b3939736d023f1834ffa3949166e5b92bfb3acbfd23b75b221a75936cacb791613cdbbd73e5f72a6498fe677929646fd1ab66607d975c5a6b2b5089cb9a207a1e5ea8851e00632b634e8bc3497ade0458f417a58aabdbec4e89ea9350f7aa46d12ad8f4c777865f2afb49046e63e9bc34659c02b4fd3f824994b91185aefb3e3736fb648ae4ac652afd75c3f25fea183be6d7df56ba9b7a3faed84f27ffffffffffffcd2f8daa7fafb3713fffffff,0x9ff458bc47d5d3135ab564dd4faf3b86a6a4ec9feeff2b33078ef7bc7ef131e609094df6857ba0750f8f88e7bffff]),z 0x18eaebbd0bb9307d558f2fbfaeb85ddcc40543a8cefbcf911d2ebaaf40856ebaea2a4c19cf2f8ebc3748ad35c3c90396ec80fae216bc537da9f49795add8101768ee86101d69989dca157c309bf819eb,z 0x819b5e24d7ba4963e47f36ae6bb2fd85cf41ec71787874eab0ad2f45291bf8368be3ecea589066e62fd40fc3b827f2d04dd5d27ca1c99dc2a698ffeafde566949fe841b424942135162f1a7c3269b992975bcbb21569f3b5b232c6bae49ee0bf65a57533085666586e0def70213cd43be87610ef7cc62dfba91e8cdfb98b347a1c82da949ddff14dff47e6bed5a8d71e920006bacabbeff539c8f9dc90e7634e7b197012e076e9863143133c2128a87ff1fbc2c40cf5ff,z 0x179063f34ff3318cc8e6efa632fce1c9a5d3cf08a6e5629ae5ca5f3c7840a7e0fdfe845ac5a6fdf947ebfd1ea05bc09b7c2ac70197,z 0x47aeacf227f8f0212355080047213fa62d97501c87656ad9498f9bc6544e899fd640ffe60d9b128d02ae75d9af6efc5f0dc07fff1a5eb,z 0x3087d9699f8731cd31c2821c144664ff7abed22f561c21a4892d5a6605f43969a2924481af28c4c5cac70092402c4a08ab,z 0xe3a66a16b6707d417a2f6ffabaa5249b954667110c8049000dfad7b31ed53fe7e889dc8215cb210edf1e7f503d0b58768053a7d96a139caf14d9304fb45d4e9533,z 0x1cf4274bd7eeb77afc48ada5ed9eb8a565e0ff095141b319470b095a1bb3a14d2f4e8b597548ba70f7fb2af4f496a1b2902328f4b62bc14aa4cf05fffdb333,z 0xd6855f9e4f454b664e523e9c1449105d5baf8c335d1ae6fd3e6c1a9a975a9eca06159457fbacef0555534671999a57fffffffffffe54597,z 0x1977d9784c5346f7c5ab8f99ad76cf2b3d1c57eadb2778a856607b031851df0d3c4bd27a74a8857b82ad3f6f499b3b890aef0adc7f362f34527d0bb,z 0x27e80515dd1c0233dc16cb0c5febd5e64bedfef676a3feea1ed03f554f0187b84a2259d67ffa5407d53149cb9d43143aa202851263be9345e6d4435dcb,(1,[0x1e6cc391aa876350bd3783ecfed6ecf5986fcd912021194bf3d10ab7471f04d85651501c1106a87af7a543629620579ac5797edd8fd3e7ab149aa9c3c1dd8486c1ec8fcdac55b06f6e35009ea6576f9ef0680126f3285ca41c41e8d733fc22ae35035dd65a24e3574dbff7246d3511c084b4772ad2e8fcbe1e0d438bead1865d7e29950cb4065344388113587c1f5cd6711b3aea4fbcee634a1737603c6f97dc94fa5c6d2f15f18e9e62f7d798a7481645b6d55feceb1d16f11bb0e98503a987f79341f3b33701e16eea8c20c4ebf9350e6a8215eea6dd943328d7501a47f3678a0fd6fa17f254aa6151d6fd06b814fc16983bead07dfbbbc60198ce788d8662cb34c05dfd1c85c7e3887a32f82058d41ffffffffffecf1c2d6d5c80603ef03ffff,0x163cfcd50605fefa743bfef63bcb2fce7dfa6fa011e4b2083f10895c7d86d6f95edf8201d3c51372b9b66b4b0365e1264b974b1f25db09caacbe9da8326dbfee9e031c10f6fa7510e9f6644a04cb425fbf0981da78e26075ca66aaf3df39457f5496232e58926f634c7a70926a020eb963d299fffff]),z 0x15e917a178bf35c7d42ee015197f0c4267bbea80731fa86ed2694bf8d160d10d1111a2e4f7a518fba1dbc6423e8fded161d9502650028c845f6319841d535af7d5c574a4ed1bac0bc38d349337fde6b35f91a00bb9f8dffd31ee9485b47fc553f1dfd2967fffffffffffffffffffffffffffffffff,z 0xcc14a9628fbcf81dbe1dcde19a38cb2b23c55cd1f61d554ae24b4fa1e600a66c5b6eff84a37675f411f95ac70db2080c381d083af3a2e5f6eb0e1bfffffffffff,z 0x30f57f1b1d2ff1ebc6b93ab1af770332fefebb367633fb35ce4c3107deab205c72e6bbaad851cc45240099baef50989d637b630fc07fff,(1,[0x24cc31a4fe5a0745587de098aa64a83df5b3c8bbe3a9f5cbe3e4d2ea452a0edaa172c46e970200b1012a38cd261fe7c8e7268771b63d4edc83b591c0a62157105522c2f5838391a1cb7d44a6f3345c3444e928d05b996372fbb1c9801480f79711670a5aa48deac56f0cb2c03c6c2cbc8a1f0731eb6b556f569b49515964d422a946c7bbad04aca9ae3f8aa5e58fda5a0e88f4ed61c9b103207be2322c9d01046ca29f5e8f74473754611791b2c0f5847290dc09f9d3e8f121a4cc97319fe48c9595f9a32035aed259b0693141a072925ebb7550533cb4eeb637d2ce49e0930a661bb01d0f75ffff477957a1346799d39336cfafe507fff,0x510e5679e252e9db0c55a962281d9fa841e71d145b8a4d606d7da8bcee76bfe4037bb80df0b36614e29004116c2694e9cd74e854c2ca1239b1c1b864a006f1e7923c91a52e349eea391bf6008ea00eafa7e191cce7e3faaef7486bf060a253a656fd40ab80f2e54d0b50507ca416107d5741ce2d594e727aa88ffff]),(1,[0x6f21567d6fdc1f8f37ebb024c24442aa99ad60aedf3005a9c19342a8364cc89ed547e7c78974194eafebbc3b0828bd2c4d5c35752a9317b656b0ddb3d818ebe306a1b443348277c47138ce450b869d8379c27c98ff4ba9d59748025ef32fce113e9ff91afea65bf562de26a52c888d2797a8c2f63644a4dee09480cc4461d600858433c5f779b600445e3add6f91b82cc15eee8ff998bc49ddf7980e1fd46734e7b2f4f9845f3ca7d59dc1a7cce01814d4e8b3435798d6e8ed3543c085b37253ff1b2aa4e83b4442ac74485179090ddb3c725930829fe2c8878479a4e5559ecf041e6c94ed1e2484460bb940d520bf766510841f87ff7770236a3ffffc84348ffffffffffff,0x18ff099799cbb02bb585125b37ad7fdcce73628da23dbf0aea7b51ec705bca0fe3a9b765318be25f11d8963cdbcb79f682ac9b6a745f03c43a4a682bb87e1fe0362959daeddaa2d58ae157468dd7e477ffae5c81f4db7648166c8a3c81eb5f972108af3c2a871359643abe7303af015b6bb131e9a264b049a952d5f65ba92358f21001786f962a76f81e2eee370ccb28866b5cadafd5c27b2a50f1bccfc3f60a5ebbc592f7d5d1c26c8d518378496a68ebef48507fe3e07fff]),z 0x1be30b5fb107215086ff13ac1e0ac7150408a6469f5aee503180ca0a2ae52f1047ee321581bece1938c7b3862ff6d3f0ee7834334aeb86498c2effffdbdf2dfba7c6d80f451ffffda365cbffffffffffffffffffffffffffffff1ceeffff,z 0x1bcb626ddbac39e08c477e646279b205dc7e60429dbb1b9b117978e2f58206762357703168671f8070574b61970858b7954703b0d8809644a2bb3117d09bfb8b0e6d6f37b4b93565c052a13f66437c7e532b6d348e06a6b1f470d9ed537bd1f63d9348bcc8b6e193cabe0eece361b73c84d72f47ec2e3d798f32cfb426393366e75c9e64accabc4c4cbf5f99fe2e95e916f2d6348b3b90744cb47ffffffb663ffffffffffff,z 0xbfbc105de58480be66761ebea35da88ea759763f3408a72e89e9473da87e41c107653ef8b0645ef36f597effc36854d3b4ab82201979d647cf9b55f03007138b1b1aed1c6df4d6f215e0399f1eb157970197efcd25d6a1f5ef01a78cc2870231620b777e6afa15763874767821f3d90f9c4369493e072b258123d3a9b3d999e69e7ff,z 0xa2ca7ff05e44fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4de4ffffffffff,z 0x2cb9d6ae3099fffffffffffffffffffffffffffffffffffffffd48302cffffffffff36347fffffffffffffffffffffffffffffffffffffffffffffffffffffffff,z 0x4b3aeac762a4b2b06f7cf6a0371b4c7ffd75d43ffffffffdbffffffff81ff723ffffffffffffffffffffffffffff,z 0x220b92bf3314f639f60fe75663f106a9e21e953dfdb7b80ab0c6d7ca2a275d2ca98e7eb70dcf8202b6f13c2d50f7b253563f02443cf4f3dcc4c6a9762ac5f97df01677ffffffffffffffffffff,z 0x121e620b631083530f0e2dc25bc7470db0893258db880f1fecd999512c533ae9d1e25b62ba70f17190f2f6644c4664a71a3f8e87621816dfe94ced88a776994634e51df8a2c7,z 0x8852121cef36cfffffffffffffe5501ec9fffffffffffffffffffffffffffff27fd7,z 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffff,z 0x41755bdc3f82b40cffed876f3be0c2f5003f892c62e5680956e78be83cf7136ba10d434b0517ffffffffffffffffffffffffff45e8fc0a7584e2ae9487860035b303da81fad90b530dffffffffffff,z 0x6280ced5ddf4c230244d7b161266ccb3a5560bcebc401e419380f253e12ebcdd4868fe078dd2d0a69c216fbae2d3577dc33571e2893ffff4056033ff0b487,z 0x21aa556b60d7968a81dda6caa9f8ca09e42be6d661502ccfe14c0607b1a714de5a3d799553782e5c6b027ef5025a600279e949683e9c2b3ff47a9b1c36aa0c2c9af83,z 0x7165eda0352dda78ee403b680830b26380e84825c48eea10e2c8adfd980daae27837e3cd96c30d53a95613c117308f589d385ef2348bd5f5e0732b682aac6be6affe6a4bbd8909e9bf17493b255f8b4e9f550e8cf450463fc32965c9b519593,z 0x4974928ac3372d945fd3161e1907760c8b9092bd532d52b4c68c363a972ddbbafffc6c858ac0c25efa3f7f882342ccfb5a11c72f6d1432e60cebf1c3d15f6fed6af45bc925ac9831f976e7c81727fd1ffffff,z 0x13477560c3f4978120a455b6c08538cced39e6ccc852fa4b632c7a9f45f647f60bfa0ec957f6130310f61767a5e831691dea3c5452d7b3b5bdef9aef7a2dd0c52321cdf697fa6a71f97e2f63d49606ee421d0f56565f880efd6f1c5bb6df0fc39739f5ae0a1b94bb663bd1897a868d8a7d14842514c07f6a865ab150e90476f0d73b3d3ecd9d7a1b31602ce84266394c819ea8bdd10873ffff4e1ef835521efb20aacb147ce9ca1ffffff,z 0x10ef45aa11a72e9d427e45d000028e986c9ffffffffffffffffffffff70319b6ffc268d3967e003fffffffffffd30abc2078bebcb007b0fbec9fffffb6d43ffffffffffffffffff,z 0x168949fc75ed510202192c8c7f22183ed86fe9bd8f8e86bcb74b62a4bb7be01e848d529b8e78697269764f0e7a71bfffeed5dd9a39effffd824d705bffff5451dd715bffffffffffffffffffffffff,z 0xdc10b94f55e791e2eeb3f3648162b305b9b82d3d2103f87a14ce11512dfea275c0c01d5c653b7948b2f908cad5fc40eac0340bfb74d904730c4aadec84ac386fffffffffffffff,z 0x9c0ef0849fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6786c33fffffffffffff9b523fffffffffffffffffff,z 0x395707a369edf6e0747c3a50af8d4afd65f78e7c01e2ea8d9689af2170c82589a74a2f5c835d0bf0bf728232d94e7a882bc776d4eba9b616f3d4ec63463901fc207f76038cd135b683cf121e5e8d4dc3058dc247005f4eb0568b0ef3fe07a269bdca6a0fff1bdd7923fffffffff,z 0x9c043b2ca2cc78a884fe8ee8a51a3c204aa668922191b1cef10b69dfb7e0101a2cb838c5e03371e27935ba4b770d06c3ca7467134e45d9b3182a6f2609f8f5a7ab607898122d28ea7fa45dd9ae18d194193c84a89caffff,z 0x2061b565ba010e37eb744e965b584cfb286552c2d2ed5202e7c8e677aa21b7864d1fb7f334239c85e3375b5ee9d0bbcaaec2eecc0014812a2f7e12cde2916fb7f2a3f7cce993a56d681c7a979fffe95825e313702d67eb6a81a8ffff,z 0x2d7df5f6a642bad3bfffbfee6fdfdde46c8c7fffffffffffb6b175cf7ffffffffffffffc9ecbbffffffffffffffffffffffa9133ffffffffff,z 0xd2535f5113f77300345120617008fffffbd4b9cb541e1a48dd871257fffffffffe450c4d7b74c62333934ffffe720ef2cfffffffffffffffff,z 0x92c0da1112d25f5e0fc02d482c482b63768184e150ccfe2ef897a63baf4dd635656f0fbdf5d9931a63288488ea7c5ef4b9f93a14ab0767da166eda63ffffffffac4bdb801ffff,z 0x1a4a641bffffffffffffffffff0fa0fefffffffd0cfabd1fffffffffffffffffdd9be3fffffffffffffffffffffc0ffffffffffffffffffffffffffffff,z 0x6d8442c521a3697b0891dd2c8ca38092a3606e92dfcebb20b6e125f3f4279d12ec44185954e4e74baaa8472ad3a12817bf0ad189e1d6ebb1dbe93e5fff281b3bbd9c0ce974244c7fab191ffffd7fffffffffffffffff,z 0xb048f1779a585a438d6ebd20b6f41bcd43b698b4d5cd8ee1a0a674626832d8b2e827ffffffffffffa1fe7c441440c17b768ce9556fbe4fffffffff,z 0x2ad5bce5c86a2e4feb2148a313a2bb440c3bdbdb4da455c9caf7de95b3c6aba3e6fc413c9b5b06d079d43c3ffb115451b089aecc15f72a43a6c64dcb3fed70e78727049b43d908d5d4c5c4ee2f7315904dd19d7ba4519720aa985bea9b7bd918ac565bffffffff,z 0x1a2088a679a0f4382a3e93ac9587ce879593b49d7888debfe1fb977719694c31df3681c0743470674dc9e0f801ec94ce8ffff,z 0x8ea953add97403ed53c3df54a88c443b27e206c50264d856398022dafad132e36f603c1fe57d67b85f3d8e1b6c5d6d6927cecbffffffffffff,z 0x238f83cf70813eeb100da896bbebd41fa1ee59b19afcaa9550b1317d92839902e9faa9d8c469c38e61776296004ba5be61b56a014cbf048e6d5b3bc50ac2964869872f8eab49b5d27609dd33421e9b99a25120445eac10ffa13d5c1e41e3f4a80505be755af5d6d7bfeb34ac8a59e0911e7c51fffbeabc8167d33e23800b3fd9fed49452f9fffffffb3abe8ffffcd8cffffffffff98bffffffffffff,z 0x2a4be20b277448d1f430bfb59e84c896e2357bb429a0e6b1fa833e5c5a39aba61fdb3c4d539e3f6313973aee33d2b9c52ffffffff,z 0x1d2f1ef0ec1112a1d67f94d623da0b3c0be21362d7ae487dd6bfad0eef0b2c5882f0d6a5568c6b68389725515fff,z 0x2b728e7201b4a49143e44c0a54e576a400571eda5a60cd96766205b8d67a2e2c6fc5c2807536bc93e149a82502daa16e9627187a768eabede79851870d7aa693a546e13e9e5f28534116e453be0787b55e087732ead295a42d9781b5b1ff21816ca2800ac302d5f36399baca37867c28d2d4e9796004fcaabb6610017f0e3bad6875ae0f90e3b24e92a5219b84af0ed96dd6ae8823d1a49d3e57c84ef017da66c313006b5e85632c0340a6eb19e1ebbe05b60e6756715334ffcbee20ca756f5a91d7dc82de979a836ccd2210a88a46439eccde3ab88e45c228f9d99e92a1188bfde9b9668ec8dfffc4ee3f8ff13401fc7ff,z 0x780a8df81cf9d69408f0dc7e13b374726d85b952c89ba1505ea8ac49ec89dd3d7b4590ea2b8606a324cb15fb05b3604ee01f17aad3d86c03fff,z 0x219d98369796b40061049dd0aefc349b7119e925d282e694a23b84893dfccf6a0d6b42ae2fc791fe85b8257a8d0f674619595e73876d145c41e6aa33a2e00da8df6a99727567a18f01fa62766293df6c33281fffffff,z 0x9f395283438f3ba503da2eca4d22ad2fcdd5babd939329df6e6478d6fda127ef7aeabf4cdf0674999064f335e56e13ec39f1eabb176a60e387a3d047a2d46b4549ec211e1c078aa2e58a03275537f42afbf0386278a8d697c6297a55f9d40c76638b94a0469c29b8b66f8bec70056a7c02613587ff354cfdc07ffffff5e31ffffffffffffffffffff,z 0x58de356b45b5d692e1eba5557d33a7c3ac0412441bfd8d7f079eab6237358af177af1a9122ec0a442970397376b5ff44babe019b50000b33336352d57d9101d15ccfa4c813bec08c5fdc297ff,z 0x1a285eca84850a005cb59803a00cc7939816b08ecd3813debd392a0b21973f880b7d2ba941837b5067176cf1bff0bb172f7cd2e0dd3e15aa6c96257823b2a9d05a66a05f848f930a56a2fff,z 0xe73c7d36d737472a2d8f0c9b371403075685f2ae1a9f4a671931e30c19378352c0edb06377c1ad3c42c1f490c4ab3c4106a897f25259ef89a0a543ff,z 0x2c3acba30079a9aac886efc63724cca4b7aff9c57b4f20d2ffd81917444ac181c158b46aea0d275c73e0a832c4b1801e75d6b0d979fff,z 0x1275dbbfbe0afad1595237e0204cb3c9164730ec595839a7d725cb7ba9e53b5db499cfa3a111e0abfe37dd3714a05ed4679e0a9efef4fe0a737201e0e688a7e64102eda829129856ce97a3dd201a36cac9845916a301bfee4d4f0816e7ffffff,z 0x42cf569d7db51c5e39f95c184bf2a0a0170ef0c71e1c367235601a17c85b2959a2a241ffffb2839cffffffffffffcb757ffffa289fff,z 0xcf3be21adda0c2fb9558b61d8e5b03023119ffff,(1,[0x291cbe86fdf1a97736b3e2f7e6f9055ea4b00addd1b25cb1cdd0baf177f671bafcba2df34c7e2de06e26ee5a596cc48aa89e89fb940ba690444534706471880ac49842293696bf181e6f451c220df1d61070dd674cc107d007e88753bf8b677dbcd6b5aa8c9640f1a08af159d85932d2c7ada4dd543641571fc63594493eff6ecc58a71d502aa7e0dad09644a36aa227aa83019842d61b1b50420e67d5e7568c81c2d1bf94578bb0af71906a48da678990430e15b3cb0183c7d88523f23f93554efefffffffff718bfbe6d1de7628a3470baaeb39c2152d39cff0c9885cfeaeb96ade90ec0290f0cd781fff,0x1dcb69726958bbc3320896c513df9659bba52431ad7714dcd4bbb6ff02bf9c314a01c46129295a6075ee704137090cc27a5fa86a33dfe33b797b5335544177d9eb2f4b11e15abf0582f2894759b9a334cb633c12b4062fa5799418c7139e015967e7a65ca0b86234df06b031a9d002be34826b73c4c07a72c0121f04bac5569d869543fc2e8462b59cb351b78bc170f8b3fffffffffffff]),z 0x2a24225522cde8e20ee07de973f0ea68be57aed7042a18bc2a611cbf91827c01a2ba5e64b2d3e659fa77b4d300026b92096cf0f5226846ff8b62005b269dda98de4c6c74678d9f5a0e022b8c0bbc2a23981f142516da60b7e4def11cb241d60adb46d2af86dffe4dace05cc384037b23e4b430f81d8c3a9129ac10d23e8b0c696cab10d43228ff766654343d744a83785d668fcdc74513bb59ca2cde948f90d8e728a918628a2c6a784688a4c479270b172335d64b9d5eb5c8f4502a5c5af4a7f505daeb06f514c3fbe63dcfb34566d48b3568347ed4d1d58f6276bb3549772b5ee03790bb583d15b952f091af13153f3753f0de8691c226ed8c459001d4f495a8339f665b67fee1fffff,z 0x4e34b106a04c643176fcc98d277c94ddcd07cfae8306b6eac2b1eec79f9c2ba0b59b1ddeface364160d77a2f6d88944c791faf77bee88b0e6947903e7f55fa1392e2ec61dbdd4aa4eab06c325722bc01aaf2dfdad4a7d42f67bb4ed19f359008716a54f27b21a118a2fe3138ce733c28ef90e849c7f57ff5c3fe6b1fff,z 0x122c1c604b61f057b89b28fd95707cfa71badcd2a6c0be52751120b19c53abaa0b1d62b0db096c067e6d84bd2afa80c91df11cbf7ea3eab2117143db2f20b923c4eddea7f6695bf048860a1a8445866949c392a291c3965eb0844984bd77c5ea4a99d1ec0710504c171b61698188b938a4c7b9720d34cc12cc9a45192e4a9f6936b077eec2d8fffc4afa4d1e8e05c8996935fef13fffffffffffffffffffd0fffff,z 0x6502718950e1a234a84c463a5fcf97fa5f0ba10aa0f138bfc1dcd16a261f8c25f1dd27fa8ad54194adaa173fdf36b9a3481a950d918a581501ec19151948c0d5a39d1d94178c4b959976e0628393669b20a93c2f8e83c62947fea8ef00fd51d335c7fc719d53562d1ebd622e8be5a5d074d79bac268c768debeef8310044b8800613939927ffffffffffffffffffffff,z 0x50ef601a5fc203a5211145b8f876d7be2583a8f2f7f2c91866ab49921fe2a55adf8c6ee32f4c253c2457bb4a39f7c9ffffffffffe343f203435d31b4f48fd7fffffa5e6638517ad01ada1afff,(1,[0x6af428fdf98fc1b4c3b479293cd876e0c6edbb2ea45f1be0b97414f39b86da3617f0b3c620ce180bb90e133145c0e3d858a043e14ec4d6e309469b6cbf65b69b5303617b54206cc439fdfbbf0ad66d9fdab5df994aaddbc6862db58d36615bafe2c776c7d719b2f5b4cad9a1623c1df2be204ed2c39e7b75f355764e81e2fdbfde7a3f9a820e24006782c79fea3497f2653ffffe7ca141420a7fffff600eacffffffffdc7509ffffffffffff,0x17940423a52112618c090729040597383bb1da5a1e7d733941e882a555d84e75c3a3f12fc4b3309b590acce3845ec51eca95b11b20c5c826d269e92d4eebf8bc27c0c37dcb2610d15fb026cd01e35eb507954fa6f4054d5923dd4b723791e3114073cb561e0d320cffa75dd01048ab988fbad00e7b147cc13a123fffffff]),z 0x296160f365128a1bb77175f9701d0521bd5f6a4335832ffdf23445a9710358c7d45d999218319a110b8ae7f1ce0e50d3734e72e09d7b5285372e9d966895f3865c325484d060109485ba0b507b826864b7aa5cdfb6705ee61dc891fa0bbd388e6bbaf7b883b392616dea70827b7180efce1dbd3528e32a22995ca7db88b9c101a48b4c850573e0ecb1caaf90b51bea908b3257a9e5521cb885dde06e9f904ca6a33add483cb1cb4f4c2f7bf341734ab70d1330803cefae6a5872388d06b4681c9da7fa1689c656a39ae7447fff,z 0x8a7ddef11bc5bee360301c60cc78e937331b7ecae321b64f2534d0ec7b5778d601da93b3789f50bf2e62148619374c1dbd8a5e3104c1ab1abc62fc3013124f7fb7a8ee22e077ac2757bd82c2c80de41310e670f9c5b280b7eedd2309672d19922651b2370c2ba65ad5cab5c008816f4766045fff,(1,[0x2dc2823a4293effb8ec5d7ca4577135783eccfa85ca3307ec96ca093f72d6751b80c2f9bad2dd6e2081d1d1c3ce72acbe9a3130272c24aa4026b08f5db50193d9e8d8babe5d5dd1b63594d3e126a3b0bb9999e94c2ec92d3cf0371ce1364f28289397644af86497dde6781d32ed517bbd4fabd6db9beb309a854ff706599a2402ca1cadbc23d6c9aa6ee9322514449e2efa6491a0f7396d5eeef4c109dd622500b69d233f084e4f368def5e3bb229ae5a4affaed0bf941fffff,0x1cba5485f7429356371badd0907733c0e2197dff8b3b89103bbd2348c56186ad890207fee54cfea8482cd47265aaa3365cd88e73390e8aec40a00df13e9072a1d7a022f7b633b8b5b743c48c3bfffe301fe70c9ffffe7cc0db67fff]),z 0x1d61f11e84cc7c834c126280c019453a9760a05b8179a5dea30d567ca641a71c7639037747bb95ab3de4c98ed66001b3773d5ab8ac3a544e8f4b3f94e911a1ec6825c0ae29e74aa24680caffc6135cef0dfc628160cfe76f0f6f4694f108f3eb758ec2e0d19a9884db948b1fc3203bda56ae60e827a2a1dfcfcf35f0ad73b3bb2c735c6348a04a9bead16766f245c02393b02dbbe49052bfaf20a5040e0b5f1669b63c13e82093a5ea3a3d118e385c458e85859ef8affff,(1,[0x46168606d6edec2637861eb6ad3d745516192998c03cdcac647382e28c6377d8b4be86d1adf46e99e8a9e5efcf95f8819f93c5b8342eefcfb7d0fe44f903293bad977a142ab3da2b397790de5323882d097dac8612115d1198c9fdac1c98a6a519b9a4dad9bf2fc64bbcc8617c69281ddaff22def0d4e6cd16c9d148780d7f0a1efbd075a00e0677efa56d639a98317317b75ced92351ad4b09b4c81bd7b9b4014411f3cc9aa36d2cc46eda4d1e9e5d2d1eb9d01577d890a3fffdd7504a642bfffffffebd39ffff,0x9623eff45fc2908fa1b95aee6ce0f958647d3ab3a3638f936d677eef6e4e14ea66dae00265314078114d2720b957ba933145742d11ff54123909ba381fab140c3c9264ba0fca8490b48f0552c10cddf1b8fdc5744ee10025acf9d6bc877f062595ca24d95fab7006129184c0a4b7932c183a15207238dd10d44a20c894fc3101fbb751c621763daf4651dd98967470b5d3cd8f6867fff]),z 0x103e6c1656075952c7282ddc7a3a1c279597c3232f08d0e61aa054b90365abd3251c54667a07e290fd563baad339b81dcbb40d632345ac0b55bea61e723f3bcd3068bd454596267baaf1bf48d5a4c745b496f9126b0d4ac2a5784e4398ce4a9ee9ec8e6a94963ba1e57c6a815564503b14db223da9c37e0081cbb7a6a8c5c62a10a730211b025c862e2072f0f784e753f4e0fd244a367154c99ded0c09ffffffff,z 0x196995db53bfeb288ff3bb66f3b507bb8da67f87192d4467cf8110038f8e35213d296b1f97abf7e8b84c47432c61fc48caadc471da382268bc28f7f31ce92ae1e327221978fcdb68acd7bf0ded176324803622dbc2b5db337efe7bdbd1c533e6a0dba7609938c9f58f33711e5293919619cb5299ff,z 0x2847e5c5ed29ef006a1a8ce456303e69e08520512e4d65b9825777d991eb6273d32423dc53ec697f2f6d465dab41e073c8b16b79e700cf96e614d6862cce6728afd65709286c6bd25ace1a1f7323d98d958f32f8108302c0e5e7259c5f71bf3146ee39fadf46b5509c2964b17e6ced48b06c70888e5c7b7e0979abddafa2e84db733d13b5791ee8b7558b813d360db184fd910b2adf4d49910234e344cd81dfbc89bfffc40a145d806fb4bc8787c82692f357c1ea512e14ca5430991e21ab37048c2d80ff1cdf781397407ffff,z 0x1be06668af39f231cc4000cfc015563f2953775508d0070813012db306956ec2cffb8fadea16955db5d2f0f1cb27b13019161f88b8a1ba0af71c46dc04b2a119c83bf98228b290e743fd906bf719f14254fbedbdbe81aae774132f3d1ab5cc396ae758638c89f4e8834b8965a035d91bd1bd7f895417cb2299e7fff,z 0x1946c6882967a5b53c75ea9c4080217962f657d8da47ffa860039052105913497b60680946d8d9096c1e3db6e98d669a99358486aa0a480239af3c991d231ea74976a6be3f32664fac55d7dd8f9f894ee6659061d5d259275278b191cab6aa87877ff,z 0xdcfe16d7af750cc2a02297856ebd59a82e358dcd25597f73c8225ae3f8c9fc136ccc7332d4096d3ab197edbeafebb5ff57d3cbd6185f6a053a7cf685a52457022ff7594fffff,(2,[0xc6ef633072768fb8fe6d6477d06c0bf0782e40aff0f0ec8e4eea424109e0a226eae48077363ac6747c86aeaccf33d9c1bb76e9761334dd64fbe1ff13b0b6e036e43f34c9a60188c1bb988a67a250f0ff9701ef72f0bfe88756a735500f2dec69ea05bc51cd0893ec0d54cff919a0df919061a1b800ebef398a54a0d3179e3f1538ca2e813ff920e6815f55ebecfc69f4283a75864601a237fd2a84cfb6b1d596b0765da0b5ca81574bbfd68e9fc69d1f809e7f6d5fefd250e1319c291a0ebaf8fcc57a2d5854637ad14ba7a499620c81506068799431da2c54369d75db8b2c47efb429589f984ba0fd7cb9f02bb0a8528b1c3d8cefe7177fba329337dc240d6880f99cbc57e8b83ffffffffff,0x15abc9de769b3a864a499fdcc7a3308206c8b3b47c69c7179134118cfccef8a77e480055d54900294684fd7214b575b84c362c042d13e526368693200b07d4d60946644714fec5a606e5785d69150891bc875705ed681fbafe05e4c600cd0fe3130b1718013a6c91d5e90758e41608303651246f102081fdffcdc3805b346b88c818c0950fb9f0ed9d5fca65a6f0af54651a3adb654356d4df38c4496575b1e671ed9531e8c9885e7e41414622ad4202a8bd4e323d9d40e9d403a9599dd2bffffff,0x991897473e161e8535873ce6266913d7eac6ecb8e43360aef28c75224774f8fc5e0e1a3d5fff4caac1770891e4b2e87c03b7855bf8db842a8d3e2c850e67df412faae5c2d5751a37a2b04d2a14202ace1c29b6e27adab9648005c58d50ff9fabc279c549ba1c0b4abfa7ddd4d5f7a78a35586e437cd6a059a5387dd458b6ebfffffffffffffffffffffffffffffffffff9400fff,0x7]),(1,[0x5cd893f40a2367fdda15c729eadec66a0d7938df3a9e0294c405105fc8a92f600f0623f9ab016a09fd770ab158c50e7bea6bbadb47ec1f2dd9a1b688f3bec325617c1b850a362a5ed85749f24c9bb81f143f74f0e2a535874da54ad851926a4f39ab6c12909c25a3f3423d245d44a6fa26d4f0d8adb7789c822b39babeb2fa650b85d35ae67759bdd9cf720e8ad12fdca216bdd11e4cc1f28f658f9c8b39509280785f7484b19efb10732e6f3a99fd4419686d960fe52775c49d97b02e5a8f0f66a6d89f6ef697803c904f30f77cea601206b85e87ef53beb4649bcd544e473a60689962b4e71d5e4041e072e81bc326fc8ea03a3b9536090723789ae832c4d50054e7ec2ba2d6ed516ac6691456421dcda7e246fe5f964658d827f684dd4843baa76d412e6127370fc049f2557e43214754b2b5250fa3ed9f039cbbe5cbc3e8f13f7246cdc511ffe2dd3f55725cf1aa89934fc31f4eefd96468be2c3d1569e4b7c2a0c59220f2ca0ce19b69ed352eae6fdc12b9a3d7cdf5120cda584be0e635bb92f6c2898c727346d3f5a3805060f8f14f26b7f46fe477ab6a6e19152d03a328037cdab787ab95cdc0d071a48cb3a41669ee1e38db0ce4a4dc75c8299869078c5878e0d66d525a4245577377d212a3a2bc81fff,0x90f12497648b6df99bb44e80d17e5d3126986e53eb959f6e49c581d282a27f45632b68ec5b9a8bddc553cb2dfd1bf91deada1d7b266aadff1c0ff4e87c6dd5563632c22a238d19d20b34f70f1c6d8672526e3ae4146c952c119173310a618fdcff22c57edea85f1a46c7207fff]),z 0x8dec983c460afaaad818a52e411682448c2e4de107a2f776c98318392b2ac224b57deea10f1487db5b28e5f8dc55dfa1fe9cb0789885386722948716b9485c57e75a993dd5bf9c4de6bd83fa110bd16359506444ca70e4beefdcb2fb2fd9041259bb8529f885346cffbaaff0be8315ea97ed288095747c066aeece576ae278f19d4aa92c0bebf9a857ac259ecbb3b8e829348e0ed1fb91a6e7e8c5c2478fddd955400e393e2f6cad68d5265f679ff0bf7587ca4803f517b039b11d54c163e7950ce58a4f9ed685281252dbb91d67758a2cedf30be9bcf0fe8ae4475611b2d1e3bbe7992c3de2a116fc2e8179760e312744363e1adec9b434e08e80bffffff,z 0x859caec6b0a480beae71b45548bd8b351001edb7c413d27db04a59501a7d363ee2dfc1b58bff9a02068a23c1300cad8cd382dd1426b51fff196d6d356e9cf08dc03ffffffffff,(14,[0xa3fc04e7775ef3659f2c00000]),z 0xb228d3a19a47245281eb7e75fd9c82925d6c301d8b374044bbfc88f44098fe9135da06efa8eda5bbfbd3f32b0496ad11cb9969c149ed364023fd67c581164f1c8798bd5e38b94eda1023ae826b3ed5cc39848de365f00337c3124cb23245b9f38d63c29e7cbd1a56a70bf0432a90c32b2b1682af13bc9b6e3567bfe399dced2674a582a2264e2a642e18f6fece6d04ac2c7fba12d073e7f3e496d6b26afffdcd23ffffff,z 0x1c783a23f9bc0a9e82e503142b4557beda93196a846cc9670dc9685760c10a25e3039d7aedd7f6ca355735474a94058c0bd373d99c058ae7d5eb5e03235b8275846bb6131ad418171d4fdd186fe5087b332ac8d522934590a2177aa17764e31a85dcdc67e3b81d009f2532f743ac91e7af3c807c57965a137386edbab553dbf53f8c3728084ed2184eef288ef5105ae1743660973653ef145ac8c8be71bdb828815677e2af9bec1a088c48d9e913e1ecc434889eadb0db04775dd0ab8f86fc5538713d78ee73767fc1745869c4237c7a8adfd9dd9ad98be41beb949591aae8b54cb7a80d7c5b5420b91ee83680a3469f171d24e1ff2c6778524ccbe7bff,z 0x1053bb31926be2004a211aeda22cde01b31b9d59ce091efc1da423e127f7abb8acd054bf882e95313c205647faceec283c80d7e940d8534661c31f6e9498ef6142bce0d8c1a53a4f495ab92f699863ec8a60ca894a1240220202321eaf8c63df82f9e019c43741b65d9866d338f4c724c82a96b7fffa8147f,z 0xb05f76241ddf3b9f8dceb0238b53e5d235f8ffa3c371377ae122a2d0dc7644beaa9a4858a48edd36b77030b268068d6f29644fa454e5b454810e31f64b4a14e8877bfc76f8c1d7625cf383f73acdffa99c7fffffff,z 0x4b9aa40e27f03fcaee416e5e064e7c17da575b296ec58b9af2efaf7ebdef62a158d45cdec5872ce58f54df05c1337cf71be56d6be83e482e3b5d53c4ad0c28c60ff3f30a61b2e7a97b3f3c0248fd226f7062eaf1bb08c4e390c95f7140c4440648fb1b4dcba38719fa8aff,z 0x8cf00647f09e14df1b8413074501e06d06bab41f8b1414e3fdb8156592d43581e39957a82e2d457fb55fd5f0564d4e2994a94ae4f1274f2690f49dc3aafe63f327f38021a202319a0a543ff,z 0x6433bb493f48d2449f67b6b6e435741cdb798f33f3ca6903f22d6050561fd01a8471833676dc32a964fd80edb204cf4a0c2add3493fe4f57528180623fc2d271a7d5f6c073d1c421fe13015fa3d8d995aa14f49ea3764bf1459c7f,z 0x1c2c55538c770f57ad370f3b72d81a8950315ee2660b257fff,(1,[0x214c9ebaf61602689e81d409caa8c494ca5419ca49e42425a2d48e6c5e0d2aa01044c396cc42dd6a5d4d0337a03715ab5f1f2179f60495b251140d6698f4d192954c46da9b9424f6b494cd74ef5da25dacf77698d662050e85d7293ec73270bc5b9190b9210afb91b29d7ebeb51879fd46e4c152fdaaa0af19ebede2d6857617356a78dd9c12b0763ad687f1a4c1f31846581cd53b3361158ef7cf884c06a1c4582e1308f1a2749696693b9fbd859d2112a4897dcb1e6852d0885cdea7ebf31d720ab8abbaa2822ec3541770347b75f1b9ad0430dd1257cb952980bba87ae9a1914260857c6dfa218bb64440089fadda71501645b8d81c65f6031ac892dacd481cfffff151cff,0x65dcbe21c313a3aa07efa44b161a0db01aa449f2b86f1b749a2448c558222da2b7bde80c6bdaf14b2da00f70fddd976ef4714fffffff]),z 0x99117470d72c1da801a603ed03f0d87f6fbea0a438927367df01cf0d95f0c29dbab2537254e32dfa30d4331d6040828fec985b2cdff83dffef91bbea01167dd18704cad26dc68945f9547c2989142a6e78e5dba93c791662e7d639e11897eea55038a4f8dffdeb186cf440e14ae7f927675b9644e6fbad90d69903c73145a17bab89b63989209b6a27fe5862bc087009c759f34d4056c81618918e57b35b0209d26057a577b35a1532f9487e037bd8adada470bdcb8423f8382703a4c1ee495af98c29485afb34038945cf6cbb0e629cf92f3527e4a4362619fb4e8c7f,z 0x11b0e5e1a8ec23194fc4a4b837ce471b92210225cd05096cbbc0bbff5e53b369c137fc173cc0c64c8660f4745de41e71e43997f1e6bdbe280c07458292edd966e69c71ffff97037f,z 0x3e0aba9465845aedbd510891effdc1bc801409117fd8b470421b2c7122790d4304e7ed4b4bf3370548bd04b5d55460d436ea475eb856597d45e48d04cbb8e59bf79d7cf0d9508c1d29aee54bf255c35afdae3cc9d27f6d03bb913da8334ab32d376657ec9b2445ecad23c51fa3a06dd7b1fa5a0a3524fc480fa28c7f,z 0x15714a0bcdb7c28b1ed2a6d8345c721e0bf6168b31007d1be34f3795a2d66cedc0aea8fd8351733b5be3f7ff180908f240d9c257eea0074147f,(14,[0x0]),z 0x4a4d8e514027ee317eb56d3cf3d406e4bcd63784f0b41f6b916c57accca5049b4e5d1041799c76d960760ebbace07a461eb719753b5e2f56a07ab74326cd018df4cf8e2116d51f170b6363fe266c5f33901a766feb5256a4d802b0a235c853ffc91abfffffffffffffffffffffffffffffffffff,z 0x56325b88fda3784ffc1c737c655a2aad41964c100639a204bc9faa09202d5279ef69bc5a421c44250d4d547688d22c059eb79d983294e1db1da318315c22ee1be316f3c3344392aa95742138ae2057889ea6c28e740a7696c25e316c3f78f5e32e2341c1c735bf82b11f4697d15086bf694b145afa20f6f8e302e594d43ab7ffb3629690a5197fffffffffffffffc44bdfff,z 0xa7eb13bea35857dfd2e1947f45677272e8cb23bae2e253a8e0cde45794dccc2a09446dd820d6068142c75fb3cebcb63ce4cac2c13ee5a559b4d576c43d47a09cbd68344ab8544b151fbc7c41f5183f815079dbb714957,z 0x15b25575d23f917a7605d709744423838e7e6a3ce290d36e53cb9dd83372edffffff79dfe66c4768969c69971210851a6b8f1f0b477,z 0x8983b8dde29de0378dd81709533619fdde50ff8fcaaca65a5c01b7392736f56b9985fd5387765a501fb4f4a0f211e956d07ab1bb048d9d3d6e624f61ec47d1562049c827f6322c7d6c6dffffffffffaac2a846482b7,z 0xfc9bcb15bb9ce0799a230d4855af72d19b4b87acbf114db969c5459796d1e4eed6e3a76d4869d6c0b72a63a32a86af4b46b8178860e0be29aea97df1f1077b3523723adf,z 0x34e3f39732978d169d10309dd0162242d2ca6074dd7fe8e68c3c40e158dbe5b7c7a88ad2d6651c0d2dabd4ecaab519961f2b9fad90d470500002095894ef54465c2ae62734b555cff366345cd4163,z 0xc19a0c4329b7f34d62a55e45d15e3bb815d30819c35c107d4b56e33851a1596195f027e29a2cb04abf713145df8b69270809f66b8168220cc1d1fe4af3ae81ccefa0a46c32603f7bda164598d569fe0e8bdbb3f402910bd9902e55b7,z 0x15e48cad564d3269fcd4fb86d731578d23cec4856ca671c89cce4d1e2b3eef3f1f080a60f4e76ab1adeb7df9ba6c6376b0d52084cb42fdcc4917b884d283b7ecfc3433d992e98912650790cd673aaafee9887a8f70304a2a4d3847dc2945bd3ae0e326410e1b03a2dba313e275515d38de72f4795436b,z 0x1380976f142b3a643db45e4963806a82d8d8008bec11064186c9a8ac2bb118c7a61af3fbb7c4c80dd48f16b48796b77948a876e3005346f67b1c3d05d74ea1c770f29ea58fdae04796d3dc1ba65ff12edfd1ed39d09829f2903b57985c1954ad47fb1fb0d875a0df453503ea3855c7cf0bc9949f13d8fe2912aa4965001aa97641717aa1af04189a6dda46f27f2e5ffc10808b360cdb608d4d8ecc5314a628515056092f98fdbe7588f5d58867910ad309d9087f64331dd627b92e92d82ddc57f93783cacfe510dc16f20d67b7090986bf7d27,z 0x1c1037da0ab008785ab5b2e0a498c244ccb5cf10a769644ebc668ed5ef48747b466911c6d6551a0b18b4c95213815c4d7de2b06ffba67872689d5fe93e8fc45f78e530ad880077ba6a87731085edcc57e0275541d9fddb3c318cde91f7fa5c210130bbd164ffbdd25492569194d0c2e05b2ffd617e9fc2aaf57d4e40e2eeb8a6e621572c8b554e9e7f7c9be0b666dff16386460431601591ca391605e090a67267cc2bc2c94875f93c3a7b18c6bc36e915198b3c60e77677,z 0x5d844f7b0b0f7f5eee50dca317930aac1ccd457880d561afc77be358587754d904a05d1fe925b6536b9445c5becb86fd228246d03b184af74f3d58fbe19be9cab01785d4efd625f6702118d02a0fd156de6312af907e30ad0d6ab0a5f0abb7,z 0x978d7d3378c99fea04e16f507842d4368b90cb378ee00e2573d81b1d26c256912e63f8c7c6d1d95d746566ab6a1a9a39750cae30a157de7b25eeb9385b64ffd1222a2b9849e28da9485583e25a15e0fcef2bc3fd0ff8d07ccb15da8ff684d9c4b3180f33fbf4f8d35949dccf114d3b06ea1ff6373d6916e7ef356f347b82aca8cc82f039e0eac74dbb6691f38af18666563df1dfefa0b897632d78d8206d3ea2a8a65756978d9652b36eebec7bbc41581c1cf1830d7898d2b3e9529cee25fcb663c41896e0dd2748fe0d98c9811addf760cb8be25211469ffa00bfc62ff5eed47fa57b86c727f,z 0x510c4ef94c4fcf2965e502e6b89cda27f08656c8fa2d91d8f4efacead6b49fd2cfbb8b62becd9735bbf33206743e8c0bf7aff0abe740b3c4846427147696c6575491ea77fb164316442af35af1296714233f4e242c812d9ccab1286d4d1764937d2d18c89b,z 0x1eca753dfe6a5b659e2ca186907aacb3eaf48ff001945d90fca79aa3bc79ee17ba1d080f886ec660a152ac0b4b9c4644f179cd26330b74193e9a8591fd6a73a292a9f1dc24ddcae7ed67adcf9d00e5b3a19fe54b7952808fff8337425d8d412bffc925a6d72edecfc3c4b8eb441c1584c67fe2940815093d5dd44e3fffffffe8ca20bffffff844cb,z 0x62377a0051e7f41d0b6ecf6d7000ebdbfe7810bd786c4409e814ed469ba26ab8e29b777d612b899b7b1964497e8cc92d73d6f75fecdceb,z 0x4c63541de7fcf2cf3680a9c356d6d876c122610a21e9f519088630adb289652b9f722fbd51e36225b57220b2129e80b61a78bfe6bcb443084fc7182c3fdd8f04fd5154b006de652b61a0cca057f0c4e8c01936d305b6b6440a638a7ab1470507abf4e8d8228e2672c6f585761e81b40a7c6f74307944fe1f558c6c317227b1b6c57b4d371c2f03d4a815cf1428c80a445db64a41846bfc785527097c47d415dd43346ad5a5552cb0d0388b,z 0x2de406faba915bd61100796517a4cc5f85ec28ef3e1469a7a32fce63aff12b8ce9f785e3b81ae9344f24c1ba8f76b8ef256cfac74a8b90ffc79beb0ecb8a8e8ab9fe84813ab9b97f35ac7cab882eadc808a71f7e2e71b0df8fc44d360277e619f9ab9a932fea0f00760df01336bc098476096462b4c9689d1a445f870974b501953c8d34523ea71b6f1033f38fcaea8770ff3e37d74ecc3c4a768bb91140ccece28b,z 0x666f9ceba21fd9f34edceae7f4ba86c1ebe20cb6096385a62593a8d23334fceaa12c774d207886f944f2bb5c81609ea4b53a54fc46b0b5c9e8690322cd5a613c5350d76918d97338ec5bba9f2766b6f9c5181165d9184fdb170d5fb3cb44a7eef778d5b667c2b9a693e21d7d70435ff095148c0eb8cbff,z 0x188638d4bb56b0581353b4f10a1341ac249fe1ba10fd2b58233129f18a12481c402c92e384ad8baf03afc1b4a6985eb21ca3df016da94c4969e332df25edf5385a96470ec9d0187c1f116a76184e417cc508ab,z 0x1ad7eb3ebd84f0392ed84442a26d0953961f933b045c3044da8923898b69abf24b9480f06836231bfc74279e85c74621a3af211c1fdb64638efdd64f80a25dbe0532be508e9e18f5611e48d0fcbba7b262736209b3dfc3a25c656cbf1bd5327d484fd32128ea586209fb190295f05f80ef5b6bb41de1a3e9178e3d95cb7524904cf0b2a3f3ee01bfeb18ad3c1fc8280aefffffff0df57,z 0x26affd0504883c9b260916f8cdceed2839acd3f036be3cf483f081303d13b7a2077bbbd7aebc9a269f1d9450c53c6b45be51b9af60b8a88f6f5ccddc48f6fe417f3,z 0x15453bb3dfce3b56bc406bd139b6285278cf17f7031b0b1e6d1eb683aa29568ccf9e442f322d468cd66315d1dd4dc9744fcf18781290f881b91a553ff83f8b,(2,[0x2ac0f8d3245083257c4fd3815182bbfd0ae13a6caa9c4dc69d3eb88b988365b96e627d96eae443cbf4992c1f9a90f50ef3d57dbe38eedbefb41fcf632ddbd06eb0409b80b6ecd06a323d005af2a3137574baa2594f72b44fe37f1200127e016369140c0aca69765fa7991df90d0430bded217cf117f645f062efecdeff7f6069ab66da60f10f0c36a96d42ea13c93195b191b80be4e38481ce2f1a3b4744c2fe93ffb07bc058461e56fd583ba35929e4532ce5f56fe9af44f348c4baaa10665527098eae3352e90acac0408418ee8a51696321860ab2d74c52400d1f0edbeaab72b068cdc087ed39fa370af37ce1c515ca8aa7fdae361885ee93a9e7feade4b56da7d2ed9f1caba96a3ffb7361d2f31f00a76c02cff0336bba1f9fee18d9564d83affffff,0xa3fa197f753d089961b9e75b017113fd52f835baf87ed72bc58eaf399ef3cb402658ee6fa3184d30328186c0b118e58c056bce7343beaa4974ebfb3a50cee7b32e6bb46267150d0dc9177445271be4beef123a57f90c8bcbc6d1b161b077d1e1746fdd807e1f4319793cd8747580e7f8b34fc3b2145dd0f89bb5507755b3db83c454ffc7fffffffffffffffffffdd9f875a021cd577a46ffffff,0x186cbb16341e10669e0bd566c84f14716f1db1b115d6861303247e0356b4ef6d54dd70c8a2bed49723001e5a0fde974c6674820b91dae0e4c7cf295a135c728f53abb31d6f990246a25b2aee3cc4730b3ef85f96f0e40c09607ed12ac3e7d5e82feceeae6e0f022b0aa89517b9f6949ddb4b76e5d35ef42c8226f95a671aa91a860aeef1f7cb03ecab26c1d7ffffff,0x16ba36437a0c9ddafff7d3382b9c358deaa0832348bd138fd9a7d845bd1320a5224c9281dee91dc12b0cc8aafe48a9271b28b17f58bffffff]),z 0x1db6ffdbe580188a4ed4e4c7e431472fc2abfe2000243d6fb8243c29fe28f9bdf2b560ab918cee22cb9942929d678962230a639844d3c43519d5179386a8d02c073d89f8d4648cd222ab7f542a7ae9468f3cc2236b73061b3ed0a953a61c4b52bc545350e06e2ec5050afed6152751c6dfbf55388819d190212fd330f7fffb00f9e936139b3d512772f397f4ab12ffff,z 0x1aaf0ddad9dba99a9facae970e628409461f57fd3996400bec6ac30837f316415cd19129452f16fce332cfc1c0bf2096a9a85a026ae5c7684704ebfb3187a20263043ef1ea178623726cb2d4af4cd912cd4f8b4dfc8a9aa345665174ee02c6a4fd0b3b81bffa5ce2e5092513adb308ddd5daa7a6216995260b2374d831ecb11f66ec0a6cccb353f4371f99ccf6b2bd32a58b8bdde12da37ca46cb4a0709ba8924475f3a5e0e776bf89234c99f02ce134e5da38a385342ba8bb81c676146290ec5dc8dbed9716d860370edd169c121478a4e884846cc43e742e67aa8a6b753e28404752fb08e9da0a4ff9a30b797ae7319db7a4e9256738a22f15c85c9de57352d759fd04ffff,z 0x2380bfa10d5df5e81272403f8b3e6a5cfe095eefd0b0e6e45fcd286c4153efaa0e5146a06cf71c6ee416368bc7969b1526556f7ce923371c8dde480eec44aa5d81c96d74dd54c1b6276508566c6564888ce7bcdd47b5c3fcad310f65cb95fa05b97c290e586d4fe766414b4763b205fe4823cf03c0942e38ad4199af367a1dae51a6f86a4428613a732fc71757ae927ec223418e0d3000189096251dffffffffffffffffd354b,(1,[0x79d16b98dcc33aae5851a6a727b2229f607a04a37464479ebec5617793b9ab7e9df3eb2550bc29a2486ae8cca888f6e869a05647ddc69b62e2b3a1744759233f67d748aa3c85364fdbaa21f8ee1071797ab08c88f59e284095ca4139e5194d8fb0a55d92051b784df9b8d949793e4c196714a05da3da1524cc2061e35f9bd05b5d40fa1a528b971c6b3ef8b73a80c86353b9da4b7039af07cd8ed744df99070dd72f29e50d07ad04e958d01817fd474db3b7aa17c5d73a5f283b4de206516e3fba457dd235ddfbe7572d0b56744d36a3518cf8d35c303e2e04f86d59c68557a2dd63c90c0831e9e36d9bc132d28d4e5d2069d1af8d75d67eb6a834bb1ab96de421009b3e3f5c8d9288e27f9e4475ee94c09f3127845541bd279632d535313c6868aa08c053b9237bc7564e9f6e63d190749ce812900924f1547b9403cdc7bda11d60b39f55d0074fec06e16e6d28a0b3df44fc92da93ff5872b5fd6aa50f3dfde1500010bb37908c952b2fbe8b49ab443f2005c44e311017aeabeb0b72b84fdf78a1a15986e9d3944c3e5c33ac3f58324abb30d19c662b0a23495298697de72a7a91614aa61dcfdee9562aedbba05de01104b984afffff,0x1d31e93eb1344446796323d6aa1d4332168b6620f9fbee3603a62b2ba2a8d186db85742c46de7a94c025cb36355d862371f5f0480a54fe0b78e5881de3c653be90f5708e3f14674ff354e3edca249cf35fafd204ca2d7bfc565cc1322965932769b7c0df74adbeea1bb4c0ca5f624a6df7d60079a03601dc62c163a809ebb5eabe40bb3c07c2f422794525a2babb872e3ba3f0c5c5acc4d9928d1ce6f82ef008825cc257fff]),z 0x873549ad270d53e60e4dfb70a2f66d999fccfae1d69351a0f047d9ce8cdeae5e79753422cb12fd9539fcadc94ad654516e7c33fa1739d2e26444f40fd4125f9cdd1a448083092dae49beb7129293ae686d0293a7d7ffffffff702d7,z 0x501faaffffffffffffffffffffffffff8639853ffffffffffffffccc05f7ffffaf8fffffffffffffffffffffffffffffffffffffff,z 0x9cbbab379210179332fe1cbffedcda2d5debfffffffffffffffffffffffff9e75fd2a59b91a60fffe6fffffffffffffffffffffffffffff,z 0x1b3cf0773c1cdedc39397e8f3310ddcea52f3a6186fffffffffffb52714f5c7b0d9c1c55f2457ccf4fcffffef4877,z 0x22b83400d60473f497f7f52827fc62739f1274580e39ef7ef8a20d3df3969e832812b00bdef7378e20819652161e77148d6e4de4b92214379c71106b3b109702a964b73ecca554359b4df6911722194497fef7a8afffffffff9906b,z 0x20b789e70f874c5eb498a217ce84233266659ad2fd4535dcca32c41358ffffffffffffffffffffffffffffff0f387,z 0x33494ca64eb06b56e4e4fd7643de208ccfd37c4cbc7095c6d19e730a08b56f6159371245c832a0aceaacb1478b108c3403ca2639631860a3956267ec1721a3e8d59b2f0b31d48a0bd591fabf6038e9e3fb1bbbdf5426afb4b1e3fec104d4634fe0c05214746aafc7fff3874ed07dc8db8fba04824e5782ea2cbd3533012670efb72446bf4500f7f172c6d1584af1416f737716ab,z 0x12b4d80739d7c16a140a73afd088f141f278d13409e3c61954202b24e1a36967e0dbb7ad9062510882c7c9e234421740b85c66b908e0afb3ff65601afe1472e84937d206039f05eb335e40dae44187bcef77d1d47d35bc1a436214509abce7beeb14bd1f507cb56d7aba42fd85acdfffe4c9b,z 0x395a482e87535bf09be665a27b0a5c592ea60770d50cef44785af5cc878b5fa22529be4abeaf80162fbd39a43c8e38cd1d374d9e6c2ae4977ead289f65221b183c69739f093d83ca95fb9cf47148989527a566232b61f4074d328236f0c02433fd386c1fffffffffff8e40b,z 0x5fa9c44eb3c955c5bab22dc74c20f54cee847c0f6150a4833fb51204f8c9de58c9f1219e905dee88e4d4e3aac1b66e74342daf3b54f29a6bc7e07c398c2e7470839d7f361ee17f70e04a32787b35827ef64302fc173,z 0x56c12cc5a47cd2ee755151983f399e497021a084bffffff4372a9823ffffffffffffff14dfce7fa9613,z 0xc57b42205fb96f48e7af6571c97c70cfb3e67ba66bbe310c8c498e9bc29f4dff1935f4cfd1acaaf9ae3c6bfc981f1aa22a86a8aba660994fccb982f479866e7d749035327b514e02eae45b37f86d8e56b0525518f9bc6fd6228090dbd5b79cc638a50ae7928f5a7aed4137297a3488ea052f4c3bb,z 0x288f09228047ddf7ec8a620996dc7414bee71fbdc02feffe903c14d9d5e66c37cda1ebda55f45197a45fe84cd08d2b575abd3a7197eef0bf8e1bb47b10e2040ebb11e7ea2bac737e86109313e06b0f99733d0b5e14e127880e49f36db2e1eba1da25794fee8584f1353930fd25383f6a42c3244da17ffc8f048a60be8cfeb9ca10b072d4c24b1fa017e01a871538348ca03f84d371dbb,z 0x1362b086d621502e9c44d2fc84e38a54906c602fd6fb40925f80c98584adf2218c7cdf886410669b7f0c7af4b314f90d91168029612ccd8937d93bce9d27eb7f1f6313dffef4c852a62778b96b35e1de757d6c9705936dd2c1df1ea3f7e084e629554719cab0993ffffffffffffff0c2309dc57f,z 0x346d8377fcb5f22aa3d1108694b1dcb7b580c6a9e5fda742eb54e8cec88101b23a64089e53785b57da8ca888fc9c70bfaa94d7dc45d426ae2029aeec0bca4bf423258796609387658e9d330a715e67d55d08bc15040f2eed7f24b81b19191fd558e0926a975bec46f2422cfd5b0a22ce616c3597bdf5a9815ef00cdb1d43ce8a7b4d1551be05efb91e7dc72de88065528b7e84b7fff9d1d072fffffffffffffde60b7,z 0x103b7a099f363a5d7743aff6904dbf5420670ad83b4ca501002fa779874524da20cfee035a12bc0ee0a267e1d00c3fa3cd9516f7d624332232378d47535f3ed2d662cf00913a8834431dc3a58c644e41e81f959b03a33d2ef780b0f4cb,z 0x196530b20375e377ddfa7038d50218a414ece8cad2a79c8dd4ae4177c05d500729a6269b1e240fc81b6799aa8b43696bbe1df45cf0f8ab1131104de5d259ccdcf91f9f6d8f2f019838f622fc87e3d2f0162088b16c24bfbdf793df083b465a54a3d37f3b20922552c05ecfb5ea63cf9bdb89e14590a23bd1c2d692ab55a56a59c606658535837134a6b5f42b0355f3279f37fbc8a4c0b07287dcf105d61e5c377,z 0xb47cb7d4cde38d816dd4a6f3424dc5f75c729817af85b2abe60dccaf8d8d48dc799cb8bde5820b002b68c479e1ac4aeee86cd536fb448705fec3fa897dd4d82ad0ce22119a99a4829143562cc927b64891283222d63f874bc349d6363038595588b16b8f8116f966227fe9bc3285b20b99ad5a0dcbfeea2e3b48661130420146da4b751b29dfa6a7ff5ce07,z 0x6be7514dcee048a65f80bc35f8a1f7f7b82360b7ddc74952af52ddbcdc62c9929f5f3e92efd1e6387db96107ded764c63a074b0c13b7b5bb,z 0x296983e140521769cb7237a3053499bb9230fc1eb284f459d08effc2277771e8e6c7ca62a4e0184664ccf089830098dcacc22f1eb016a32e0ae503e5a4cb7b573c380cf9630e304474a22be0333b6688f684d344d378ff0a0d7974bf590738209cba67f45575b18dbe43e509f380e63766e777145aa32e4ca6b62deb4bbad6a5f731e3b7bcb484a8b581860675d8d18480e9342d3f6381fe53a01b0e8bf4bd79e3db069bcda3dbf31cf9d4fda925e7ae41760d8c87b,z 0xd88533491c579c4b335b8224b8afc1251e1c6805b49f374f398061227587b686978820ee5bd8ff88bdb39bf2c0aaf58c30b84ac04bb9bc2be72b97b6e04d7db15dcd3995a956c162148992879415a4ee1cde496a3d6941a6bc829aba1d98aa608a827683663ec669d4bd116949fbdf576d6091fc2caa66f2a1e53a09691cdabe2763759715b47dc5ca3ca7fd0e235c54d3ac1333b59b8d407f28eff154f5c9d02cfa02195008a75cffb3b3e390e44be4e38c3ab,z 0x31ce21209f69592ad263b3e45436a738212612df793c474b584abe73ab42328b061b7f6309394b61692b684d3e31429ccdb3cdd3]
def cert14 : List (ℕ × List ℕ) := [z 0x32ade336f0052048f1b95490b19bbafa257c5127f6e2237079fad904c9b99b694bd7e63945b277def5286012d957dee1898f935af29df4b8c5371a5e2391f04ebb39f5e5fd1475b73986fffffffff42ebb,z 0x416af69145751c8753087592ecaf8d9671134ea9cfb0f4292668b737b12aea74cfa93f1b368e2d1ebc6ea1adc52fb53a08b0561d8a757055ca753b6d1a02ef68d8006c4ec42677f0a6efa307680c1da7d2b709e4d6f773b29a7cebef58d39e21203ca9f2b77e475851ee2c8505167abff43eb7,z 0x188ef455f3a2e4553ebd0fe2fdf1c01f5b72f6a7ace9466132d9622bc9f64506e07dc51487d0e03ba46c2bfd73a062330f3f2e6a14c9c858bab18a3a4e92ec8ebfaead8711ed6a0655c60890663e220726b3fe2567c9544a5de48522c4dc3572957d934ce4eefb40504d6eeac2c686e4cc9890f7b2785ff5bdf0a8fe20d368e6a905c320fe71201cb03b1808d340f66ca644804118bc39a0cdb03d3dae7d20d0cad4af38f63d1f8790e9ec42a9f7a5abfc2576b,z 0xce4449760f5b081cb2f4d7f72732fb79bb39ac020441c7e22f60a8e1252bc0ea031bab30c4c3417200232120e08de2887f10376c944b400eaac553a483ac27e2bf59229def642e9fd8b228aa9a22ad3295152a3773b2820461ab9624c9e995f9c0fa03582f6f26f5f06be831c874daa4bb979dfb99061595bb6cb8ac7dc4cc719854bb0ac24bc8a5ea8c16010b0b,z 0xce7edf724366443c0ab6d3c4fcde1a0eae0f4b0cdba3300960424d967b24aca4925211d71dbeed703b06dbaac4fc170b9dfcb8545b9f55239525c61fcde9f350a005b50ae78b0778b14e56b8f5fb7474c8ca919b41fe79600cd107f93d2149c3e3f6ac7e15b,z 0x527df3bb44b8433d35470b7480a819832a7bcb74ace7db036b0d58f6dd1f13ca08b5a2864fa4ca9ddafba04eeab34e7236d586682834492f4862e922baabfa80b64ceda86235a0ff7c04d5854782783491d4f33bb23b267a4ea0aa34209e5d1351a6272b1d5ed12028cdfb59459faa2b0925f4bd28bfc0b82c1de3eeae02468cb8e3aec152f06a6ad5582aa37ee223,z 0x1327a71a3ae95c23cda99e66bfa0607277361ec00ed46cd44e7012391bdd0f17e8a07b563f1c4ab88cdcb93b9aedd52da9595d3647fc2c32553ab6fa2d1b81165e0f1c9a6d0f856ded32eabc4c3e5452bf844bfd40b7b0b9325ede52d1007489c847d2c5cb345fffff,z 0x8b5df8f831ff4ce553746b9ba1ac8f8fd17369b6a9fd99366674a150f486b1d9447a1e83a9ddefcdabbdae65668352099e81a3e4a22437f4193bb00a0805ab7a2207883b5228d1e5b7711a954341e814ca78306add30c2be8503d556ef42949ee81e896c894064b3f5e031d2a9c760a59040d24947e8a6926c2202db1ff645a0d037120c92e1076410eed3c4543fc20510254e81ebc0de83da6118b944c011080b2dd85fb971e58bc1b3,z 0x321687f8dd4574d18e8767ea74b263791e7726b290611b9e51c713505c1f9b8228d02c32634161bcada48c4668c55cf30a2a5bfa8960eaa3c7a247ff7cf40f854908b354a3c4b1b4f80ebf4f693b60152fdff22d3c9e3e420bfe3e2b7589f737097e8b35bfd2a6488dcf870a18efe095ceba77581094b6f9ac32d8c91514d7fad5b79a220557f4b86759df9b,(1,[0x1f21b9a2c935ab93ffcbd06a1a718ae9bb15af3c21ac821ff766c266f62db12d320f1701752250baef24876cbbb67a6b7f0076ead14afa0eb0aab424a1dda68301f215d09ffa2b263abe1ac7a426363bd4bd7db5127aaa02ab8d89c2b9eb1456f073fffe38fe5ffff,0x6e7a3f577621ce7a57941f2432a8dc8bfd83ed8ffc9b51e9efabe4214651af6f84c7767a6efbb]),z 0x8efc367b27879805499c8412e7b97ee3233e6276c03fe952d36ad8b55a156d5d6567d0eb66b25f9afe163968884b45496a45502233493a8224d1b8d677d556612c4974c12e921a89fd4bc45ad4d2be86eb360a012d09646432c712d21fad253c24c15e4157e53209f2b8fd174fe1830372154b602a31413ae4c3abb76b072b9e78134fa84bfffffffc57fb,z 0x20f266cb596bc1a5502ad62bf93428aa43886980c81629da4439648dfce950d82daf76cfb336d3da4b5f71440131a51de750836dc9991dd42850a2b60f030d450ea6de443481c9d338f2fccbe237d5df1d6a8368c5dcce9e84c850b3383dedff47fffffffec402dbbbd4e1c6e4ff41bfdbd7860b367429d25b0da1b62eafe96f47,z 0x968e36d7754da75b6ba1877658e7afcda548d6d19d1626374c78df42e112cd515ffb79833facd850cbebc8b45438b4eafddaa039d556c2fb78c068469828a46946d062de69362d4a6aa6c9cefaf82c8df2e5296658fcc3d5e806c700bc46b9347671e73dc0962991e88550332ab816c12bee30d643403e69055c620aa1f34d7fab988507868c168cc9c97bbda90b30ddddca3c94269c32f50ebf4b092a71bd7,z 0x117d2d8a560b532b642d64e21edf958dc7e689bf6efc8aff402234a66a741a21ab3d7bb1c3dbe52fa65e50d62f6621244d6a21950ac9e727337c7593430995a4600de4a876f25b77cecb15ea5351f20cb5927b25e3fa843c3da31bbd663f749bf05ae87cd773d750f160e1a903b610a0b54a04085762f5cd55237dbc72b26d1057268f825572bf8e1503bfaf97,z 0xade33a27e6cc9cca8859501711c269158559331d0a260d7de55b90206f9d3b4748aac5799c6c38bebc2f28b6ae9445532e6b29e2eb5b82be565e093c8cd9207b0433cb97f7f4fdc2979788e5ddd9934644cb2893566941c1c5214cf6b09f33adb4143cb3605a6ff0e973e12f069a59eb8aff827798c53b49f0c71ff586d7,z 0x4fa933381332ca85c256da26b3fa67e7f12679c27be33777f22f7f96e180598b9aa6992c64cb03213362b78cf43564b524d85ac9ab3a61598e96a3e5cae609bd050d82fc7ec8923853052447b2e2ee0b6e994cb38afe12b7899f3fc5af66dd1e5d5c105a41f14420861ff2e62597502b1604d2df42b5dd3d203af7d97e46d95ecebea0d925c15edbeb,z 0x1141affc6c3de44ab20fb9b2a4dc5a30afd5b94310f9163d59840b5b658027e2754dee5cde108dd7097005201a8c53a6baa54ba4eb58b4f65a45ac19e44e342c661d200dc6fe4d56346d7632c397c897c672b2ed55e67e15bd67c080789d547d56abc736c3c534241fe36f8b7ff7d8d1457bfce50122b8aea0fdc5e25d1362498e8c5cdbea13eb9934cdb33c2c8e2daec37bd45147,z 0x19fd462f39520fc08b98320dbfa495afc3537d285c57bb40b37fda138f3583cf67aaeb43289132ea62dba04e53c0873bcfa3b5081ecc95386c7f494ff38ae4ffb0e62ee39e9d203a46ca93fad8985bdb8edb711fe0babd51ad2a681af45802c7b01a4a3d25e44239a5c62fbd91f10f6f81b573c5f0d3b0e461ca92d3c07e0fce500be738a399d32b8d4e6a1de9b2b39b2147,(1,[0x3f93b4e5ff345f8e9dc804e259043a5f92516f78c59e1b475c23da55e04c376de02b0be5e1e3c20187fb9217367a4a87e1bc094b29f7cde49892572423b91ae6b312512f28082452eabdad036751fde25bbb9208349bfa237fe9b047f447fafdd9fb69fffffffffff,0x6a4c51251969f6624175ff3c381227f315a6ef017e175d3f8de693525d85e7a3f2998a86bffffffffffffffff]),z 0x1c41df7394a895df8b4aa94702b50aca82db8afb38f78ca8f8272b13b649d9d721a5fdd7f9a465d04f6ef988df8b00f64a2dc8a6d4328a6108db560daf4b0739073913b4d586707beed70672896a10a9b5a0dfc62d147ccd4cf66445425782a87b9153f06fb7,z 0x1d8a841710335ca9276c111d950b425a4bcc976a13b2868fabca735a6b9b0496550eec62f160963b6ac6dc2c868155b6609450ffffae484d07ffff3b553,z 0x2932e887fd44c9b194d617ee60f3867d00f86e5d7cc10066258ded10ed0710fc258f4648e5385fa6bd77c3d0e479101212fed8abf735e7929ee440bfbea6134a46899631a96a0e6fa3ca6ddf0a9d29c7e3f51ea07f78ac0cb8e2852b5e9ff77226335c66c8ddd96e0cd15d15649484886ace2a2d5330cc9d5bf151e9d107b18353703a7e1fc7da036b9646229e68409e92f3ed6292a246fa5f69cf875fcb79ace77c430daed57d08a6079f62f6b476171f36862be85c53a4bc3,z 0xe6e14097cbaad54abd262998a25d69a56d2f9dd9c7247eaff64e3d55666bd625b04a50203d2326b1bca8d1d51c2ccafca2ee3eb8dff46b4258d4ae8473ab269d7493f721b6324bf394505d31b3acd361094acd76d68b23db5bee47cbd89ce8c8dbaf10838fa33edf527ac43ce616e0f72e2211b7b59b3a8f340ded8b,z 0x23284999b733274c734b20295b2fe6fabe11c11b6e14617e4756153b587f8fa2722cd4d4bd535a2f8b0af142cb467de970e12a2ac24dae1bf1b8d381c49ae594fd0e1a8a5825664da5020a6c963a636e8c1f928a753963cc1f4bc97cc82417dac892a416e69d7af9a58ad9892ffa3118f0010f4a42ee47dcd02d5e7250b5785c6b6b4d5ed326f2ac3ed7ec6cb18f2ebfeaa57e2557,z 0x63fe269dc75e34988639b7fb08f0bf124717dd67a66bbaac840d4c27783d0d2a7668b598c1bcebea6343b988ac69fa02dfe822791d77dafbea6174b4d40edb60566be7232af0b411089569b9136ed7372632b265dfa35fe0b845d6630d58834f5ec5b1c4433b8185c21c956ca4a174bf95b6b1f21b,z 0x2d57c1af68202fc1780710e833aa322d4ba88b3fc9c3bb6591feaed29245d2b9f022cd7b284591f0f8824656793e348da5fb58abc23077324d93f96fa5590ad98374d468e100e1917ca986d0308d5c2ec98fc2da2cf06a17be42b7a8bce8fed8d023d857bf5ace257449263117451f7f3fe9047f1255b26518fb8c8350a76c5bfa96394d9071f2aaffe6a0fd906735ef3639995e16ea2703d6c7c2553e1b43b2d37de4a9f18880a06107b767,z 0x34e3158670ce3dec680652d7cf4398dd38a15d781dd81efe9112729a8d31836df8bc4ece4ba9d58362b6288840d1cf38df403909119358b5fd2231c2405a1aa0e1605e845e839374f6689f1b9b13cfb9405372042a78f3ebbae796258fecb95c0c000f3168ee64babbbb46cac91f40cc8197aa2ccc41ce76be3,z 0x10ccb55bfd117f819321636f536f7433a714ea9c59d7d6f546fedfb4a3d583ea4b03fc3b72567b6eb2daaa0ae5fd8fdf32969f0279d8c00eab7c99f1a0ed3b72d061484aa37b190d623e92be82c5eb3d2e730a6b51dc69bd3c92f2ecc41e406bc33968ef142c562647f646695265fc170b21acb68f593638dea730d09df3e7a935b625c5eae631db71112fc98d9140ac143548f390704cfa7e890e7b0281c79ca235ecca982c9540d8f3410f93fc3863,z 0x17bde673de8698a3dfbe569caa794e9b86f071e4ce0082e0d4d47a9993a090f4f8b5398bf25f58e90a207187606232e32c7d56a157f6d4185ff7ff0079876da5a59bdff08f8568367c34cb9bee144fd693291d0774b3a884f69aa7d9f11be9c5fe965b83d8de8eac67774fdb67b200ee64ded63ffd197c820e2c28ac52785b86118ca4d00e56304d893382ac4362b51605206e899c80267f29287e1007e96fc42c4ad4358432c62f1b447708b1c8b1e96f8ab71aa757089b8c7a7,z 0x1fd09275ef5344d243724f608795676c90a9491020547c96ac1a280487fa3e024d9e23fb889095641122636a3586931402d73f793cf211887103fc6c5defbd8af75737b7bba0161a7f10acc9d152081cd771da8f39bca68bbb00aa192ca4a5150589082c907671c32596ace45a8ec8a195a95d5c1940a02879643b4d55c8f98c7efe3fffffffffff,z 0x15458fa216643622f3a3c1281069dee8a152b5e3ec9de2b884a3f5d2479828d28383d12cabb4e1f628625778b1a1e1e77abf22b8a0661c995401ad6bc578a5edc1c55ef3172527e0c3581f22b14d752d808ce47472a1c66b216896ecc588900327eeadc6cffffff,z 0x364d9349dc83e2da305851d1699f91986eef9c7e0778dc48f25ab739615dbb495305e595c0ebe93b22d5fb55290e5b62922fa1d20a0744ea8ee4cd52e2218bd558b98c8c7ad64cb2ec5a48cf8ff4327b,z 0x27a91acc0f6134e98c2eeb590965419eec3ff0fcf8773923bbbf71bca0e58861f7461c1239fac4d285e239436a7674f5eed254a85042edaa658908f9af6dfe980a7fc8f31283a048a8188b7c62c7d1974f48873daea3d7c86af73f0ef5d5e554a3cfd327fd6646269fa647cdcbe857aa4d3b298b2b7cc6f3bae4fb0e615ade7c56bbe51cc48386e101263a77b1eee96c5b23f5a4b2401e31e36f8ae52679835f3c20d5cc65176672a44278af46c765f1a225679faf93b,z 0x123601aa7efc8dce83250d7039edebf21c286e67a082fe931b3b7c729878859b3d9b619a128fef5479404171f2d5edb564822e670175961821bb48336da47635cf2e7085e6d8914ba67418b6adea5028f9fb26c8a48f94d6b82076ab55cb6785382d10ee79fc8fffffb6b1532ff0bc9c5be7fffffaf3b3,z 0x1089731b08bc0c96fa041cdda7fbe89334687a596dfe2a6f3993918f10ea2cb580ae2a788522b3dd1263fe48e9229de64397df5f0f427e90c6a0fdcb7f1c7b12290c3d843bdcfd1930d272d50b9ab4e7a23ac1cdeb68a89c5576652b7682e056e64f21ae47ef3d679cbfb8fdb4c61b96b08244a74148dfcfde39fff78db3,z 0x2a7857adad996fca9a878b97e16945b9afb190b5579324a6d27965f6a225f324d754276b380a0c50e6f00ab0c3f4fedcffe3b25c82fae496c0267bbf917c54bf1b30588d07fd071a76bfab7bf6183f2712b42e67974f30cba60be3f94cfbaa12be9b3b91849e08b1db604bc1d39da8eb9cf4feafd2a5093e6921bd30a62187cf470ad1b9299bd8e358f4a542604da0a6ca0728138b3192f4d083e602df7bc66884b2022d6a609aa9b0b82fec3489533c27d3516b6850c50884019b3c949f5a6e9c0cf43c3e057e8e832895a52fc1bd54cf7b47f162af5f43a53b4078d1e448cf45fd6526f16b667ac8997833caa8f0ea9be29fd8bb9be74938b,z 0x4aca2fec6bca7fd1320f3b4ef7af146b74416e9cb8503cf8716cc758e9f93644555e72b22e775c14ab1e64cee3931b76780e2974dcd1987c02cc4e6de221d438bc923b848ed0ff4354528686a87b7ace3599d095e9439591c4734f051f4c40c23e307ca11d2206082b8cf1033b8ecbfd178ec3d0bd1da2341657494209982a61ad442fc359df953bf367b5d0b1b444a3d04f55d91679bb0bebcbc8dca3f824ce2d82a979b295e79e1223bb84f2409888d4d6f776aa9cbfe073,z 0xa08adff355c6b7185c226fa01cd6b47a655e6e08666a5997a2b011ad7607626e050016097baf0e9ed62454fdb4a117389084221b0b781e2dcada8f9cae079f8fa97f24fc9c30261350b5946d8dcca3254cb476cc3dc64d0170ec13c20a487e5393a3d0df0252cb6468a8ced882f643d71f7976656f7,z 0xf2ef5b17d8185e8ec5000f6b10c4516953c22be48b977790bc79003891a07e935a5155962dfc9c7348f9b007e58ed12a131942788a55a2d30b44f13253541b54cf003643751a3dc0411a7b18f4f46814772b6aa886adf3d11d2ba4fd1d1925dd1e6a6a2e66615a6ffda1f25fe44f2de44f06dd057,z 0x3355371b98c6b7407eed4e50d9e85152d3185cdd09538580d5244c5f71c6a45fec0914049edbeada2094f919855e9e0304a769a3ce28112cea42a00bab7f4a710dbc79434ce8f502b49fe9b3d810959449912b4c2a04fa337e51b95a4d22948db64e32984b3aed3b24c2add09f1e59b4e40edbea1893a762c77f896f2d774af756f1f395f51a9155cdfc7d6083ac02e9b9236a7bfc094dc0183753a409065bef9137a1a32d329923d37c00d3d2a9ef341bbcdc9486c89b7,z 0x23dbe4825c6ecf07c07c83e18d94834327c86985dfaeab2dfa33b20758f8e9cc021513b266767a989a54d990384be5e7c5e08ec16966c6ac54691291fcc8a5c7e98232ba3612c3cf8aedbcb259ed40801e166ac74f718b2990dc782c390ecb2b2b3f2dda73,z 0x1756a8161e226de20cd398a1a1be91d29379a30a33a0455c882c0ab14acd8f0a8f43fdf09d31b88730b115032090a23e8bd3ab0d279e540a067beec022e88b11215255098f180468e7c948ac0ccc84226fc7f59d10d4064219070ff1754965f33bb08412927398368b2217b674cc1a8e6573c744a4461a674588aab6400542f799f6b4766218e1f7202700b6f8ce6d9b6ffe6c577ae84ffc837203fe8fbc8e1ab59d7e83f90f581b0e1b4e7a2d45f923944d818ca4ee49d3114d470277601ab765bbaed7be6437,z 0x102c568e9fa7879a1e40477394a468df5177997705d256b2c1ccc06de01e9527c7c95dd163703a618e72d03bb71afef8fcb5a9935e6c9dc8b83bba298938dbdcdbd8bbbef1cc1ddb55357e0da0e2cb120a13215cd6330f757057f101bd263d78e9f05a96925fbea1e2bc45be205857fb13eda17a23da69b64bf697373b4632b8d919a5088f3cce6d9cc4a4ef2e4ac0dc4e940974ae2d4e0cf,z 0x137068b43a785b26c858c319020aff9aea790544cfbbc2fcc7c82847cc236f9318322d7d1398cf335e69405936cf92b3f44a5c122999147235b376cd2edeb3274c56786b0ac835954614803227e5f80b143b30eae7dc9fb81ad0bda30889febe86762cfee43e3f47d0bf552b,z 0x30ec8e5910bbabe1372c50354808150bdc8027520bd7f36da4553a6d50352096daea49777caa69a68a374d75bea9effc7d4034b655a5dd7f743f66d143eded7e66e7495f8020b1d8df1492934219d24dc95ca80ca551c3ae5da159b70049789dbb7e45f1c22a37d88db1d402f4a1e37cbb2c36ce146536afe8e18a21d2978ddaa6093cad28b7c822aca0d4083da0fc3b8837ef444651565ee4299fb,z 0x8ea00c8a955204fc1d531734a268116e5ee4d186c9e566c3c9a42ed0f23055c77c77a587e442d792dd020969b329f2707878d0902792b86cdaa796978d015e2c5a14bc63fa24f3e2ef489e1347c87041008ce0cfe22eed3993e323513797c45db5130aa98e6d9dd42923ef885635a18e2844511b1ed591517bec3ac71a971e6146688f1139b99ae4dc62eccc39b4b21f7f8684de4159dcf380c821c0e93be12177988c754c2386b49d72c57c6ce5323e6ba6022235b83b25381b47eae0f82eb4a1a9855154fed09e20f6ea6941ab53af858414b885c8d5ced37739d64a61b23ed6be769e25b,z 0x115bc3a25255ede2dbe4dd3018ec9226e94a0a8c72621f8fe6d79299a4e51ecdd19f3c2e7a1e2ec64f15f6c9fabc40c4fa4da972bd6f29b2609a9f4ad0babaef3e729758c8e39e826cb8905de3f1dd43b2dc9ed5d5e99da4f3071e837f50462f65f4581208b6714244bb80210113dbd530f76bea9765063c4c8006324bd116bb1c6f7dcabcc7a6f663932a25d7d51dad4e84a6ae44b84f96c9914df78dceeb9dc8cb2c3867d5e61d5fe7a371649d3ed4a53290c3c8276b3f13fe4d1ceadd44ae50865a70b07d05322f7cb4bb8cd5d8b,z 0xf8cb6c91a1b655983761a054a69e779f116984a378d46d6c2ff52cd1be0146b3c9078a60ef6ce60021930fbc0a2c23a7d99e9193f194bff9309889aaadeab9e53a36d0694a4b7f07466e5cea23d0ea38bd3bc3edae77edc03f19b4202b0a9a775476abc786de0c3a2f4ecd1e1731dac46d7724c2580335e4f2edf3209c17e4125e699e3d2dbdb,z 0x12e685405207a9a7e26147ccffcad0d4e2441f866df171003e1d80debe0e58a2feb2e73e6412bd05f533cbe91e69f15edcf19342e03582f8327ca28956a0d770724c5079adab3b9209bed9c2340dc9057663a1760029e827e65ee95cd3ad144667c2c78bdf86b18ac149dc3dbb26816b3e4dc9e55b6c995f4244148da04c42ce6887701bed55f208a87e208e26dd65e4d4d6c35a01d3a83b6265de7d2fc4061c7ef0bb8319b36d2e63d31b568e936d03c8875bc80b3ff41139b8d0782373c26c8cdfdbcee35ebcbed1da026019c1f3601ccac46bfb67e0261ec670cba1879721af4414016ca2a331df4e0a80b3715e9456a84d4c7334689fe68f837,z 0x2cb1b092a8d6e5b1a3da446906c26399e9c0a88dc0f347a1a71251bd2a7625d85d1650acc33edb37be60505ff589d59769992016c80e787678fc2e7ee5387fcf86eba31950deead1790d15f51b04bee3b12b52dbdf90b708b5c197aac81221af903fb411bed0cbe3bdd68e037c85a4e30472fbc01f5071a58442fb5a0cb6cae9b309bd335a8193c5d0318f6c5ac51fb392ee13e20d30f051d29559f35d437e889349baf497ac28c92f3f897759e1c86681c743dd0264398e0d88e678e565ccd97f4a5c313a33ccc19247afadce376a9a1b00a7739267ab9bc6052117799859d2eaf872268a094f53e0e01305f7908625aabbde70221e860840971d34669666cc42a4adaa20e3fc74fbff,z 0xc5f65d4d03a55f056d409b7c543c64c291b5a1b238872d49350a15056afdbb577ce03d80c5203389cde8bea49c7259bc8afe9c34b124abdcefaf4367321615225c1177318a465e9f41decc8119bc0cc7acd073af38ce9bbac16851eea380ace2d0f031e408ada44f0311adb30951cb3c4005f3e549969f315e2502c7a7d1fea23ede1aaf3f1e4b7b92c95ccbf65f73201ffcadcdfb87bd0c9bbd989943d3e37070dd2821be75a2723afdfa3b5267fe304399ad8fcf2838198c9b36e50d663b1b2fa1ff3c16eacbe51b322e12ebae6efadb2e9f40268d1e8fdf0973159a7110adaf330b,z 0x60f880d2a5d407fccffe7f951ec6958d6a07c8d47366da7f14d3fc2501ec872136929325f0e5b269fb3a5a352c792b83e7f9ecb65b739100b5afe0d7f9b9ab1df875b0824cd6fcda974d7048420f9445fb741fd5e97136291ae05c9811ecb87d76e114c60951649b1943a2f80b9949d8f650a938df8476fd03b80c28cfe94daddf59eae4a0cbfd633efb39763,z 0x478357e587bb35cb2838ef15bb75071c9cda55d80b6dd791b30315148ea1c82790e21482f5a8d3e0396432ff1b7c08a47e602d9047e7a48082c76b3ab868036867070825d2a51d412ddd0bee0c3667ea1660dee8319ff4cd7b06f3dd2ac835763f62b96189d89ba9e414091446067945b69d99e170985e75a0e169a33,z 0x1b13ca3bcfb01ac81b17b77873abf3eac59d32861c283c53e1bd88e1ce3a7973f4ecee9c1275bb64e8f2bc360ceb2c168979d21a6ef6ce47100a88275eb28b8f560893451c336799a150b24ed977c5bd1ca952e1bdcb7c1a2d88fff14617121623e240fe1089852cb39d2ca34a743463f5cc61075c370dfd301ea8e5552abc3d13ecc0550957cb202cc0269e2f505b0a61b76ee80dbce0586894c18a6f8a276777e9d3186553f9b8f37f4702e18624983946341b60cddb9fbc5e5b74ac6508119e187f2fe2551d6f965ca679b41ca416c6da3021e26603d4861c67d776312646974421845efaa08c5e3ca4ffbc9f30c02c1ada916c0a39a502a7cd8190b8a317,z 0x57e0293d760f9b975731ba089d37d861820cbb5da760f7e582908dad7e8411055559ed291c7191039318afab163e1b806e75038a15621dd0f9f9ba2d5d8fc005694eb22e6bad078770bf4d2d198426087b8d6c8c550843573dc8bb1d085b25725f3d00e433909501785b70d917116aa03fda476c5c42bc8e334737b008fcfe70e224fcadfbf37672e7cbb35e56647430bf5549c2d18e22f2f8d0a6d9546a0f97684e96248a0b1c76006171802ac0afdf2204539a909acd4003444558ba09f4f008292e585fae161ea34fd87f57cc175a6e3c59b5185094be326c434eb2eb6fe3330999f28abff75217165363de7898cf35371bb3f5ae67e7544706be84fbdb111a032c2b480941363ffd620e1b0e664e91b7f8e8bac1b0af1b7c3b0fbb7ccd99975c57b6a5bc9ea22b2b9e19ee2df7931c400a8417d3,z 0x39eb6ec9d708f3699aa5a4cf98dec4351f1167d643bc0f836dc9f5fa8fd2f2adf1d06bd4c03f6a1b432eaf431f860d1126133172edbbf3f963c0eb05175150756f184a58d85806feaad087a7000316efd317a4328b4c20a6aa70650b166ff6e140e9b3949714c245f71397949ba45f293abdde32b296178b1a82996f4c4b12e707868298cfb,z 0x23ef1fe3d13ab5442a9f043e73bc0add302325505e10533e7c8cb7df24dc8f5a80343e49b9dcaecd851a44c389fd969c4bd88130d6d12fa2cfcfff7fe4743fb3bd50d5054f66695048bc914c1251439f354c62c58ab1fff,z 0x27d5639160ff8c3d0412cc0679bf1df31a406f5a007b6048ae5d869336304df318cc0969b11cbddca1a8e61bc33b7785362fe9e5e3acbef45efee1fe9a5df53f267c2daea8a7813b28fabb76e4440c479706e74dbed21e3a21872e124dee8577239c9463216a0f5a37aa3d2d5c55c52a0bd34c91a8be42999e393f34ca2f48a94c618ff11a8318dcde57330ec1ffff,z 0x260a37d33d4968003203253c528bf2150ed85916fdae93e50206f4ca56babb6ab4d451b0392ce1da1129a48f5bffd36fdc745d969aba87daf5f89519b8760617c89ef952c30b02225d4adff7d6fa0cd70b79660908e4cf4b255035f946f22d9c7fa33e1c59ebd8ed36c4fccc5a3972dece9abcc1cba77a47ff,z 0x13a4abd907d37237c5cc67d0e493ee338614cc6da7ec0fcc70b626873424ff23108331d08853cd37e93bb77950e1417cbb1e9be907689b97cae8d4985cc31c13b8aca3596f11936252ca351b86c3a240851e493309e0a7bf63cc9520591dc726634cbe8fdd8ae5bd844df01b7aa10638d0f796b1717d27778ad648a5686a69ea728f3302c5c63456b0da918896e54ca5afc7ab888d5b7ca1bad68b19ee6ca8316663c235d2f2ed3c2da182f6c379d1e9ddd7da41613891c1c6cc78ab424aa24a43edc99280c12bbd36cfd17cee12889daf04fcabd74c2c7147b4a281306f7fc5b6282b4ee5f5b0160496a2cff72712a7da94b3de82c6577b452edd0eda9d39a4b071446a3a96c3ceb743dafdc5ba6e17ffff8703d58daf,z 0xaf2ab2cafef984415efa22c4900067282141a542b3ec3ea9cd2267c1866ba23e11268465242eb33712fa10ab173db44837ea02221c765f4933fb4e73fb7a610e58442e9b09abbf09c4cd18a36266b82bf6d03782078b3baf8b528b2567ea8df9ffb182082e02be7544b6494ef7873602b725920c3c6e29e268aed135590f037,z 0x110499675d9dced1516b0927dc451985bf00597187d28186af7c4023c51ed55dca7e2123cee532dec99b1ad3b569f52e86f30003148f199eb92c8c5dd18e0ae1bf3bc816e7272d63ea9a736701ac2e214ab7237fa8ca836d8cf0a25b14f53ccd9cbf026439018e6be7d11a78861cac197b3447bd0deb9c5763230cb8a6fefb1259ee6c62e549a47e052f1be250a295abbf03501c30622e73a56b906012fa21ad0b642784071a82d2e0a314d087e405df87,z 0x1e79c87bc26f22f7a88ca3351b2c23951995fd1f429e2b291b28b16ac57f974602d310ecbecc3119e7980d58d5a42353a281e68a2e65abb8249753db0c8e87bf33fa2b7a64642b7ca5821f4e29092224bbcd4c57e81eeb4e3998dd4ff9e77172e050d3319264c0f90352c8465b9f233fffffffefe4f7,z 0x725fe9b6223c7aa52919db7eac199b8cdc1310e2ec27c265beec76b66d9d24753cf0c2f15929cce5dc205bdbaac50d0003c2638125452f0941d793d39f7edb4743018d27c8b82d582cfc05bd0b30e33a53e51c1bb5832ea67b7,z 0xbb5106a9d099bb5a061d9e525bcb7667ab593379cd652cac1ca64a3a289273a2f4c88d54aadc2c0b63d4be0c847c7887abd93483dc68b032dee9e9e0c5dbf3306b3ac1b9a8a7e1c2ff7273a975221efadc3,z 0x47813c0ff470b3005f06c835ea3d378e1ca2535d79c13f237409b08b64c4d84e053abadb2cec8d29c07c49a5f9392445cc8403750c1184349f803efc027731c5bf678f76a0776e9abca5ed0843ac4b02dae2ee8f21efb9925eb,z 0x38de3fda13cad1ad9eb94a388b5e3eb9bb1e01d72477de64783631ee398646929171a67392406bb17f1bc7bd41375d16b69c05146facc4618cc64b46d753ec96061903e845af17387f3016b,z 0x6e8b59b1efe2856b1b2ab8c0b7d7e23143de5ab6306049a8430dc511aded81cf4188c559b52578dc2cd426729f7b89ec338ca8d2f0bf1a3411fda6a4740959e2ce469511ddb36cb0a10318d88bc1ac86f6bf2e4b,(1,[0xc9656fc33187b2f1cf6f05e155f6f50f31ed0b58b03d7b60788443b2a71a0080c779eb8f014e4df58940cab118455858b058cf34ac4a1632c88dd1e1f22ec9e926f46a0f58cedfeabadbfcddfb4590146832c76b31a8a95b7417c5b21ca1c437b85bc7455f38056b7ad2278a80615c662df67ce84b42a34e7cca98cab253a8bd414746741a436966eb68583b1b28d5710097d9aac1b0c8a8ba0f8b04171dca694f6fa899269eb446c762f9c129f4d5822f2317bf607004791998cabaeb0f76c87b9e63db5403402b10c10a33aac2824946edd7b56b938f7eda782e9d988ff126df7c9a052c9ffffffffffff,0x2caa8d9dec297897dd158be675bac2ebbaa2a62f84e1ffab25f421ad7808a6ef413550daec4db5037f6a132a2a7d81e28061a37d944fc857ebce9e665bba192cd6c2c1e657cd097a3ca1eec4c138dfaf0b5dbfcf10c1923d398fd89028c7136bec5422dc578585b0bad48fed49a5c8d8690c339e2f371d9badfffd88a903e4b]),z 0x9222b5ae237f060dd0d56443b80d10e992a1c3af95a7bfe31232607760bf52d34dc978da9b21095637666a37c82d5be41d502ea10b4456f4f052aaaad61ef174faefdc445c7bbd50f1866099597eabf0b79914b1bd40911919508ffab6c8ecaae5d8272b0c22e16a6eedd413545db0e0fb473e6ba4f1a37c222405fe02c601eae18f7adcc999008a8c188833241ef0d434974e094271149d9adb010c30a0aef11be787ac7e0c70646877253a29d5caf56a21e8e899f2d677a1a14f99a926cc39051c155df7c0391174b6c227d8d161080e992f8185173f019b19efbe8ea5a5609bf4702072955affd868fdbcea3a13296fd6c902e72bdcb82b78c028649ee2d1c0cdf11fb41e678456ce792bd00a3110d6cac727c37f46dc14111da7d30d4fca8461c7bee7a8cb8ff94ce171c99cccdcf,z 0x72f690a7febdea4bb91557e8837ceed80d93dc637947d7ccfb3d19500b64f7efc880127afe0ed357b6d7893f8c0cf679290eeb6ee40e0290afb599cdbb1dbb6f06b44dc6aa88ebf23ad0202d9343b4b9a595a77442b55a7fc8de6f8a4307281b8ee2b85b399b5404d3e8c54f91c7d3a6eb0000ab1b8a9b460e40b88a86cf7,z 0x29527269e88e82eb57edef774596c69fa69e9623f77950cbf77f95b6e2086173d8ba13ba1c9f747db155c382e59847db7855646195e7a094b06e5b36d9a13b9dcf8585a9075c51de815f668a05cf76026cd04a719520c10257b4947c9970c662d67f615fa86bc3761429f0dc3c17b135fd5a07ffc51b65e51805cd35824a7a72a58565e12d898e8e3119510d9d56e1c9f2037110b3de3d70ab9c57e20f0357bad705ecbb48cf5c7012b,z 0xb866eb12cc43f84847ac174f481d3931f7e03a9ca2919d9ea2ce40d352c71e46892ffbf079b4b48e497885592914b710491e7316c50d287aa1514d49bb85ad10eb73593092d47d8256b4efde4544b51f920dd0f4edf93aabd9e60091ce3d2a75f167c4aeee19add52c5d8de589473b11de089b87d39b4dbb20ab7a7aaeee0b10cf3605c324ec71dca9c5a68a88950d84b69ef0afa11d38de00c817ed021c287fd6fc2c0b7c0a9fdb9e21c6ba4ca322667ab65cc9e9726512ca55933880eac377cda71190b2c7514fdbce437ec0d911df2e3efb,z 0x45123216c558c125eb4debbf11884314f2c7d631eb0b2b997404014a75fe7b1b1c40af3f67fb1387127b1046eba43a27e98c39bb31c970a37e3120b68a1cb80d1f48a2ba4c85f30b2f3703ae103d2516ab31005d2290a7234188a80929384e617781738deb4eb460cedd6631f1933abcaef2f44d1e5184a3f2474903,z 0x1d7798c3201ee551c9593ac4937825988a063b57832e852637c1139fb3450f742612a724a032316c769115cb5b1a5d26c528d6d85ff6f9566bf2e1ffd7eaad99f6fcb6603e5b8f96e413a5f9f07489b5eb8c36c8b00a8b720c47cd6baa054927fba3c89ac7a90cba38c9cbfa77ade875a06d62eeef7e707eac0b434dd6c21aea0769661c9a7158c91ac3f8c51268b28e2c339ed05615b3,z 0x25a2149ddb5c600c51f5c93f3f90cd28e18e5b00e1e0512e44c07d3c8b9f733be3a79be7024089de96b381e83c74bb1d02d1f4846f3ea6a15862453147a246c36e7fd355f61380479735e8e59ff44341cb8e5164d41089175b2d4e0a61369d63768aeddbdf79bc260a76c6f6a7cfa2248ff070318e29d4aa6ccae6eedc1bc3a77ede81b49778ef561b06dd7ab1f32705074ec6eb870847fee70fe354b25e022b0887d54b04a652ff7947419a5d3b52ee2623a43144a14b08a349035a14437b8360199d5573e9812e5d91507ffadbd758519f5b860c21ad46bb40f6b9471cb3dfbeeef279716439e89627a3e4cef95f73,z 0xb96b6fe47aeeea82566e2c43a8b2a5dd0fa116c2d29bd2452e1cf7bb9e417b3594ad48f138a27229c459f5568045584f38f5e3e5cfaab38a9e197ae72dcd9ff09e1f087e5254f54c480ef48bf592dc80f62cfb450ef0670df3dcc5c8c1cc7d886081768df7a5912edeadf36244f8287546c56e029399e92864c0c164067788c12726ea13506c66b1e5bf295bd36c978c242d62a5e7db,(1,[0x1fd98ce0d4c66974bfe5ee10ca1d7da25f621de413910ff762af950e99b4e4f35102ce18e6a0de9afdce1f808cf424444827e1b643a74a56c5302476c7036a535cd220038d661c3ccafbae2dd5cddeba7292894c354abe91992e169367e39c3bace98ba279b4509e222d91fe5bb39af268f34a3f3f96924db3dcb85f09b84137cc635872e2565c1f242ab165b6ab05f6056d569d8479acfe9a8d5a803da94b93a9b82cf91a1d3efa6123058471fbd4f71f73add09876e1f427ace8f775df1fc95bc637,0x9dd91e840f4cb6db9c3771eb901f81f9f789dcc76d01f8f7e4d7bb87cc8fa4e6c869b02869f0c330b7cdf8bd8adcc6a4b3430ac7390c4093d99ad0368ce8113c0b385e167c4e6c0213ab9b290f364d5abe8008921044c22817cc238c8997262d982ac6f0f2b6e50ef1a5fda23e67d26532cfababe5284a3915ab856860beee361947ff97ffffffffffffffffe82876dcf65f840837207c78c487544bb4fdfbb]),z 0x65b022860a932fa587ef54998d41658f9afa2b1c56e304a2e67afd9a89d32c75ddd1faec97fc2446aba87cc8ef85cd3e1a18154ff12d23e15e074412bf4ac8e7f82d3c4ff3e859a2d267b2d239a773dbb3be8ad486d5e231e1bd349eba1f144615096169059677ce67d134ea92a3e109d85c28a9a69bdb50896b617235c6864d56b52a6cd1889422d10f02a30466818a57f181c196a54c4250822b749cb28868f7c4e4b667da17aab45dc8d5815e4126bd6fe2a09c93c2571a1be51f1bf5a60108519326c3c1fc74903,z 0x1b63ea3fc50fdf39e25ddd13bf91454f9062130eae24be37bc52d406723f5a0bfdf75a005a4cf66d2fb2a77f85ceb6f0f134b45bb82a92b1b2801fa951266d5393acd4e409ebe7aa563280220d5b3b2c5a5d2c0a01917d393aa3e5cdcbd67ba404867ce62a7cf12178b14b62d8364987e91360c69a705d3bded58829956e59ac0291276e7c70a6464c55fd228c73f422eec0807c9ac67fffffdd62120a293f3fec64f105bcaa928ee217cc46a3e7be5a131b,z 0xb6cbdc0c4a73676c3825758b4bd437087adc82957d128bff4157eb3ede52d9a50521ea0f39fd07d836fe28a9e0629dff8c57c6692e1a1ae2d3e50d6272aba99cc55864a07fd2bac04b523150ec585d056e18bb7ff3ab5e032edbcef0de89c8d5948499eb881b7788433f25e70dbd4c06e878f86a120f8dc8ec6557f96892d1128b260998748df11e478a900ba30579d4404bf5df2e75d21c8bc71031b319f6244503636faafb50af97b894c1df3,z 0x688070748ebe45c892522fcac1d44512edb665aabef562974a86ab53240d70cd93d875f3a6d1a3250210c0b6764bfc725a8285a49f2e36d346a3d8e4f88acf2894a5d286eb08963ad660f59607f7923a0e76adb0ddad184a8d3ce0699bf8ee60aa2bee8ae6a19d0dfa49ceb5ca85be4f962ac2917364131ed0cc794ff69caafe006d06ae308d94eea55aad4bc5210611170c647e67cf0d38e33ffcf4959ae7de457261fbc6e0455050c88e1cf5f1499dcc8448ac80a14f375f248a03745a496d6965eaad7fffa042b,z 0x41fa4149c9afb316d039e3affd76efbb177ec1d66ddbceb83a0b5c28143029ffb91b33a722e434d9d4409537a802c140a5310f25772a9d71385cf713b3e8f5abc68733d862ca8c3e6b1e552021fbf061dd009a864f20e659a476a80629adbbce23f3569fd7640a91385863fba295449382429bd593212a433053e46145abb3efe2fc18ad25a05dfb,z 0x23a5b2058f6193ab3447937e056fc1b3c1a9bf2d8aa75a2a14d6a613b229a2ec2c2b4b8fad9b75ab7e652ecee02afb03601267ee4fd51f96497109c8578c357b315df93936a1c19c3f3f5b026d78850f8b4bf7981e5429bf3ee33b500e2ee6f1878737fe37418f64a66942470d4fc8f2f786ee487d758c7054819a5933,z 0x3e1d43b8737884e5409139d94e69533cfa320ea7a6565945874c03c921d1edd6092d91cab49eeae361dfa8f79e8a55848302fc68b0634df1d9bb527756af2703489bb4e0cf7a7a6b2ce7c3364c6a1674bf1561e493f8e1c014b7a03a62df878781c01286b4c9561187c211ad18669f6fddac05f34bffc15eb038f1fcc4ac09d85667d97abec3a247960102da2bebdb76d253,z 0x35bb5d462aa04a8ce046c549ce22ec25c2f236355b4f94c9072f10ff0a46133b00515d221d1e911b09887559c9d55201240c58644bd6b3da2b5421f8095bb5cadc3889c9245d4260cfaa3dccae46b13bd45436614a44b2c713b3844a0cf718740383c0ac9fffb4bd3,z 0xb1ebca17517fe3a399c0f1a4807accbdc3216ad75f306125349153b245e3bb42f19d9cc4f9dd3f95303fe44233a47e31e91397b2e8d46186c6e0d6cc480dd5d0026501289387608e2fe3f2e79624e65c3f0022d14d58618af6c954cbf88ca6a360264f1ad1381a819e5b259961238eed162a9a52009afab1f367a5437d2ceea05489b8d83e0c0797bdb8e01314cfeeb11a11bcd8fc441de69c0eb3236c1a5e4f2b5d4da248554bec0cadaa9799976f491661e411bd1e4c589ceac78c008c09e3047,z 0x14979e1d33cb2e5f0088d1808aa05be38df99bb929ea17796f159652efa1771feded7048455c55efe115139844e969b10cd888e32c34fe1914b96d3fa9eb1b60ae614d7ed5cbbd31c22056391141db1aef45973f9757a5b8336330df32d68660892d9e9e720aef2db6ad4dfec12b4d967d783cce7f8d99ce8132a36848a352ac208c5b433f1e3c8d80810e5797bbdd53f94e179e926ec3b631b785b4f9cc967730db2ebcbfd6567721660a6f3d4f2c251ea7b90993478fbdee0b25df43eb7,z 0x1b9f1dfa59aca54bf93f37e3f94bd86c85083eb8fa2261020befdca7373758af2ccd8afbd7242e3d7dcb2df5cf80b8a15d316ef503ee92b4100cfd44de89f34540ea50c837793a4d9650328ef49d53a909eb96d266352c21b6c4dec726b13af9097,z 0x199354a4da3d6751bdb640983dcf705c6ae02a0266a1e7b00ad86958c35c1de4a224fd32326f8f56c34a9c8fd214d25b644d9b2a0f0d377d471f116ea7c59eeff7c77ae18bd49d4724bad0f78e96536b3ada6111ce5dd5d6359f1a32182f837052bd7,z 0x468b3d7ea2de1dfffffffffffffffffffffffffe05373db5d1fffbb697736fffffffffffffffffffffffffffffffffff00c57,z 0x7f5573e96f39875c9a45dacc1178fecfeb23e3e44f718fdd83f620b687b568dfe614506091ef344e5bc526d51c27ffefae54fcac74aafe99d0439a459df2124c663f8a3f132a4535199ec2b697293e3c6a5618b7d164fd562d9724968ea1c35249c12f91b539a76360a165de8fda660a7fe9338b0ba692b630ea3e31518efce452ddf77,z 0x48863f937fc178a0ad16a46caabcead079d552a06175183af3cfcb3c78e856242f6b88b8f6e58928500296038b29c9b4efcd3d1d3a1571a7c064c0e99d2addad9e0545faeb5b779f5b76e7a1281200ab62daaf06972868bec6f856fefe2aaff2582077a4db3,z 0x3959fdd996d456ac0a316349e6268abd5fa515529472ab82ae6fd9c3ad053cf283f30f45b251977e00d11e3fe896bdb48a28451f1b55035f3f78989069db371222e11e3c40725de6cc87f4bf448743b358f530d9045dd9abc7b650fbbea896fed047fa10b9dc4b08a5b74b14385e4ad4c5dc8e4977850fd07e3ef76b1a7ded7e36959c563784a57c74652c7952f7b5d8199da8ccf4cab8aa3fd207ffff,z 0x946c3312c6ccbf2633bc093248726fdf9d5fba015561c2405748aa87d3d2b7f81b8570537d7ca3e5ccff746b7fbe3182beed933c54665ef80564ea68405b85569af245bb56336af2f354c3eca8a7d3437d4ec09cde528d0ba948dedfd4b1f3babccd0738ca3644581cbca8e7ca4891d690243763c3fa71622d1adb6d5652250a4148b416508a85f2bfe1b89509ed60a87,z 0x350e24d09edc5787afe89167632bd07d0d39c9a2ac04fe125f4ef655f4c02cb815d7ecdd48dc82777481a835af30099fb6c0e4af6061d709af6b1e5e64b1636fe0e70fd18ce5721db4696de3b4b4569180fa028fa041ee507a8c48359ac40f067c9f856171b312b50c79140ca0e19b99efdc5e80992df3a2a58c8c17215cf612652e143588501f161f10e132ba4b7425e11343,z 0x1eefcee903fa5e2f49247f330d67649b38cf2fb322ff0eff99d56ba4758f1726c3c8cf04c2bad6c8eee87496086231e5bc54e92dcfe1a0dfca236f12ee65d8730c36eeb73efc57d13843c8917326b544efbce2a4ab2de5ce91cb4b7d9f04160d8d7050667098a2b8d60d4b2c40c21899924f11e11a4808d36e7e7b9897ed8eaa451b4673,z 0x5004594d8ec4d8053834af6898e00aa271007128c72cf512f4f1b2a108ff35ce0e6eb30e6074426a303edf644be61c3cbbd167dbf37b76733a9726c69ebea51faf10460d00fada35a41822f20e4219f3352caf8d56db384cbf38dd93b41b6497afaa2bfdb95d08099497ffc9829845dc040256909600900bcc5d9fcf0725d9c06a649691a8cb1aaab7bde291e19909f27d30f7fed6521b,z 0xba7ac5047b53bc8150def1fb5d2790c570767b615f47fc9ed37ee4bbd1379af8f28bc6098eaae2c8bf6e081cc73a8ce81be27aad59c284b16813a0ea10f6f2c1c36a9bb816e0e842c6e554fa1a557e601cb65fa00add079ee9f9b314bd2d9b3,z 0x639f01a0082dcc4fd2c5f4a617ae8ba094427b93c4504373d50163533eb576a5f06947d257d709de157586a7faac0b35a5668079ad2b460cc56ab8a05261d9ae62be12f85a7a113caeaa9b0f3a452e30e4985e8db8de2a8e397a111d489752160942b5079beeb7a66d53682dc46f97c911e0006ff692f7,z 0x4cd209107a31992162fba1d3685dc2a2d0cb661af8696b818de5fedff347256c7a479665e16d02a0167b74ac94dead8e6c4af1c8abf51a5d245fa1870d1ce57a4e8f826b783222e391cf830169df7be045b097f50070bbefbef35092e4ef79e694df9fbe0f0d2b6bac98d202b06968f7dd0faf17c7fadd1531e7511e3c34559b38edadddaf604fb810dd2eaf2f709e012accbebdd5a28f81dbdb,z 0x35a12833acc56ab9958d159f637f78d1c13cb149308128a8b7fb4502917269c910dd18f5bc6bff26321e16ecb3d077ff2bac0a324d7457651f05ff3b7d0162ba5806d51990005f9aba8590aa2efbd96149fcb5ec56283ada230a07ff3c148e20fa0f394540af7e34ea95edbcd800aa4db3,z 0x19b76b98b5b871acf5ddb74f65b9b549ceca3a47632d778cd322ba1865c8640045329bcae4cbe355dd3fa1887f28f5aa8cca38d961e0018dc256f0f53d81e7a01f65cbfc6536b064010033f2c601f0eef447fab16ffac3,z 0x1d07a060ab54048ec7ec425835b114d7e0c7af863f8f2f9a56116f7302c2b983f7c4c3560c81155724220f8467c622d02e734eeb9561b8806715a4c102b140be141f4939801d5f05cd81852a0d9971fd240fbaf8b4812230c5d5aea25fefa0dfa815fdbfeb8602b0502781e9c5873536a099aca5e4ed7060dfedb7aa7755ea6c9066da0a0f017b0e640c7780457d34398b3863,z 0x50afe14e0cd941636b7dabc93b4cd76af8d2c36b8aeb6e541f1de1c2d816734f607f8b28fc01ef8de0a21d29af9c84e0380f8d140aff50e9810de313d01b21bc685acb48cf318cc05a45890d3bf56efcf0e9b3db91848cfec0423f7a80078022c08de214e76c2f6feba0e3f017cd389585d338369594c23c74c93ae6d9f1d1c8de672c98f8d95aabb963db4eb4918f5a465a9d9219d3115661860dd2e7c8d074421e4ff7ae023519a9f841803a045040bc062b8e8b596e6beda0ecdca7ad3e538bd23,z 0x2a83112f7b9ab9354a598d22cfd9fe87906bb88803ea041f40282d5032dea3c56946f8b52d12ef7d64fe48a4d9a2a8e4aa1d3af9f048397e22f1d0570585596b04275d144f8c4116990f98d5c315595d6461ddafeb6e94541dc24204a902e2f41c6b741e5f31cc27d53363463b3b7c30ac489d62e7b219df07bd0758a38150adec09ca0acf4fc453f3f96045e46596efa960c6ba6ce2e344de9ab0e92c8255f05fe46074d9ebe6191f7db43bb44a038558c164175d182a036bbac571898c643c40df22c8335260c25b95b92fdb846f4bd31ee67acbc10be2a7bec56bd218cffdd935d00ae770393483dbcaf6b9866e629a23ccd54683,(1,[0xae3eb58af3ea301371ace6284acdb4a3e5be813a496f76ede4d3f48cb6978783bf7a42fc04732778cc2ea069efdb8f3877a758617d9da8338276a7fcc724fc1c187b6e137ffd6fceea6acf8a5e9b0bbe04726c930e6880f1d0ad9f812991d046e176cb1d2c0d83ebf1a6e8e1ad2d722dedf7b76de8d0737efa51373231d7722ed1a2f4a638c26936859f3ea250dca4d955f3bda89ef08b62d371add9c069b942a6dfc71d410b0220996b15ba3419e8186fca19824a82e448cdd74afe6498e3c9fab2b11f20529cc0b0441a1317b560ef55046e16bdd36b8e4c7177e53b0247a128395fa525d95b546b7e62fe9f273844d385d709a2b73b2297ac6ff0eb158e3c0377987570103ca507ce5780c51a4a772fdff15cdf0176951034153e7f2ba623b248be4bff,0xf73393118ebdd0a0f5569185da963a442fcc8ad027e32bbed686722c4f6e8f9119046be352a139adf36cb8343ca584efbab06a265eda7b14a7eb399751fdb7e0792ae92779202fff73f4f45b3f961518ffd20a4ea404c480059271d902d1d601db6e4b744c0a7ff3cc152eb73ff]),z 0x1d96e6ada4939c5557ba1c81ec816b549b9d7a0663dc89b8236b4386113b2629fb4e902dad6faad8290a018e3a20d4ba36142e2879db720a74daddc8921fcc0172325cac8ab7b2710bbf0479739c3e7dc9e4822ab1de212d192266b2a408ea14b57ae9893972447b2fba49652f070afb2316d431057d79df4f5a50e6d13b390e5c4c12392ec1fc9e5131ae0368568f2ed53beea2b2faf977b2514978089bf7a97cf14048daea19ddc8dc10029019120c6871b0910e492956af70dcbd13d2d0e8805b0b3ce315804581bb09a81af688652961b32114a77cb5e757e2629ff3ce63b907637,z 0xcea67ac1348ef61f4720886ef310ef968764010bf322c24113cdaeaf51e28e7cf639e3b2d209fcbde69bf5546dd548da5c11a2c790809332697c6166eaa66e13d41cefd2648e8649f4de40af03bfe9d7679f772dc5cc02d80b6d740f8508293edd322ac3718185edd91c5c98651af8545f7d3b5c68fee12c359e758b3c43faf3c5fb5c47ed3485f342b8438d1dee30d3ea009d0fd6b61c5ea80ceb941c68a39db,z 0x45696a616ad612ccd9751ae4d7f2ebdb7a17ae87f9c9c1c58af622d7fea2eef5c463d5daf9b9f06f18c0a6e56d8f3871f4e76fe15d9fa022d3d47ae77852c95870a8a8a1f1d49d25cfbab9cdaf62fddb5f0347b68c181d2a837794f969df287b19f3f012ca80387137ab799e681cc62a79518a86fada615a9b3c3d13dcad32846e61babc3207c1e4449007b86784d6a5efb2b4452556bccf6b2b892288f4df5d3b,z 0x87a0311cf93a2f7c1e1a6e939d1ff5b6bb10175bb50f0d5c7a73190a771c8772b5258371c011d68510c4579bc32ca32fa6e4690fe254a757913d18afc8ceb5054eed5cb0a9a2b3abd707528be2df9ac6b84eacfbaf60af158669cdd7e8e3495f1ce676b3c25c1f8350e7c4ebdcdd2a42145c6b52647,z 0x15ed79f266d818beb6badecfda99d06d35e91562f39fd1827542317c38abf6c6bb4d1f1104d55baf26afc8afb2294838c081c563e7da7a543442229762ba8f5f58d4afaed8f0b4907dd279f8d30d5ff2d1d02c1bf8cbd5d35d234718afa34f6bca5a5fa0554cbd28ca4328d0501d9d4ffa7fd891944f0d3cbd11ee16a860086b289f3,z 0x9b4c1e0c77779e46f64268facb9e29009420bed4cd89bee2e60e0fe8a1ae060a39d9389f942090274eb8b73ca578bb1e1283134da21699fdfc133b96f0aad6c8578d92928e9099584f74cf6295ff457a043b7cd69ea4e9a1b8baa6daa6f615b41764f1bc08b83e83dee249e973f47a1a5ba8aeeefcefcbe22e08c3db6d471f5e3b3b95184ef2515d98a209b56c67b,z 0x22e50a152e1d81dbb8f002f861de237fe1351892614e51b7b4e34f8756a74f98b094e36e39965f792f8d8df47e613f92f7fefc3fb8aa6ad5cba299cf2eb646892cc7c43713e47ee169382b874e3dbf4bfa38f4b813ff39844d13a52715a4e66e506958a4b35d6231008db291cca1f3048d5e7568389f45a6265e23a922a02b63ee0d1ac20fdc2a184b81c6eaaf528a2e10b48b25289b74122225deb53fbd61c2b9adc6f5fd348172b5ace35d04deb7cc36ad6d8792a2c7257f0b84bc5d16d79fff24d07,z 0x2a3fc1cd9dc738f1c78ddca3d16dbbf6001611e8a431bc91402ed9cfce27899a04cf3c5610d6cb9356fbbc83340db5d49f4300b0a7c8b1c6a88e931cf8546fd9ac371e70e95f5b6c0ab687b1933a2e4d580356e35e36b23697a488ecf5b27eda652911ee5edfd9aff6bd98436fdb14ee264ab3fa36efcac33061278b1dfad320aa16628b606d2df12637dc9e057da8d8e57,z 0x17fa6dc8e1dbc921213cb20ba369a1cf19355c13b2f00a2c5d485351d01397cffd9d944e6e95041cc2e2ceb40e4f3b5472204868c79367e7b036ea29295b729a85ad37beb23e5fe3dfbecfe8aa481b9100fa328f81c4ee5a6adcb75807b6f9c74b8b0712d46dc7eceede2a3a77eea14012901bf1e72eeeb8cdc70d18d847ef4353ac8ed7065fcc4688fa124b724e2172aba85db570bd85df12bf026c394ed48e7f0d12452129e5ee6d0c0be71e18f7712ba9d18d4e8a9bc9315681546df9fce6b5a7e891717efee1fffff,z 0xe1b7128916ea4377e0ec16579ac580409ce10193c5fdcc181fd1cf7290a642d7865319153694e8a89c75110f8fe2c8694be25da6ea53c8a7aa5e6892ad0c704b4c193444a52456d10e42b67771c4780ea2775d278c6be0b3965c8680f588f28e0adbb0fa4042fd37a8f4c2dae37677c70c6327b2c681731f5e0f160231ce95a36f3dc27c62475e5ba7e83205f76d6e32643c2648ec78d17dc5b34fda392e68ca611379462db,z 0x3ba75fea24f94c95852b170f78aa2bd74d472222c8a3140d689be7a956e1b4dbc5bbb6510b3f12cb0028d36d40e5c129eddfe63759422dd296c6c2f63f9def195ea2ec94e4c379559dbc8958d5ad0d6b45788dfa6d0f24ae41fa743fcef86308d8ba97b01a29d138d2b272b4a4d92e9e44e3824609a338cc06d46165db9cf1c91d7d5e714e31151f8b82c1aa0aa8a75abf,z 0x9d48b88d3bdd0b00ec6163a95f3ea4a3acb3c6d2a48a3838bf72104784cb082e691cdd9a962dbc971e8508cd349454ccabd03f28a67e4eb20f3f438951ab685726dbf1ac24a22cbafd30d0cd87f9cdb15dab4e7367dda31bab0f1fd9c3dd1223cf21237dc9d62c20ef0ba8122f7b984bd10b1416c760b4b34f147d22d1c2b83735c5df9d3a3fd102e50baa0c3c906938fdb3ab60aeb081474e8f2d64f154dd2ec07a1a5ead9c1ef1bc62de612d7c004ac8d8ddd2560506f80eb,z 0x9473591bf50e01bbd435ba2921ce3e3a1ea46a24200c8496350a8e0d48dc8fdf454ae47009c8b25e989f97c1531533b0bf623392fc7964a43a04d4ae040be56e869d0f7e8adf5c8aba83f7f1483183f6c88cfda08c1c22a122132a54fdffffffffa7253,z 0x84f3d1e761000790259d9c6812cc869c538f5497feab59cb08a8be3ba12a13fd167210f1868d72d61c6579c34f5d0283c919009e5f3c82232ae7328e7b892c2be348c003fc3776b345598aa33b215b12e429a5e422b96d07d2cead9cc6f49c88b2a76e9510683c80028df1c53f9a423abd3013479dc3007c3983d65cb636cecf9585b6177fff,z 0xbd23a8c1db89842d96f4233e07477ed7f0023b0150c928b31a81ac6fab3f75414e977de0ab500a7e1f4600c9acb48632afb6e9a835beaa02b1ebe78de8dce2ccfbe3050d1f9593e92e3,z 0x439c0500238245607f88376f58c7b3f62a8ea6d1cc051144b0cd2f5f12be86001b5195609f295c6570ac7679d17978fb2b4f8ebbf0acb34bafc6b0fe8c57aba65f7e8e8e9d75ed38bf38c3a4b9f17d82c8855eb2184e781177f98e9c629b36aa20e3,z 0x22c085002d086d037d0ddc435aecd743399a60e2c05608e2e3ef59f9bdb93407016a4b68cc2ad11ce8eb48f6859b71290c48cfcd0533aadfce49f6160f8c8e0e17b73db487a544a3686d472927f81b7107aae533924d24108beee1f3f0ff7d7238929efd99a3f34168731ff37dc9ef00d00d83afebd0b877c740aac88df622298768e4ab7248c46f224fad9cb3ff017ff1e36787ac50a8f68b542895d4881889586d2a9cd3ed1700fa6d604bdaed3355140865ff8c0c220ea0546aae31eb0dea76a9681bb6107c715cb1fcd8f07e90f,z 0x4c399d7b32d477937dbf67417878a9debdd704d2709b805045e884d1fe8f10d32e43b538ff6d6f3edd2606d468a763ceb2263575877b3da45399e547d41c3aaba01965f3cbe965df8878e37e8d64b03433bbd6fd7e03951d8f4fedc9abb7cafb61db,z 0x134b2ffe35ea46261cb9353b841afef6aad6fa7e6a998576f4501c7ff67d7c28cf4e6f6ad434fa9df4e0c249550477d3fb918ff13bd125b4aa240a408217ec5f3e062f9fd1123f9b5bc1aa2ab7432c300c92d836263b9c82f977b333a64dfaee4796358a092b23b4570278b,z 0x1aaf8249983ab19bf1aaf533a5066b3a9005a0d9991dd1c2e72f36eaa5396d7e86e0f7f06dc1cc7000987c073f7b7a6fdbc4c52bae6cf12b020470ac3a7de9c637fc28ec71afbcf6cefd42a48a50293e105b8b27e5b4112d73f329ef7ece4344d5a914c59d02bbb1395d65e3796f338a6c9b7994f754526756ff8e8dca3875df2a79744a8b,z 0x250de43fd5bef1e6772fd45cfdd160dca60ffb44aba519b3ab6a93cdb84f840bc4c14cfc1749e3e17b2280d8c38d86ca4c04adc389ee890b6780495c5f78bab998b621658f3dbcc0d0c29e83c959e978d5f3b8ba8fa3f97364471d350f5e527a77c7c259fa6f66777ff783a896245b7fb7cff9f3baf8c2a9e0c5f2d8937ca121db75a13378dbb87351fd9cad872f804bcc684810bab4e525523e2d00e3dfc2a9202ee3cc25985a3af6b1c961446d5a69224272b4b6bd56fa8cbe89c27e55e3bc68c36146e5c712aa93d78ef236d3,z 0x20e5b566a000cf86c391820419e52f4071dd628a3eebce9b512cf31a1fead59da15425ab17e219b26899a08f55fdfe33acefde40003f3fc10d4c54e0adf1c721a6beae04dc428963a6a71e6656caba253078de5aadacd75feeaf52b8f429f1ca7ba53d56ff4c61e62d5c62a7eed537ca827f0e85f68524375502b97233c6a13909b5279970e1beaf78f8d64f7,z 0x7f357d0c4801b2b616af7d1810c0b3833eea7c245cbf7e3e885ce10fc0d48ab679f112d9073ad6246e888cd878a186deca9bfade93d84e07a13589007be2a38fedf08d6113702d9a5a50bc572e2a70ce5d19f3a52f14da3aa82cbc14e34cb,z 0xfdaf0b8fc2e891b32b90568573fbe9c6a30ea25234d3b2fde27c224559895ac32f8609d3ed2b89dd48fa85cf588ca3e505b85093cc24f647aa3ab3a0730533d65eb10bf6221f348c84a6e979f1e7dbf7ae730ed0cf74085a866fb1ae270d89b72a4298307e2109efae4fe5deb18665b578047e4303679b655e2714ab6c2ef40d61931fd7da2fd0f3613d4fff64429ae158d3a6ec42f8d6d6c13ffdbbc19a5c67eaeb0a1a30e7400f8a20b32d0c049366f486cba38ac88be18780a45f586f5865a3bdf4f518907,z 0x210d73e51fef0a9b66d69ec5164c7c949ffdc86013d285030e66cba5177689c7e963904f025bc9c4993596a90bb3aef2e15c8146e1b14db20efb14b3ad3f473e7d6f353e476b4c2dcb3a185818ecf93d626eb53abf9363b51e583c31567122e1c6959a85b51798a3f77cb697c70d0c93b13f15bc3663f36affd6ce49f9a1f92f242860afcf95f3afae09c4e3eff48f18c7ac99c27e600ef0ec0e6106233303ca9e18fbe2423f1dc2e61c75dd29ad1bfb39ffff,z 0x2dcd490f8e3993c082cd2f5e3d14c958ced18541d500c64fd67cbd0ad1bb86f9065164feed8a0381d73083a738be6292b400be8749660ba1a545ef58c06f1c8e417f2777bd9838689f4482449afa92285151c636eab3655425dd64385d7398613ac0df70c11a9354d59e418c5c9cc910307711bf39fc84f59494a5dd7c2b3e87b94da5b8d0b5a692046eeb925091193100f912a4e064fc6f57fec1173,z 0x3bafafcd952ea58d3abef79b4f7ef38744007277758eb4a95489bc6de9514bfce3fc08669739b6a24d20b650a62053ee067cf596688c3ddb6ab942152d41208ff4ab6f911788ba24b021ceb69c309c229209bd73e88fe4052c8c5d4e8b5928b725c1788182ff8ac53e75ff6afbef46ce4f4b4245db570df64d30d1935bba5b9b4eddd64c0a869304ff6c35a7990dff4ce712febd7dccc4370a9871673a07daddcbf09c5f063e63ecb574640ba6f670676a11ca997ff86d65a8cf5d709a3e0f1b0a3ef1748fa353e893944eea1f24104cf06ef811e556c10aaecfc997b53e8fddbc24629bda7a4deb9447efb4fdf37b4d2f58841fcc5e6eba6f84c4d2d75e5b6f7f13a72f517d32ae44dd642afa6dd3e5c109b851f827f3da726b4220fd14c07ca2b37,z 0x173ee08c8584513ef129c68c70bb4367b8b233b254d3e02a84fae73adc5d43e2098479cdad863f5c39d814517c9545ecbff70e4331662beb2c4020ea6257072d6e524aa73414256aee6d273a70a1e9ee30ffaf011c5b98d1e4253d349033682d4b3c18f1af3268cefb04464b44160eb,z 0x17fc5f1a71cc655360c1ee50ffca5f7a9562105246319cfb3e2274f672b32fb1fc927825a98978989c026741f2b00923649159b566d6a99a28ebac3305f7bfdeacd175f0617ffffffffffffffffffffffffffffffffffffffedd177,z 0x4017ad2ad4a5d17513f925be86d6d6d5091541d8e4f1d9602d857be2b80f6f74dbc5b658e7bd0315f294d4b1a144a0b208731934671eb80e78320ec2b583ca2ca561656a6ee1d691a586d8dc2d50cd4aa144c9f127ebee3118416fb5a705f5c38d5c6c5bcd05883dcb82909ccba6eecce485a8fb56f6c6e7ee34e8e2233cdd4fd8a90f07244acd6db5861a4986b299eca155528985ff1c46d441c08154794add15bb1ed93,z 0x190ca2da0b72837f630245fd5058afc01590fb09c9ccdc1c709c09351a5a2634874ad5de44c3f0ef247d0e4d6fa54edf546111baae4e5de4f03e521ffe67a01e25ce3a079d8fdcdae8dde4f7c6d40eb6cd276a14a858a8fe8e70e1453811bf290795105cf8896976b8a17422ef7ab31c6f7a9b5f48d51d23f28901eaa0d08400ecba31ecc3936e2c8932623581ddd20cde5fc9a3055d5a159e4c9f2250318655ac8473243ef3a8cfcc2d5adcb294c9d451f59826c2eead244bd2e34e63bfc8941bc31815a1393bbfff44557,z 0x260291783141373bd0c728e9ab7309ed047f274de220fee9b219a75eb448962becb20915095a7d8763d5e5779e30c8d4424d9b32cc1214e958eab121e55d9c9177769c89fa15b74ea3dcc8612bde935dce81e80d658806a527180cdc0a1732718cc098467eb5c5949042e7e2c6a7977694722f5d8fc8bc916917453f35f52e5a702216d54f94babd2f9952833947ab2a3effb8635731ef2ce651ed16a8512ba9103112e625a31d406eed559dffdd52f36d1f2492c648a79c0527e6966bdaf59171d4e145e00e81bb6107c715cb1fcd8f07e90f,z 0x27394b2381a86305d14a2fe062014824f2bf92140905daf5b3c893e4c1487d77ea22b967478967a9af1ae2e58ac8140fc1c565e281f99056c60ce5408e356f4d6279efb2fafef798e528a5d4b5d67cfcc7873453f9619387fb87753ab6a9cba61bd3ba593543886cca3f93e484d76e7c043f2436240e61403e14b371ba059115217c0ef1127bedd7779fff,z 0x950427f9fdf105011260352deda533261bbcd9da7ce6850c929fd8f0a4e5f43994c09bb7fa7ebb8e76cbcbb61e6404f98278d638b9cb679b7a6dc2102d0df9d1f435db9cbb0b4c7dcad02400105f0fe0e556e64a372a9d11b09ad08bf6af3d57742e7946b12b0e4a52a008b9a2eee5fbdfd2b3aea53,z 0x2ddaa64a570e80481dcfcff82fd0b88fea971ee4c8f224c64deb186578ebb1a999de675335cfae2d179175b4ec3a3e2876be2d3bc0f184aac87092ebcfb605eb963ec7759c8aeb5abd430d17e5b0fa4f21cb3e8d4251c606685b1fd734b,z 0x13962d3b8cdafc29a2e2ed01c261967834222a55d459e6ead74519932e91693bbc21a137272a9728951fee341784e7f223c70c74a344c49df78d0697489b310b3fee7b5dba09831128c1b6d4bbac99d35ae31c9ad33b29e04d0cec8726ba2923bf4e0f128834dd37462dd867eda108b353700b44f7eac7e0362a74b9f5510af9fffff7900b,z 0x8e4a28ee0196dbb98313999db6ab0a042e96fe9a1b1529447186dc4f7e9b933b5535e36ce662a8a0f477dc1d4ed5f9f16fce066a048d475a82235777b2bef5e027ad2a5d6a0afa7fd12607d4ea29a2dd0907a4f80cbef672852dc860e0a5862cd65a134f4727ad72ada53056900665ed99207f0329f3020293172cedafcc5a0aa898a759b9dc3abff,z 0x248979d6914e198eef5e9ec2f33969da3d1950fb4dd526a86c18cdd68b8343ff8f4aee059ef4914c1458f4e173f529e02e308ce7320b9714d63e096b56fd60e01a8962e25a341d059d3f6eea14454c54114fd3707fa116e6e0661c4a1a72b61b92c694f13b0d13568dd70bbff1cf55d7719c9daf72ff9cc1a3542bd83,z 0x1ecf614295f648b23eaf64b92b59e0bf17b4a161b1175800a153697a08118c35c6c1effd76a86bcaacf271a4415a24434422700e8eb7c57f3687b9ed4b14f2450e45ea0f3e741a43e6e4d3e58c8315174513a0785fe095966b79d85121b49d50cb39231a90439970c1793bdce36d2e219dee4ff6dce1475d4e549aeffb59dc34cbb9685766fd8936de34abacd8a9164559be2aca2bc3eff1773,z 0x1084e5f3a9e3a72f783a5fa5a16bebfb28d5ceb52ab35756a26ffe52f3c4e5e78ffcd027c10b86c2e88d75f18eef3573ebbcd98602754f276e9f5ef25001445e45e25e42ccc30d82a9573f2b619ae8be393d4443ed95420559699f9a4e9a76ce63a2c0c48bda5caeede050f5b60f303091ca845ea52e81061784cce3446a6bdc6d554c10b581b18ef014f73e66f43a783fd8fd6f64ea1c7e0b81ae2d78fa96966529a6e56b6896107bf4f2c37f97569814030ffff09807,z 0xcecf0467379b57a16b227acdbe99e5273d02a694248434c605cf4611225706ac733bff0e656e027a0f6f51520b215a8f5a0ff496f88a467efee8fac93a696dad6c1634cecd0f7e5082f9c3676b8408865b91840a21ecdf05ff874db27a08fffd2fa1aa24de7294a82b34a15a91d8a4e17f1de413e63b4d641ccb03d159a5a880b31a60fae3d94b990e9052915da75eea87c9aa59bb37550922faf065be5bf5d67ece279974aee19d343db4cb048a096851b943552017b7831adcff9b045eb6b86f4c2032392a1cfc8e8a08108924366bfdcb200a64234368009176a676640d5f6fae0590273ae408bce2decad8589c19872b36e84f5900093bca84bec169adb721d3e6620364591585622c64ba8a3c1c5da9f768e701012c08297,(1,[0x2ceb84bc7a243174c2c340e75b6566781d37a00e7f5472f3a882cf7448b7a4090cdc306b5aa0538ddbf00388dbd7bbd68d93477e7b1c2f2be1fe07f685fda187c373b8e537bbdc2dd8d4885995b16ee0de496034ece53a7e0cf5c877b7e792af46c7019e50b360b18eb4d3be286038a65d1bfcada1cf07ef0881a92627dddcd509c87c157f5b603eb3416941a9edcf6a6f94580e1cfef655e9d19422c7a43a95aa5652695f6c7c5767f0a1c3b430d8a727dce324d2221837642af329494caf455fcf76b74db71d71f7d462d23ffffffffffffffffffeeaa1ffff,0x28756f0510ae93b8d3b28222d3fe64230330e1349a392af71cf21ecb19d1045a177e9bb0d97a94de1c1f1f0822e922d80a31ec28d4b727cbd0ca50a9b4f91f6df868bdce4dc0615df0d6fa70b3cc40fffff]),z 0x1e4b5d939f1fa40a3682796c6c7392ce458de9a1eb71124598f169250452f9dcabcaa7296cf70fcf75917a40f98ed359a7ac9a8300e2eb0c6691c8a19dbe5d105f7bfcaae8b72ebe1cec8b3533e7a99e2f6b94f3c387113710986efb10434779b049f49812fe3c3eb2521bc3b84de56a1f641651ba70bb,z 0x3276226fe4dafca9bbb733c4866804bc29c89901ea166d775b9c198409a795a6774bfa9a75883c48b3beea359387b55f1aff658fb9e8b3e8a29cdf56bb8d1b567e70ca64ca7ea7d12dd1c8535b6664be128f42b9ee7c8e1370cd5aab5216107e6a1f52647,z 0xa1f468e08417faf3b65d04af33c7cc6afd42061ba8e2217740b7f11b2c7b84daa7caabe47975cbac3e31cee3301f55131b504f18c121076efc1112ea93957145abc617ac02b68f609517d19713d955e81426ab8bfb8ce5f07af7cdfc9e2110d4ae83c0709f976c1673afa94f99e251def09e54c42e8d15b5a05182d16e7e750719619ddbbd17d6bc1d38fff,z 0x9f4aa31559238b4ef1a913a48327cb9e21baab9b0a7d84757355708a8dc7820ae236e11dc7ac0bea1b7b36ef980f588c7c9d78831acbc66b5ffe45985f266351ff0797a4f6d75bdcd780edb94051f674e24e8b172e8f435a55f3e3e94c967206086cf66fbb026df4c3308a454be4f962c4fd05bc6f5ce8ec7c98a2539b5b80016c72ec434d7339c772fe707176b,z 0x1433805e288f382616c76f1cbce2d056ca594f100d2a51bd96adaa521ea346c193b4031b1284fe29fde0b073dd7bc1b465435bf02f354c8715a96e06e16dcbae0080c3a2da0b3e9894159646696b6a76f370dde97be9688bf078e3ecea2047811cca40ee61a4320599d40f2305bdde831d56561b003a7b9fdf4a81e22697eb32dd32bec70635aeffc8d0d6f4b58628b89e3d2f7e68a25ec21e7781a8d6a7a78de253bfd3f0107da7df844201e47,z 0xe7500c70ed17170044ff09af1fb35086884b85070ce5c9b8da2aff7f1a7dc34b03264bdd71aaa63c3522562932245be6a557196a189d279d8fb6dfe2d4f3f4b51d0958d4b3b146bbe5f0ae9eb0787f3c9a58a45c1a5fe35cb78e475f67af399e6bd830577a7128ec1931e5665323f4757f4237a0cd3c6a2305e34c4e5b78feaaf5bcd45401e49d24122e3d1e515631cbc3d09727da1a759a884fcbe82587af4166cb9afc5143aced29dc675a60efc2c51b9659e4004bf6fd95ee62cf6a73bd7f267f8594c2daca337e0a441180cf6db6862b8228a22d72d62c76fe512f78ca9fe8040e763b6d11226d0a3237fb3faaf95bc0eb67bbf112b9076600f8dffe85f5c269c27fb9342fcbae7e60f6ae3098f308869fee6a959eac9a1181fbd5f5ad605fd941cff233efdc9aa84bb2397ba6f2fe7e5137bec1b0ac0651762ef2dabe46cb2d8a2af683cbf63110e39c4d3cd26a4156d1a515f758c214b670667921a42c5765c51540760529fe5ebdbd07a73,z 0x16dc9895cd5f6378c4f82f02023369b310377037cdbfe42eefc4dfb561f01a88dce058ccc3e147759bd495806e358f52584de83f0433b973bcb42f6c0c6cd93e84b7ef0a3c29ca6e93c7b804651afe7f38a5df39a61ef7370cc17b6b339affe602c0daec9783ed353feace3ea686d39a3b7559d5acee8a79ccdfc5d2a0e81c3562a77ea98833d664f3d755c50dae51773a22f24fc5515b3e11eee9f43b65ce9480bbf19d7418ca23e53b4887226f5c8a3648487e755bef8d385e60b,z 0x823fc5628621050bf372e4789a5cb1fffbb5c0595cff3e73cda4fe9fe471e27cb547bc1b0fb68a434b60ed4d15b1970edcc4b703f827a21491e8fb9582bd9f5f10e5f2ab8b1dd3fc12133668dff1122be64d3c876311e431cb13b4698c3a324d8d054c1e1c1e7679f556faab1493f8b5557f0c47e5191a43ebe560212e7cb252d7ffb3dbf24eca9e72664814697d05c14781bf146546ed8c67c4a59823bcf1d3e1f1c2d0feaaaad09f547cd7f6f12a00700324d36881031df259538abddf2d91688f9e5bec6d345e39bf9c19f818fff45317bae311fb0353668c86261d4b135e3af477928b296b445da212479275ab7f531551ffea54bb8c39e6064a17ce17811ac343211feacb7,z 0x142b664bc88e5f018a7880a28b363ba85d9c9e596d4a684c3077f342bd2cd9181c5020bbbb36791ecdcf98806225de1f4bdf7d5a1e8d64b1d105544bba3e73789310e72d2d3514cb6a714b2ca9a8f32785aef327a8ae3dafe0605639732c41d948dfe79b4a346fa419bcb3f360d81864dcfc2efaa7ead87de71882f1b2beeca03a1b55573f77af74ae7188a126dcddbb993a6514a0d3b71490ad86c1e8483b17e908c039fed68bf635b794eabdfe18c0817b3abde19786cfe0916c35d3d8abdb268898a7695c1b89cb62d52e30d750920fa2a1a1dad46cf15563a7bcdc3690b7d13e1dee136ded510febc4c721931160b43fb783d7a5396afae84e3931d439017695c088525356ca3ff27f7bed715b06d9677f677059ec0acd0bd6ce7ce4b16cf0c97adc6f686cc0960060342660f3e5962eef2778c2bb81f6aab6d45eb8c6728bb40b36cb6a6b4e6be47f2e4d86c8e2bb5ce47fa6fb,z 0xe95ef76bdfdd7d29cc1af40137e0c607769b42ccc2a9d40ebb228e1006b13b5a69270860a9b85902b0d04f5d505487437f2908b6cec90ba01a2da331ace4b138c01f68ecf9447dae3dabb172f23cf801d3db013137d66dc1b67f85c813bfb7956eb66e1a80ccbbe1655c10547779803,z 0x2630b4e2214e820efa9438f8e1a8a515dc485c9633bea292e717a6e798ab32b298a81ae7e000c561e29ec1aa078408b23e7950e99b5ba5cc29131715eacd1b5d041534341051a2b84fe5fd70601a42af9d23,z 0x26d86f34eeee7f51d91d7a41894cfa1c5110af29a8aeadf1ead3c6f0ffcac888ca3de77a4f1371e039dac93306d519b248ba9cce5be7c04084d49b24d3a5e375a91ed0b9530038cd218796bb4bdbed8084f0fe96b012749587c9a25dab315ffa1d339b08fa42999447cefed2c788dfb705f0db71035acb6cf4b326c39664d1bb7ee32c0edca8898b2a0cf8fabd12111cbea581234797aecf14ba13e719747d8c2fda4c011b985caa2ee0ace4aafb6a9072c674ac358e113fff,z 0xb82a9753e9cca66043dc47dfe7f046314d854cad4647d04171b30c1342fd15acb8ac0e291f03715db21cbe2ccd70d077090a8dcf95ec1f929d04ef01351dc06a18106dbd8ef22512156a48dd4e812fb,z 0x431a407cf2f3548f713b315324ab15b4f31662a370723c2a9e7262a5699debef6b54b9365c0c00eb9f6ee168be00b4df0aef50fffb1f3a83a469c532a45013f804072e2ece222240eb0f5e37c166724f72d3357880dda84a813a6e7e7f971a3389144a0bc8ed4599ab709d4db660a6d57b60fddadbf83720e8e5832146e3acbf80791951f6f6e375457d93970ba5111186771a376d8fb1fd642faee282d6bcffe32cb1563f4b999c7259ee4fcee4d9e2f1bc85fcacef16e7fc9a305ddfb716a691d377fac439f4aa000cc940f3baf639231abd4409dccbf7cd46faff6957,z 0x150dc0d3e1a817daee7967ac8aa9d2215de3d16847e487d2e5ee62990b97bfcbc35ea1b1af4495d8e3063043b984ac5132e10eadb73414e2ce7e5dca6fb4f6f90787b257a69dd350c32743e94e9fbc418aa747ebcd80b332ba6a1e45a8bc496defc09778632d897ab8408a94b4ec19d24ffeab3630541cbabf3ff38e8fceac1012b4259f0fa89f6cc3e7197b882d58eb4b14b3a3baa4c82d4a2e9fde60d52c39f9c257640d01a287abaae330b,z 0x38219d4018c614cbe3182c0a6c18b51f73f726b4b15ed249161dafd3317cf0fd071b3dca480117eece0445b5f5d34ce2b8e190e383e997b1987ba0f43314a254c3222ce3efb57b11e1d6a34182da63a085cfbb634582817d5665772fa41ec88d1f,z 0x26ede44e1a9ac0b149e9bfc91cb6764ee518a5cf75c903f6ea2b64ab812e94ea7ec84d63027976a1e8283514635ecd63fd7a5f85a85e785453d4aa07242433287327c61447b0b85375d8e54faa1198ac257432507d503db672080c82df8ac743abbe4cad13c4162d95b133dcdbc2deda954c870f12277859a357b8fb160c587df56df562a60a719155257c51e9aa0d9c5cc3c522cffb73309e27437351c6588160c696fcd7ad96fc188b52989db61227adafd6f8c40d2bfbc72e711b11b7421a3167a0d692227c75dfcfa1bba68ccf222255fdcc26a05f0ad34cd7a3730c0001fff,z 0x9d8c75a3ecbf09714843a0023f6e62e6f6118f45a8fdde30c5f62ad1e81de8548f4248934b335b9b735c38e10c0835dc9bf4250ec2e410791d7ec32894794943d16251121cf8a43f0585c0ee3a539c98375292b9d14660553223b923fa5dde6a82e3,z 0x5c366acb0b92551bf5d7d5aa6c4d8d614f94e8ee5aa48c0a643c650e8b597e9da57123b6124a2fac781fb8812edcfdd55bd9099a5093999049cb248a398b880c3ed9e3980349cf2e3347c1290e50eef5fe7,(1,[0xd6303ea0294357049937b0a1488a6dbabf9aca00c599f0f983a116a94877ce6676f4610b8c0d51611ea32de9114503cc632f5b426b58e2f550bddcc52b26403a57c50ca88fbfd9afc05fc8d5aed57d8f6b9b7f385740b470fa7a59bbb54894824cfd6a18e9ca26fac24ed1e98b47d887e0b71b0724c7cb3603e38a21cd57336b671402b112b7782711ea7ef2d15ccc0a412f79a71dcd30ece0f4fe5746642d4bc80fc389b394c47f2e180794142551474cb9e33bc4755da52c6108b15984bd0b1f32d1865e89462a7436a6a91090c3b5ab2fc731f5bfb5545dcd40b896d282c05a77c15abf05d50d0b8efff1da56cf76970968b9cff8e212400dd614ae45c22dc5560ccdaed1541cef6030e218957e37e5f3ca4aacaeb61df8af2bd16364e0ee86ec85aa0298fcbc3d1b01664ea0b7ffd55f0fa813f049fe52000a15c88d14bc256383a0fb3c5224adcf8af821a3a5170dbe781fbfce7f,0x38c3816c24cbc3bcaf9a17bfe03c6cdf3508813c1876ee5e5118a7704b45be9e47131fb3699cacc84d51b06837129d75f04d731194482ea5d93ded25ffb26d61ac7ff67db587b2f82e9fe8214563954ccaa99785b35b654abf6a00c0be910a82fa6ebde82a15cffbbff41dd372f735c70a7a44591a22f6fc95c20653cf33e42a0aef5edd0067152fedeccc57ffc385b70848a956a8e3b500036a97449b71977b8e5b3ace417fe793d5e061b594ac828634bc6e577d367e560813d7cd2083c6bec9592310e9cb608930204f800152b985cc6bbcf0ace9c70982e4503b4167587089187bf8ec84ee24910d67bf941e1a6925b6444da4bd1312f7f]),(1,[0xe1f96491ea8f5ab0ad99ba1bbfbb678d06ca665b49e991df32ca4136f4b1cbc3e9368ba87c13e148e60327e1965af0f297ccd4ef29eb5a77c8c5e7fd07079deb58ef4bebd21289fff01cead4cdad186550e15eafbff1794f423c30b40ac50557599d6015082ffdb38e82162f2405e794aa06397256893ce45be193f0c623beb1440bd48cba0b849857e4bb2c1f999acffc50d8212e2331a7a833652bbde9cbc7243f7d3146ff52c59c3b9cdfe81b9c7d13271ba88f4fbff7d3105b8c3d69810aeac121bd8087457be0e0c822aa6353815cb37db2f2a74b1d5fa9816b9cff9a78578ceac1018325c2ad2ae20753ea5083c6f9167a142ef2274a056466c56179bb439b08a61a999e5ce434b58bb6bc02a50292ef9eb131cf8145a6b4eac231219d66282484468d949a08dc007f2b11b1d13ce2d248279a75e9d119d31b08d8cbda1ba69d90bb3f06a987198deda733c5be89c50fb691b4cb8cf1b43ac4344be08f25453ddf64120de0b516abb2bc8c224bb33dbb282fd5dc1610cb0a1d7fff,0x162364cbe4804fcee8c6765348eb4df41a82d5bce03c7a4e9ed8f97c5d3e259cecc3d229a590396f3c2f9c1d63cdd50e66f39d71212c4736f3c9eec79cf20b8741375910f49a586027b96729a6734a4888963a10776bb834f554b96ce3af478cf1a3daf790e39a9bcdfa6df884ea9d9136cf9d1e9b607427668a8be42f1b9d928d5fba8d52fb1e4bfc70ae07c87fd05c6545de6f5aa9cfab63f1a7b1495d915e7aa973e87398058ad2cd7f9dd1118cd150b273f09a56d3c2d194841ea80cf4ac230ccfb475346de7991ba48c9822dbc8e4e5b1190ddcbd7b7e2ae288c058b3c321af9f14c9d8e387c8237ffff]),z 0x17a96c5d25f7b46d2950add30769361a370abc13b7c0dda72271299f9d0e2ddc4e66f30c1849649ff10cb9e10342522b45ca3f8e838b259e462cc3aa6348a50aa7edd556db66fd7db84510f5bf1a8bc8e19809792b8bafe8ee3a21bab7c9d8a1e6686180c1b4d74d5f8192f2ffa71d4269c35b4ef0f79fa2ff8bd0fd9b6ab2fe98b639d5a5c3f8fa4f00954cee45803b85fcf53b7f5fbb5564519373a09841d401c879126a596b15bdbea6e1858873693ad70387e0d47d6db7419a70bb03e3c95dc1a2fde17b368ef4b90e831da444bc1b344ddbb753f8c3889766f6da45a22c3e938ec1cdb9a3145504be390f9a6977862c4b81c60a5ad86e0e6c880a722f5a96c03fa6f8bb2a20aff945cff4607b955c569657b8edc1602b9a96be555ed0defba341c8b88099b354d6ccd6e84bf28dc698d321e22ba4f2b6331784cb02636f5f05f8f55c83568ddafe945c0b18b65f29b277d67ee63baa5da9b7ad2e7ad527cec3a0781eee718c171210519a0105a1e226f0f00ea9c3bccb665e1ba180f040da844daa046bf2ff0ad4b5c2ee7d0c3c82a1da39598e11b77599f59c111e45df0315f53ee2a52223d655b160884bcfcad42e8274ee5f407e61e9c20c62ebafce819ed324cc2d7f27d3a1da2175bc985b7ad02736ffff,z 0xf1c2ee002326cea27a2ee538ee3adb1f239a2e64de29824e62bd2792b567fb5f32278d34b93f47c347eecfb5f42f11d9d265d5c49b15e1647d9a05b3f1ae6c9aad933618f7eafca9a27121c087c7932d5325df0a0147a066f7642c2fc9dde5a2216a7fd16edee4991c3494f27200cae0955fa887f9ef4372aa9e594b1c2b8e23938afdddc79849fcc2be960048dc79dc8c6dcd2424ec76cf0bb65172ae41d37aa5ebbc88c330c6cef444f0cd8428ab7a2037c834e043e08229750e48f47042c70491d0ff56b61dfd5b16b66858ab5ff71f9d07d653f137910dd2eb7b0332970a8f322314ff4baa6dec5eac1b109c9829bc8a49026eb9698744098118c45d83868cc4cc4f6c25938bb1b9747bea488d8c2c6a819e1e37dfe2b87f6401738aba367779ecf007bea0bc1f471eff,z 0x2ee5eee60d573d148e3bc8abc5c38980aa30ce9403f2e77e87664cfa8015f124c676c4e5b1d6e0b98cb6c9b3c908f3dc84ed548a884d6ddf68aeef33de47387102d10cc28e3c139f37cf3ee1ec9c11ffeefb2b4f8919f35077daca294e06490d7ca55bf0a9b9649a323dba1d5bf1e4cb683eb9a89ab3ec4c77e9a20d00020fc20b6ef3f8c579a31666e8110d10bdc30ca5c5408b11278c3dcf4656da6202237435b21a42dcc2386a3f231ac0a0ab4b1a626e547ee7e9723a7f4fc0d56a93b3f1c74a5602b91d2859d89cb8d2950c34516f0f158e36fac84f0e673,z 0x64ecaa65abfd2bca8bb2b3f013329939e950edf41df6a4e3214ed97b8de8583d3d10619c08a1377f626e16468490554070bdfccfec024083654a4fe74d9772e324eee9fa52d49c21ebc266d3a58a2dd7c5be3394fc36f504d443096cf1037b0c2023893f36deb81cafa9340bb4dd882e666e0efc6b5da25ae4d9ce53ed16a41481807cfdc61ba59d14dbe0e35452d8ee099fe2e73,z 0x5b9a72a3e92bf70a471520bf92da3e12198c41a83ce5f82af8f88401fd6ff12507e23350b80876c50bd2d8b717fb594efe8200a3e2eb3abeeb51e996f484991577441f0a0bbbab10d179270131d94cedbc0996f7913f0f1c9cb8952e7fd70a71a82d41c05c0f475d9bffad3457713e713c14b261d265b3613927591166eb2d114332e484f160fe9528df792849b6b50bf9a27a60e67a8125b94deb2332df781b27728208bfb7c973a9efd2ccbf8bb0376e15d651ec0eeabdc6e62eeb024ec2a78987e540a8db7e514a833ea940856389b5347a5b710d3a0bc48d338f3e0c60563ffeeecb45db9cc080e79ad128219c14887ec932b0b3d04b72363beb71eaf46395f7dc8cefe994781bb05e4480d3e7102a2b9468ce9528158a153c43273fd3cc16f9956c2b4fd0db789bcdb964d95b2f9d8d5059b1a3790aa68e8a1c0bc3bd0f7b58b915eccdea3300dac56d41468b5fe9f32a00d5479b338a6656d01f0c4f6900e810b08f81e3d994083f4e8fd01aba921f0c00d7be0bef8cfd1b82cfc8297f6823dadd619d96a736e337964f79fb227ada03b48b63a59ec2127d930dd5b597f8f9e2596e700f260be448d6fa73,z 0x55d310663948ac443b6cb1f1bc9f4d196a9a90e4408b28d280bc08e1c969f0239c07d61a157c97d6eaf95186684658eabf5120042c83e7d059525583122f72c8c9aed503109e22200a0b8dde38fb9277203432d6c181002a06a46caf4b940a3466a83348bd11a79b1ca96d8c6813e6a13eb803b3504ba712081063d5014020ae32170fe09bebab1df945b2ea62396237d94a28a79eff86ff42879508528cd91124733cb4fb7b29efe9a1551cc4d6c3d82bd6e0b1c725513f51752738b6cb4cefc31e2295adfbdaf0ee683ccc91f59598251e6b83ee18d347d7a188a30460550f4cea94dca552636bfecc64b794524ab4ca638b0a980605779aad8b7b08ca4061c7efd1c6517169cd05db5f9d88265f52fd4648672d508c5fb3102947b8cd03a35e87fb1ec0b55fe8cb23d433567c3abb5c49f1fd07c73911802e5f0e1fb508ea6e787539259d59e99e02355fe9adb5634861d5f27274524f44cf8f4aab0df62ea89dc9551143b97fd3e3612f8309344e0bdd78102ee7b46b0ef2f45acf6b1efe7a497365ae6e36e0b8eaa723c6633fdc7dc96ce32b75dcba65f94179f1ffffff,z 0xf85a8c80ec4ff9a15f78f7195a1f04b2bcd59f7fdd35ba5375e7923ab5632c62d40a96642093bac28f88ad9f13b41ec59157b5554b6d521718c505c27254f1e7f55802d1a6b9eb432ab3693a0799609c03fe0a69990fc6d5c0dbb755624e4f30a7482a0e15a88cb5f6140353d0d1030281384f326ce16bebbf0eae7744d04af69d3699f7914382a90c0ff915f889195f0984033d434d2ac36c9f31cf0494c7abd2ad73a36c8ff63329de0f8f656ff0ce0587ed85548094467c8764482b2f6554dee857d9c047273e78d29082580f565a824b7ccdbe3865e7a1f0e53644f384de6dab76a41a3112020a1679bff,z 0x16610a744beb8210bfd089177aed9dfa9665998d9f56f77a791b7b66625a68a084671faa9c18d2ca05c43def8985c4fb9cff9477ddebe0397fbe50f793310d9f8ab3d6fca01a0c90251e6f37a6dad3ce022b6207480618c498c13e8abec47370a0718f628e66fd22703c24cc24df32e3321be1ed5cfae62dd05a87e0b522d07a3bf17d8d3c3d55118b48e891336812b1b38cd7e310cf6397c5e8d1fc38cc8119a9a113b817f9e12007c5b64a454b3ee6d2578811b212ca22d5385899117bdb0e32826179814722d04cecf5f51eb6cdf0c44204185208cb00de51a26ce48c7ce5a1df3a515c3bdb4147ba35a0b0141d4605bc5c4aa06e960796f4ac680652a38f10e833636f4a893891a7887c95590572324c74cda22c5e64b9285b2af768bd99faf050fff6844dcf7f2d32e80638cd529545f836479c6fc197c6f2fc1edd27096793643e00ab4c10f4d360ed62a53e754995ffffff94b9846657,z 0x92791bef98263dde8612105e7665d4bed5393c56cf1ce15be44fefe8207a1dd3ef49e966ce74c191e928b2bb8461fcaf77f5518c24997ed315e3168144b0009afa6b99b6e8665b36ddc44fcf7ac53ecd2e0a0865a256a022b6c532d909d34aa2f0dff3e911e4e51f5f4fc8963bac70f6eb62acc47b7fe2e5b,z 0x15cfa4fe201759f8fd537799ac01131ea03d36b793726af6557cf0ffed9bb86d0c8d21fced90ef4b3897f5523ec37b269c9762e5e94d0103eb3d58640eeca42e2bbe780b594e84fcbdc071b6a3b985584e466ad619ea5f725c5392b087c77675bb4e1125df7b5e7aa932485929aab784b640af97770f74fa88f028ebe21fa83bfd0160a3640097fd4a87ef8b5cdcb88c3e046c43053a1b0c13d0a2ec3aa89bef36c5a7ef54a9301a791cd6a3d5d1f49150e39588806bb3bda37c066f63a07,z 0x15db1cafd8b6dc9b6b59864405f73030f68c6a60f6d273e035588f197097b22c9e5ca1cb32760e2e8023b2d2f99f51360f104abd3a9fde73cc013739bc8e971c7c9f5c8543f9d335520d9280bc47177893625146cb39468120da443f132a2e7cb9e89219e24a46f1ac6b0ca7aa10a2ed302cf2084014c4072aa70add07f9dd72e0a041d011b58d39c310b4ea864ce4e674b1f6c08c86877096b32837e2c910a289fcb0f43827712f4764fb,z 0x63f26968677a8addb47505b1c47f2a8737784829ba2ef0428fa1159b479ca07edbb0402cfa35cf81670411eeab587899d00b25be1ecdb1766b053f7cbef827d58feb023123589fc99a3f6a86aed052592b3fe4df73591c5118e3c22477201b22b51efd23a16d05a8d9321037a5b7933ec7189dc9b37e9ae00f69da187011c9a8f372b2cce661ba4c9ca8a938db7cd349b1c43e6cecbac20789b535925cda297c923fc7e7dda4fe35b555203f6b,z 0x279f08950dc19089018c1b6a2a17ef75e43cf24966a31a4de8fdbfd2d1deb6e0e8e448892af20e0b35edc7e1a53dfc506b978122100896cf0ee60f76ddf449bcd738be9bc7c44393c3099bcd7d304e516ca502f416c800f0962ffbecf95166b5279f3405eb246dbced1a605bc896c1efe8d20d82753be2bbb6cb8b1e85fe6dc46f257c08fac6762763bbb1ff2f059daad5b32d37ea3df26423925e475d09004fbb37fc8c1a4bd2dfbb98856365323b8d35544e4599cf30120ff15b,z 0x65597cef812d3aa6c0e4ecfafef11eb5289f4e033a874f75e5096a8d7f9f0ffda0cc79b8b2ee64412d1a7dba3e197c18d4f6afe3ccd2c23a32ff8537c1debeb6d4128ecd086b4624674f7a32029ae195d772cca443a150a20f36a2afccf241f77ff986cbea234cadd4480d50582d61789b3bf502b483e225d2cccd8dae9f88fa3f7586c20740c562bf752dad893bd4d455ea55eb20693b852f9a73ebb7b4f9d1c4f9f82ab3a0ec58e1951e39e37cf7fae79eaca4f6eb14cc50307b6436a223cff45f82d9ee0d3a2c92e2e5aeb5925841f8f59b6ff72f89a3a93601779f4d28f212803886c325a8bd4032e1848898b1caaa1f1d63264f9b74e5679fc1082085543c110d20158fd0bee7f53702b0924c70774f3c0709e9688fb6d77d8586482d3e4039436e07d1e9f220d3299827b4e80421ded2a679390aee26e023cede2461cda1c7d385b52b97f3a8a3d77e0dcdc727082d9795daab924281b8063a63ce994aecef6275233d2aedb07,z 0x3744da125bae749271e96a9ed085d3551276ac21154bef758d6960d3fc2df7509bfe035764f68f1977908a5d94ac4451cc47762893d81f4c3304b4880ddb6b2b209a4e6873f82a6a382246d3624e27c1936c76326cff19f4857fb7d1408922cd198af7e7fc68889e001e36a9b29387d5c823bb08849da4ef2394e9434ece58c395136308e5cc3194df93e002b8c6419f149579d7c21c21c4be15a71afe98f39508ecb825a2886fd4a4e3b5f4b78a526ded54de21c6b97e8069c80c56e08de04f502f9fe0b893c18a33391b447f1ea8f542631e355125dc62b0e975c321287aaf567138b1701008816ab75d54b23cb3173e0339f06716dbf6851c358a31eb51d58c07377465ad8f93d98dddaa4f17ecd9423198559f2d11d1fd6fffdcaf3ffff,z 0x747984d4e70a37879731e8447d9c8ee7c0874b56570302bff68cc099bdee3d9b5666c81275daa0a7f23ef1669dafe9e981a86a481f84fb87d5ac89d6f9318860ada005421f6dbbb402adaa35f258060e11ee3f551b61c185d1884e89a5dc933f61c6be4650cffa0ad208f7833fd54808005fda05ae53ff122a823a39eccada493b5c2239ea0d200337e5f28682d38c45417b1a894a53a4ae9ef4a28e1b7dc0661a48f45e4f162268da34446c04a27d1b,z 0x6c1c049905027adf8291ba8ae91a963e29e0056ff1435260324b263526a1a0746a10236d8113cb81d225ec5f7d8b54671b0c82d99b034ac559040e0010287e8c6a4f2498c19813c3c450e18be13a71023d69518d99945e6eb54ad3b7f435f5d43d56ae1fb61dc790b4d8a2b1babafc98a8781d3d2418cd780ec82d0b12e7ec06551d5f23ed986b3ca0cfb45787d68891b3b0cb12703c3a70fa21845426ae084231b011256785599cf78aec3296b6e1ab90a29e31477aaedd92656902bf108c49ee08c858f90a7417956cab8f20d9131d2d9e713,z 0x1615c0ed6f6900336090a59181929c8a980b46050a9bd6c930c057bb559f10234e92b01b4b8e186957fcd148e1b7ee6c006a5ff1c58126a283166c0f8239cfbd744567c19e5479f29916cb9d564f8cd51ec7d8307cec64fd2da1fe1ca5c993135bafb58b323ed292dd045e55588ac17f221d9ea003492b5cbbe7f219a6650f896e01e285ad893fefda5a3eaa996221cbe8f896e1e8065364d2ddef3be5e5f04be30316909a1173b52edd9cf20a3b35a908f85c950e14b,z 0xa3e3c21c06941802fca4760c340453e9b5e89febf9788f764f9f7f4b5ed527bb0073f01623dc5453254dcbbc1b74faaa67d6e1155822555ed55c145dc3a20b0bfac4ebf08adbed1b84313d5d18b4182314a6d25f376315c58430bc9409ea94fca5a6e2ccd663e96282aefce0a557ac87d6de16ae93856751b3018dcbad00c3186949c8d6a04944e61c0c179d9567b2c7d0e02135a7c588eef003fcc9b076f8b9b340414c18794b5dcb1cf0ab1bebcad80450a6247642e459dba86c4c7265910e4714ccc3fc789ffd5441a0af648f56039826d9db109f9aaee3e44c3f88ff937f,z 0x260e014256c8ba1af1f70e8d1f2565ff8adb4f26f282749c2eebe041e7c06e3d159103f10bf74b7ea894f996c77b2d7ef74af6c6e4032958efdcdbb4daee27e29de4729d4f7ee808900ec2760df165c1323020b88344155344047ddeb2042a1b8ddaec6126d4568c8e50e127ea9954ababc07d82be7a633853bbca45476f8caf3d27c973fa4d11890898e14b2d0500596fa03f3011da3a3,z 0x1d760b3c38bd012d9a2aac4fb075a2466aa37911edb45c2cd7e8f3a088dff680c5090d2ceed65d17dc926152072a480496c9a4ba94161e0619992d3b1b6123349e8b7f061080e6951873c8737d49634df78c435fb88f25c959052a5796cb8a55e3f9857e69fffffffffffffffffffe7939bc9f6947,z 0x26b35dc6e3bd1b53e3570c6f56def71322a2129af30f92d2b84c70a33a8df5fca33a9db2b92090d7eeec6fceb6331caba7446deedf775acede03b9fe8d20969f587485e6a170d8fb05bbd5cfb14f76339bd277340d52a9a86350784c5db4e82faa58b23b1286ed30e2f58e48c53554c5baa05e54c85efffefb437,z 0x2b28e2e43f63646dd6893e71461c7d3ef36053d316cb1736ae6b133c02024d3886e9f42280dd822111c510e5ddcd0b9697257fab3e4b8cbc662ae28e72102608b9caf4afebf12f20d13aca0bfee13f7,z 0x19c35ebb5cab31764f667b79e5c92f87eeae9f60797018cb45239500aef947848e9915097aa48ce6e0a2e411e9cd92ace53af76233088b061a7428404f4469147d26ffffb914a32517fc3a2bf6b867,z 0x2a24fcac95bd94e169955a7681721e10b6b084d20ef34ee8898569a84ff9089db71a906aeeee375a703565e751ddd5e384a5dfc5b8b2abb776dd5f411833c596430244eb9b8779ec5b23d172abaf97353,z 0x38061e1a1e560405f0ee6095ffa3e17590b3cd5f17ae39bd279e922b944b407102127d82b261ce08fcc263a61cf5c29a427032af84a69f954fd8f3d0f498c761541ebd9da2be32f4884526d97f00389de6e7f3352d7e818157862e0ebd4fae7180f3ac11a55efc68ecaeb78453468c6c818652586701d75092071601a09f43a76397ad74365fab588791330c6e7,z 0x25ce0a1800cbc958bba3c6146f117281507605038ba41415b5b336b6411a8a609edc8a3a73da490a5139de5b804fc1bc156feb13d16ebaa33eca51e258b465a1de670fbbe4204480a37c80fe513565dee2d05761a436012789e5a6bc8f1e6bff389caf9b8f5ec0c187a67d879f30f994bc1f5a277622b16a30036a07ffffffffffffff188a2ea17ca9c8c52d4b831e97ffff,z 0x15834b4e7942cb59ac851c41288668c527bb67c44b18f4e4e05e60e35f8df5cc2224101b390c59baf763ff7bfff3e671e4e616066754a24f9cbbad7ccac7c02243580b48729911960ad243551b3d41ecee5da81eed187ac09e356d7fe109b7f4d9fc5827f,z 0x7b215f22144e7f33cdf896a082252f661409bace6ae40a4f647f08be71a9d68d100c5008bd561903ac3e562ed653c3d82d06c993acfd033e4190d7407fff,(1,[0x5140e700ffa00e5f55c767d06d56af8c8fb1271623ff6889d5acf42acacd38657c76783c0324ea36a6c1aea23ac2846d0c4a1c7cb2c8eeb0f980ed27a93ca7140fc20bea4fcf76b50af31b78229b3b1494e8629d9772ef23a744b11274094cdbb7e68d19476f44bf92a70535efbcba0b68e0d61e7fb96ff872ffcd15733391192c50b27dd90bcb69fe54e355e8048d68035f841f5c7715363ea75d39a9a83a4687a4ef46155cbf0a5e66a2ec1b0428588ed700fb9725143d45dc20d1aa90112caf72bb1958502773ce71de42835b7e631f1a985327ca54fffffffffffffffffff,0x26b39d2b86bea957b7c3314d5f4b65f26a26d2f35c267cb756a83e530214c1cec492bf10fa65295fb9413e69e5002b17c1b8b986d3b93b9bd266209f912ad1fc69ecde4bcb507a09ace3d76b25d420bd26384360fa2885a809e95103209cee21504d1ad97a19dcfbd518d0e891ad6523308e288231f4e6615ba5857]),z 0x46cb4847e95582f4d59f58082a7615c112a5309a02e2573dac2c19efa4d1489509826362e8537325b32f36f883822963a81ec94fa5ec63567afbf3b43b465ca7f6c4badf7b0c1c01aeb00827b8512a2f6da5f7e3bf8aaa1e819fab802f652c11cb26896710a8d327a1072c7be1838322f703df0499dc9475ed2631facebcf0e7baf9a5ebc3b3229138de17fffff,z 0x5f9d7a90fda4a8192121ecef1ebcd454e3f837deeaa2c42c49053a397bc1270c71e9a0cb3899a71c929e00ec2e57e30ba5b506bdf65403be16238696a0060d8ceaaf45bece98dca2ae1b92cff4238216aabc29a9db2d5625a78937ba498aa58c8152aac83a5787f658a3d69b1027c0ff0e921d0dc7caeafa8ae95d4681df3725c3296b7b7adecc7a3ebda6b389f6f09a7547af5ec96a5478d2f27db47f0ac28ec43ee6ff4655db3dea2a9142d86c135fc66f4a0fddb71a87cfa2941ddbd2d94a43d3a4b5933c215ab27bfcc92d18104e06d6e24bb2e7782055840fc8f889b5d6bdc93fbd7a97ab1dc826eab575b513282e3baf8c3937b3f20df3,z 0x113fb9ae5b8135030c455a51e2d60c8cbb20d4520dbcf37bd5f3011459fa244bed3d883a9b42a1e9174b83db48561bcdc49f1d3732e04462105039fbc04c87b64ed77d8a4b5276d3d0f68d8387d006393ee6c9b4e781f17d78d5d174ab7f2f50cabe184ec360cf736cf10592da467d8657215114144dbbade811038ff20f60de2a9ef584820e4edb96a5323cdf270e3cb38a489c6d99540a455aff4935642e5758e544da72460831ddbb3e68f4d88a5e12da3adec86cea5f10a61d37b504623b2f557e8596923ea796b04c14cd7ed8b166afb58522c144fde3e21d511bc3437170da4508bf4bb0b8ed9dd2f19c877937be9e4617bf80b4ee81824305b305ebfa519310c7b26aacbfa285c6c3c9329b9094f77f5c03b3980a289de3aaa32d1e13bdffffffff,z 0x4c4315f1313dbd959e4ac707602ac8ac89b9f3ea5d454e0c01f83e55ecb55e6d8f34cbe1a7424378d6dd92dfd591fa9180323d3305bd4db25fa2cdbce00344838510c2f3da6a62753daba02f153ec91a2c4392aafb442d7f2d107723969aed51c6ddb687419ebf5cc7ba348d2e38f9b546bf79be6c1ab,z 0x29c92b56f9e2cafbcd8a41a614491fe350f8cee7203fe71790e32d038b9d3a128ab2945b9bf1f9de8bba7ea89c870752eeec22f7549edf43adef392ef1ed059a88f4ec925d3bfe9fb16ac9f931ae95f31d0e33dea9788a571f7636d2a93fa110df2038005ee9688d0f7298a1d44130b5404a964c192bb1758d62034a098eb1490b13c44787775c82521ca75eb2b13792240ce8593490d0205c833fdb35305b4fe569987409f213cfb603cbde4e1e8dc39ef00d047214b5dd0861e3142bf48deefcc56332b91d7f88563c3cb314b5112b8e844b3ece7371e1e373b6054ebf1ec82a502e61ca213e506da7f97415efb1b6c0480bc7429216341c1ef56d38bacb441db448bf9fceb9ca69c9af91ba918645b,z 0x92eacea7b49df4b391e15fd6531ca5bb67d56b2fdfef07cc0b94b0db0ff96af65ac340c13a1e5a818dec2cd1152f10c62a50499d05f200173683494374ddb28508e8bb76ad9b77c0d37db16452dfbfab66bea40d588c25d3b29d68d3a9ac0b495a901e2e70886a8f0e0293a690b70bca7830005e84a81cb439ea6d13101a441032368fe7b2572e0d060b19e4333635873e2a0fbff854eb,z 0xb706af2b97b302611dc278e7d39c9b3e2090220f889c76edba8715af3a6491dbd3cd6d55d76756b922a5ea79c98ddd632547a7cea688a69100a1d795a7653ce092849eec9bae830cb295d8e820c79feaff38979cf836d0b2ead5a27863cba1bc7b748599c4cdcb7aaa84ef7d18d364720747a07dfb8bc8bafba2e8bae849f1144d73ce1e71f3be5f735ad1d138ab14b8b72ca2e3,z 0x68bb47fd39d59119cc03e06ba9ae3e19c670bf91551205294bd748b004ffba0cbb027931b9e5501f32440ff651dd394615f3d350595bc0de08e4eb38365f205ca642650e07c59edc93585c169dbb899b1fedf23e45ed34a46620278ae344ff604a5f84fff,z 0x2793f4a7fde79cf75dd9cb5c6d9bcef20923ae8d99382563d5ba9252ab4be2c52c25ce6c1a1ed82aba944a24978f541cfbcec396019e7888d0f8a9d43a2669712ff1f216e0cf61184d5baf93bc3746adf5e3a4cea22682c4679b4203557c68095428de3c7f979db7143c858c37b79def98a073ca6a0ee5d6c2d07aefe78f7ddf4eb61a854aaf1efa126bf98df929e1ddd411150b419523ca54cdc2adabb2680297fdd18878b04b5a3fff,z 0x91ab28ea6572d6c8832dc4d15f1905c8c75f587aa7598f404f0d98958f02d10253dd32d81ba50ad683134c800782700246b9b0cc8e618be8f196f0336bcf6750a5b8fa1e756d1c532f3a21f149e2a83d22ddce0cace232b9cf623036257e5b6cc151f90836c5a7120dc1132a1d8ca558063447889ade4e9d5fd5d610d82b8ec51c75bd932416f5e630886b6bff605b18df350e9a4ab,z 0x1a521ab78a440a86d2681af9e87105e7f0d977dee86dc638fed2b89ad8ca99d338e40b5f4f5c33052f842930cb2875903202f117fea1b13336a07f8ae0c2caa4ace25a094c1cf073bd59179d84d9bb8f873d8aae3901e5055a39fbe2e2175242c5d1dd643606dc1a130c1490e3601f0bf2cdd3b421940b77f43cc28ac5fb3926bd319717ea26963aebec077e21a1d4f1aed14b8bd8e4f4ed349c26ea05224bb3b8ad840c17a423d3db0ad9ed75fb8ad8ae9def2fe05afdf30caada0fa127ceb079d29551337248493f396c6b4c3bdf7ae392f43a51f6138ece43c7c43,z 0x159f2fdc710ed70d9533f86d072da8628f25b8e7c7fd8b2e3b68275d645f193957e23ed01e37a75a8f95fcb82d893cb4accc780f56c61f8169f798556b92d1b225b433928057daf57d1de4ec00cfb0390e670b989ea428f9c9734cc266ed826c21839f65cd553f1903da2228e13813a5a2c5fab,z 0x8225404efd805e5944b57d3e6891fd7563c268b74f97a46d0526e005c1a9f6a63f68c980430cd1fb514c9dc9e6054f636abc152612127941b4fbda359a10c32f1c10efcd3d3d41869f394185c46e2fa85167c92b8736c05d1f31683d4ab5a27c5630c61a089b816a24f01b643e265e7db4630ee0172e268e2dd659463651453a0ca2266b6145b,z 0x5678a7920afd99517dab813066fe99fc917acc645cb3a0e6367990b0912677d8f4f6960cbacbbb947407127a28a36139474690209ad9fc6f25de03d12168a3e9bc15ba6dd43e57ee9cc87424ee7b5e487c5c641ac5d92b26230f75f09d53fd2c64ad51ed63e9ecdcd68952284151f82cce168e6f3b77c2143137fa367,z 0x9a8e7527650e58ecdfff8edd195ec7844666952e5e19e84445c507072f7225adebb10da7240102f0e506e4a267fbb2269a03accc229d92ec25677651126d7cab67966416efe2ed1055b0a9675219d907509807ebd09d57ef4c4f56a8fc4f64b2d96fac9ad73efc94c3008300d2dd6426d227ad6d9c63b307d206e26dd45b3795b4a13348d3919328310dd8cdc6719d10acc0853900e96f3c5730b05e63264bd5a34bbbb8eaad4aab61fc42baae95b244f3f62cf97539b2d2d05f6d034c12db6104b0b3ecfc9f502105d76f403229fc1aeafbe88b2b96195199b146af6cde5f4d865a0611e8c496379a8646283cafe42c26d98fb,z 0xa6b1b9149c673f19c9ee7eb76c70f6170fad1dea57f5b3632001c6745154681aa2c75c2537a1db957ff28ad022c67c8093e750007786e13bfe3a89ed0da14742d814bb4df6eff80585b0f974f47d35085ff17839a365a821328e95567c6a2e2a746bb9f938e340e108ecb9e0cb1ac6491e7a11cd59e40172f012d178d1aff1de432b85ab20a1b6f3c6054f9faf927ca559c5ccd11c555d70deb3facb807e8214da942b045844804d81a383d73bc8173e20442d9fa1b5fe1f97251f51790ac5e2d0f4383e9757210f3b6dbe358ab,z 0xe05f23b6e3d461b250c9866ada22a853979c991979c9daa9925a72e532ebfdefd63ef93f1ecc115e0e8a46fa53107acfa8e3a7b110ca343ba71a7b910fe8b358287df997ffaa08cf9edeea14a743f9deb4e7e4ad51d1a02ef43d7f07b7d4e2905e85e533012564c0ff73cd7f10a065481db40cfa727cc20b3e50d1666d17023a4ffe660eccc3189b3df80683948ea7292d54ce5bac32900ff56abb17bd248a92fded55ac0572f5ce31632756a5c1450142a42e264ef7fce0017d5995d06d9fd006053b8bb2ffffe702ea58f9b42a49743,z 0x70ae8606fe1f9a569b726a2271ec0a64176dee7afa2a7fb1433b86d82958a35d20751c5b5deb5873f0aea3f8f0624497c014d4ad71a26b5817614b0cd4c0f2979ce6b4f1d63fb2fe13ad86e4680ffdb3fed38edfa43404a7929292e37b922f599fcd7f2db6b1e7fff85e58a7ba4f18762e3ae4d05296888e4cadd015cd6712a6d5e4420bc70fa930f493f30ccfda1cfef9fecf03a62d036e571bc8ae30c41747cf6a46ed7f425afa0fc59962e71ac39e6e432f837e5b84879a0e0a625144af0d41fc84d2193c4dff1c327ee76b37a52d6941c2a2a08c111f9dcec20c95b17d9ec16f43,z 0x4e59358f30cca1bacff17dbf06e64c37ebfb44e8da77511a527357b77a1c4a8834c9b788f6a2adcc1272fdfb7c222ea9c1bf1439dcbcb033698f4a3dce3be6053dccaee2d2ba710095a38f7b7a4d8c623a5598b92df0b4f8597ede7a9c0e1d2e3ac9d76ce8a7afdba697a66026ff61f611116d3dee758208f28cd174b8c52bd7e7b12117b7a8121c86c2012d5c7b2c055b4746206fe3ce97eef863c8c883e3085127804569f4e8763,z 0x9830136cc43cbe68b0ff339719eb3e2411200c43652b917a8aaf57a7130c22e9e63360b189101878e3a1c7718035031ede8a59c60ecf2dcfc0f2a93213965fb72d5d4944725e972213d75d6922b421972eba86955a89d4e19cfcc99e46d3d0a2961247be8df61e1d722e5af99c03514290563b1143f2a0da9cd382e416b5f3fa19e90c778e318090a23102930c221752dd4a326e888de235807afec71917db5d032c08d92ecff,z 0x4874c67e982354ce9f21af3926133995c3f2defd06bcddc80eed95026ab250e8864d73ce41fda5f3564a35d85e62c09b74bc4a99d4e3a6d645fcbfa6a32c81268b46fbeca42c940213ba488032786a8b4a7640cbb558e3bf526703c55fa5c073abf9c6beeccb59ac25003ca36817c8d1b97af5cdecd5779e1970f72423d2bddc191ccf9c8ad50affaf46bc00b72c56917c3ac616db2cb64a2b757531789da663838101018a70ae0db2fa3f8d07fa49c3181876d6bf4323eea8539f6258fe654eb,z 0x24e8129e5d4996e447842f9ea3edd904919fb0c4450cb71beeb15a36fcd59784afab9ace8e7ff1b3e7594cf7d8e139967cf80aae13b14c1367d0481ac79c567e9e79dbef3af80665d68df96769a1c49c9e1e22f2abd225aac6193e515c705bbdf8e8c37adf0051dca6348bf8725a12e9cc85330264b4bc08f29a2e57396fa5e6984c4088a89564e751e716f4dba49c634d63298020f92cfc7d10f92d03011740f523b1931300d22ca6c8480cdd4a123a57c215ab9f17dbdf843ac72882361b1e817a647b34a274723d0d383353f16859a011039fc6c5c2bbce56663ea921cd7b18aa1942874f8d1cbd14253f00be22c1a581fbe6cdac2203f0138ec03b76190bff575deba051df7ebef65c030a5182fffffffffff1d18dec7f56f636b,z 0x25cf6012c1a5395011776f7f033e0fee88eded5347c2b3a0df2929e10be4b88d9b13514cd7f854130efa108506d7659c834bc9431fbee898823d67ec1909ee0f47c9253c26aae6d322d949f5aa1ba0457db74b26caf63cf2c13d8fc554e554a2fa6b63e71e3813681718e87da42cc8aff4ef4769c9310e53ed9c6704aec8d8f838bb3c9acd09cbc151b49d6aff63d922e543a142504118370dd3cefe2e588cb8cdd26d47ea42661b8b80f3bd86333a67e33ce6b3fda4895ba86223ef20404c588811be72eb46eddd0c172ac759cfc0966bd7c80a48b4a3b89f7ccdb77ec19245f6abc1e6471f2ea1251c8302534e30e368e85a8dc7556ffc9e4142ed5135b8ed807c864dd93a0223a6960c2b0c26691bfff,z 0x131fae1ff7df279a8a7cb146b1336894dc26b56e39089f6d53ede8eb386797a0ac090efd0cdac0f735e251ac5a317355519b5efada33347042bfc08beedfa60a0f66cf96bc018edb15fea89e37125a0073371a1255c8b52d62c943de85c6e07153f4931935041d1ce3a5a46257574fae4660ee3f73b244e3a4b5979645a6c04e2e943341f9162973369db370fb877ebd95219b3512840faef271ed88ed0998956e63d2bddbedd834a38042d496fa548f0e959917229e776599d4443928ba179ee7b84e6c807a840214c129832c063a35b8db684af3dc2b29c51254c21a3,z 0x661e31178ecfa8933ff072a49ecae918d87b68a60fac2c542f6a3e7dedcb327c19413894a2ae88ee950991875df9331586595c47f99839a74bcfdc0d27da31795268d3285bc2431fca6edcf141f8ec4f6ae0160f75ef319d931d71cdb113066642c35f96e93343f4be0347ee8108964b1511e7adc8861ae8c3fc72b721d696bc16b499545fbeda601376a41fe70f32c98bbc9cc782759b682455f6cfd9c56f9727100d430bea449c862984a0b11611ea2ffdb391ebaac6f08a1dc8eaa42250bde9b0b2636750df84fff,z 0x1493bf60512b6773901aac0ac7e12eb2cfa25ee86a3e56f746900d52033974025b918da63086382e4b91ce34f790fd2f92bce8072479c726dacc60dabf8f64a08f38f63d97a38554caf4499895d37822b7b19bbd72a9f56fa1e5b6072b052bf1a8b76fdb0b2a8aca336098e217bf07993b5b4cb17fc2bf70b0b13439d4090c10cdc6e18d2ff7f116ca542b36d937332f3f15ff5f969938cd7fdde79661f843bf036abf2556f41f4ef830d974f17826d7affc68e6a552634009df8105c0384c6f560631f762566e207af96ad793678effc928309598c661b6e47574ec9e9fcfbb2cb40ce96f54da37e64a9abd84ad3fbcfee5f118d72fa3112c5b0b43f6fa6c2f10cc565b11c060ec8f5d1cfcc7182f1269b017ba57a7a0c87288c65b967815eafa0f081b6aa0c0cf4d2ec5623dd08029aa38b3eadbb138a9e7801cad56e211e29b213c270333476f3f458c495d0e7fdad988f79d4ff50ad3234a8245f9677a9a364c022226caaca900abbc635f502e2bbb0f7f5b5679f83764e2607b166640f902b69cd87c7fae2ffc7f47,z 0x2185c27aa8d44fcb3e6da51182186b74c2c927529fdfc62cb6ac4ed4e8d92b9af5e773ec72002a9bdb45e359bf4a0106ac00ee1300dc7984c243e991d7f284f2d82c0a5121f2bc8f21b9736d0b0f940a54d6fc66ead418b543ee1fdac4b59817440ab888fda388d35f4690f5dbc85c2a8a517a94a8f567dad7a976f97e81828a29a05552fb63bc26d8ccb0f1bce8f338ec17374ed6351578289617e550e561be848a68bb15cc5e6220e9d0d460644806f3ce92db66e3c86682563bedafb820531cabdcb33529622bc11e2a40866a1058c14c3b0cec8ed5d2b3b1ed1de05ca211ddf4f17e9ffff,z 0x1902dbe5027c57eecb3633e2b63991cee791b539d38d1020fe47023adfe439982424ad8725e2ae5d31c5730a4b1fce493bf872feac5ad863c56414071af45f8d8257dc70e81ca6b61d536f340056fd4a454149b75d1f69748d0232df347e48513588c3a309efc612ee95ddcdcda6c955bba29f92f189cdeb5a093256d80056905dcb9fd3cadb99175cbfa2640a0c04b410fe29284c88a01ea180c48d2ffba8449c95a63ffe77eb,z 0x14c84e90c5d174d630864a58f8ddc9af64d1139f0e3f3c70de6f07d51f831224c753da6ae65c63b496465e96d4fedc3934c7e499591c63e63c1e118b116fb4ca9c62de8a0c833cc15bdc88fb19b134b356097b3c7875ca26bdd1f237d8ea591930caaf8db6ce8218b5ba4c05d479091eea55fac53868afd5ec8cceae9a30fe5ae356da41fff,z 0xc43200ccd777e2f3baf7a10d03a3b4c049f22f0a81f022b573c2f6c8c48c85ed3f45a23db972b8582e92d0c8d7f8ddf798afe3b13626c9de8a28bf2653fb119a3d5d2c513bf303ca59e0fb38500829995b3e2b73e9ff5620a746f10b88a6e60688bf7f2805b05aab017468043f4eb88c4ce3f2b51ba593959aa2388d7836d57b40a918c87d02f3159e915bcbc950d8c7d0808b1ac586fe3d57ce61d454b67f0b867f93fab8971ad3278a8e0c1949538580dbe4d0ae6ec9e01b998637b0c4aee293f15747,z 0x6ffe4ea824687f8b5c0a7d4aedd5fd4fb2142d61b06378ebf6836a5087f123cd60e3460f7f471b54fcfdcd0ec359b8ba23265d03ad524c6c405c0ec7a7515b5a2759807fff,(1,[0x3af0e11b6535bcc07237b2d8d6a4f2cecf0a889aedf4fabd86c5a56e0e153791bed0747de1697b5fbedee96248fe79cbe4d818cd4115125837c718c5e48a252d2d2885cfc61efef383ac4ceac4f436025003f3f8d850bbf6e7464e732350a5c98ed1906ecc0f5f3149dcf44b0e05eb01181d96b1c6e2312e6a3b9215450e11380d0e143a3321016b079404c8c762fd6aeceb82eea47f14f49f70ebdcb20ef47d43699e94d43b5a99db9388758ef9625db7b0e062aece21c70897db53a1b0b334802e74349bf06d7da3edd773243939c12625ac02c1e9ce5413d91736f5624ff660d013570850e33162ca29903bd8020548b31f4854ddda6880c10a96ad8b63d2377eb47faf8823fdd86a2a5c9e49e824f0d8aaca70760f61692ece3b2b35e4be319c52582cf68a1a05968bb86c0af943a7eabd320af6a49dc21ce66312319bfba7dd5f0b162f3e1e4fbcc26cfbf35c3b1cf2ceb99e940f2d373cf934dc6e3322a66c6ac55db183efe600adb646fd364a8da8a204100e62a56334f137b9fcbaab84a35d45f03765c9b5805c396e358f485295a8a57e396673b0f9731c23461cba8c41d9df3c95a68959a45c0f022efcb1bb195bfdfba3f7,0x3b3d2cc9555bb405b74f3f7fed0301aef9db750e5104796a3d4e5c1f12c286dcfedca5db39a5b374cb37bf4523dd3ea5eb7ef26725fb4883ac876462740048bd6bbd7de06ae42dfdee2e22bdb9042383bf1f23e21ebeb7a9fa76a78e685807eecc7d725c1cc14bdbb40a09e0ff744bd63090652b5a5d918aa19142e45063cf62932ef512beeae61369dd5a7f0081b571b1f52ead32296c9d09a4c9afb8590ff54f968be98a62e6b3bdf0cfa3fcac2f68330f8f7eda601badd5b2a4ab764f517a6590b]),(1,[0x95d97bb3d6ee2cb70d11e7ba63cd0551e90e480926d0da033687e68f64f65844fcff725ad05f031129c6c823daaa3fb64a9813f310896e35cd858bf87b5cf35d41bfdd79df9b132aa7769faf43e052949afc624939dd06de8926d594076ecb7ce5cd90e5e9b85c735aa4142e9fa1409847bc4b851ecf0956238c4b2125d7169353b2f3944ede24d3395f7f86bdf1f92f8c9de1539c6267c12c4a5c951ec1b20c16588db1636637aa10e3803233dcfecd8208fcdceca2465d427c1b49456eff6947a82c18967a89c9cd6589568b1b4f9a04ab8f2abfe04185fcaf9ff6e2db587b8c57a70fef42da99909ff,0x246ae975ad067db790788bc3d9257669b1b157e479f4438fabaa45283274a0e5333dcb02224b37def7657670ad7af78399a93509449a8d43c4713c9fcb1fe8d690098f17fbea8d116734fe5f0300476aca886278d89133383c3ddb47f2c3ccf6cac0fb18fa2652ff8b6a5de485b51fe3d1b05206f81a7dce344ac6a52db835a467dd3e4e89e47b550a9b8b52c643283e7e5c026ea84273a62b51fd9aff93f70bcad518977c5e6a8a802dd926d032cb8616d63ae398fc7eb0f63f59953efe762f7a6f9c6ff0638eb4fffffffffffffffffff3781ff]),z 0xd5886c731c9f0f2bea3da814ef4f205ba64f6cc825682c1113a81c95b442bb766e5f9068ae9107cb6fcc9dfe2916a7b547b1bf2ae4317b649b7dc1ffa2a2904c215201189acec7bf50ea837968181380538cd55b98537547f184c526bf0c247a4426cf13ec8babecb36c30de0f5902667186fdf2151c370810dfd7d790c955f9e87bf96e467644d654fb46e47fcab0c8a407d22cc01c7c6820a457846fb9cce53581c394a6213df35c1660a0e67e949c7a0fed1456b11fd88e7eca74469e3caaad439b7226c50293738add7ef93b58256ecebdea7dc570a592896d391089b363bfff,(1,[0xb19af8b7375cc4a92725b5aa3484f36e0ffc05f861e794da5260b473428ea94b0a7fbebb9dc0acd39665321c8ebc494cfba4bc8aecb537596e4731629c5c04c7b7612f7ffe7a328c0353863a2cb9ba37e30be1c858bf3accf8e4f83aaa414bfeb36d530ece0ea984dcd935ea3262c1ef8600133252c6f2955534a2f041f89729eb686ac5b7c1a9904f340138cca8ab874b46d74bc9cff6a2f295e302c57e45074cc5586b04cf0c9f2df34d131d3ac01aa4b6aa3c76d845a76d60f6dbad8aaa2c48cbf9004b6f3a2fa640de31881dbf6a43ce0b2f661a2833d88911c0ba3f2dddb92fc03b2fb9d520ce5c16086aec1553d904c95d9e18ea4b68db19c3acb6957a68143eff,0x1d943a9ab9f981ec5fce10a30f8d7ab6ef2e5876c257c9374c193421a5134fec48aef46b00c333a12debcec77847b71374d51168527466f51f517ddfb5a432ce3c12f55abc006c95ca1ce3f6e98048b2a2e230897f694316968085a86cb7d8b0f36c606bf6b9cd68d72c63e8dcf306bf7c5abfadd1bd00d0bb15cfa680d762fdb1545f467d4a646a1fe217380add19e0f8404f2d675db6b5ceb61e64ceac5174f54d7924c5c08db9d806652805f5e137413f97445253d4c9608674690d2797423203b435a23609a183db5fe26dc6d18f8118df7ca1b88c3b4edecdc82db7ddab4d5651a94e453de417182aa1467a1b3c76a697089e23937e0c207abbda1160b41d6834965ed416c07423dedbbd05fac6f19c04f6c4ddd64ec15f0de58814a900b7b8a6df706a60ebe3d09391198461ee9c7259d31d071ff6cd689a998a738b999b6cefff]),z 0xcf28f7df9627fc2795a0c2140478e3c6e2a3b092fec1f31551bcee55f0714dcb7dea7ac243d8106742d433d7aa2fb9aabb3688cee31c28a4e843fa791681bc2f45c6cdf65a76b245990f1b09e6ef6b76b80a3f0f1d57c9ed5f23d2e798c8fb62663026dc7dbdea1f29ef1f23f48ecfa5135357d00626804b5cf922dc7342b63a66c0c631a24a2cd9ab787e25a644276793de12483c188468e25d3ee28496cf7497bb2f81f1474e59786d88d80ffded1dca39b4301c092e583c5e1806150960de88100550690462440b37abebc2388b8cfa9341e7a192c7a20f98b1401ba85d8aa89d844226d48acfcbebcb868aa533994f7e7b4dae5c5047e8363c05755b116265a74472945b91dac966d597b1df2bb3f5a6a2785880b14149636990322ffffff0e1e1fc38787ffe1c3c3ffffffff,z 0x3c5d0dbb99cbd05953a3998e60c9a0a04a84dde2909987d2ab7ac6b53c95580caa937e44dfa2629da3a55aa02b11f32dad526c6cc87fa604e0ef22cb5f56ff0ca0c1a6d48c6b6c4354143d86afe46f1ba8af2473b47809e83ce17b88b07f7378896626242bb832d24a626005cd59c4f7e7c2766f9a87f12f2689c32594424b8d605da2853d14610f55e85fb885d071d8c43caebb7079a9febe54d5d46747ed7b934a301993dc74c0f9ecd7b682a9b4c6cd29564c3440850df1bd2126569daa0aebdb09f82e185d47bb4e72d6fd37073f6b9e62ce411d617a82874e29a36e1b8844652594e5acb6111e2b9cd74933f565f9b360549464f3a29df8d5275a4b41a9ecd8b05630aaabadfcc7e19480815fbe072cf64ae59fbb32aae1c2dd7f10804ff8857e5b30ffb34a90a7f135fffff,z 0x3732994808ced61ebb7715dcf5f784cb5c3534719a1be6251cf688963c5628b0797486c8e740a91677e754d3f0db47d8c06d737a842e31111500ad71f950241be315db7953ecd7fa0092dd52d88310f3b217c5424b4a989896e4067a89d29269f0d4c40eec69d32167ca289e49e7e51049bc55403ae327724c9b237791e4ca8a0467119ea682f25d96870d80d6cf5ee5f4b40af6c8e6bbff,z 0x10c83d56cc17a8e35ef624320ae741394daaf1ccb14a4adc1d4562d3d5457c2a4b3ef3b7dd72f1953ef57c8319c814b68eda0190209a17d2d949fd12cbf475743632e3ac95e89ff65c7510e366eda9ab4310e507ce121870bdf8c184b7c0d4c27c81aec0d7c6762d186da66d4d1b73a2a712a4613f5737b09d385cf39da29c9ca45aceb7489ae76f10c35f7647b5cf9268ae817009aa547a1af9e5a0764890e3e671c9450f410df61143f8db68f568d35c838bec5e3ffcd36bfacbb0b5ffd20fa84f8156af9d1fd00b83b6b57ee4dabd880f454cbddf1a6149adaca8a079c703a9a1fb407630f56e73676dceb82291f110af60a911e3647ee4f111a33dc0cc77c83b8f9a3140787bee32fd149e4b2413cdeeac254e63fd88a6f99a069b3096d04c5a7747a5055b369c75ea0a54630feb2f0ff,z 0x358d9f59254ab7439d9217d8034bad9fd0defb2be94f608fe9f7f9cdf5551fc8e9ce11eec2ffeb8644b11893d528bf2354da200dad443558518dcfdd33cb505e9c60860d6d0b5c782c7fd4966d1305f4b3f440b3e193ffc0968761c5b7c2262ec154904ad7636511c7e641e0c5cd772325f1086c5b82e8309794fadd90121d0ac34916ca1e0f2fba546246f11025a8fec86eeb25949f311fcfe9ed074503d162c1dfa27fb5d2785814d9be960d99be3486b1f2741f261dcb39db4f423bbda13d78a70d46b034ae3fbf0b8609585ef0680f98fa962ddeccbda09c924c8dd68f974a7c2ad075cb4da5e82a4225b7d89d18d38b443266e1269a210a330e1a36a8b3ac124b091c13693de0e87ee12da846c942775f1b9af40c700234282f147323e4bd99e57608c521ecceafb1de3cbf41a4f0c8315464a3c0466d6b9ae84a6ce8529ab3110cb1e5e0bb6afad44a48c6f16aa73d3dfabac92345e95a9ffff,z 0x31e27ca03817d1d2a5ccdb68d863a0bf952042061a117cedbb234fc593ef073a7f001c34b9bdee0670a7528576fa4dc4b9be38bb7f153aca57caf5d84a103961f247d83a8da4023c1815974ea655dda83c0a4efd3736035ed16ad04060e042166a572c9696787d84e7c65257e04f7cb09a219a2e450f4b47da3e837a8d96370741ebf86de160e0b717595de06541431411772495d8ced9757fff,z 0xe7c76e6ac0c8e908a158526a5c609a579a0464d3ec431e504f6960edabd34f976c05a7aaf88e4b8cd348535217e0fa0cfd49a886462f4821f8db939643b94dab3c5900fdb12317d3cd44f4644cb82e5c3a83286fc814666c6dcd1fe9920ba0ac80c2a8fe9d300c49f7576e2a33d5f6252af15f9a14961c71d81d30ebcaf4ef921786384aa2845ad1ddd27f2ec13afc9528d03326c64d78d4961cf371cd1680286b7f77db26636658d093436803f730c7a8840dc03665910e7813d3ea5d4fed087c2bbf6a67262142ef71365fdb586ab72460518eb74db0545741c3b709b3e4b6a503cb55f44c7353e13522926d7192ea7a94b0d30b83efaa59532bb85cf2c54e1f710c83374afbde56d5381c2ee219c5309f5f25b1c34c46d9b45eff,z 0xdbbc07c6d7015ac54a6c6180a84a9a0f324b1e26c291a48bdbbd84b1b168546cef1ca4c5efac1e0c37eae4084cd0608da6f9235bcd55467c81f897561fd8477b9f3b582443e313f495870966d3762789f0ddd4b5e9b636142960b13e8b43c4a2a2ed0ec4e03448659d6c66cb30524a5132587bd88d60b68a2c4578ebc60965aeb3a93cd9c0a1375fa761fb9034768d01feeb7c18708dc879e80da6284608936f1747096c423b534605db9c1fa300ce115f63ff6cc4f97269025db64bf3d4830b7a515967f96454d4a182d80a2a5eff,z 0x67ff427777a7d3e9f7360fec5e78d6c0b8dd3e628f31f131fadeb85576519c763e9805ad05c4996fae4ed1f460bae6f80f4b3a912900d80f14e5383226275c492bfdbe9d0b740e5d52658395440aa700d99477526c4f91c24d4ec0c924dbaaaf184d8387284e5ef53bc055ee41d4f794cc72f5cf57f9241a0147c6b569d2756f8d80b8063ee963269e54f3f54fc3db630b72c74a87d7b883ec3a81872f09565ed16fe680f52a20255403a0b9232904793a10a5ae69ebf93dd54204d7d5b4977e780a52cc9159ff,z 0x2012b84bd88e63606038b3e4058d835a1a2a7b04c36443ab3067d0bdec302c41c17548a236839574451375f4adead163032ac4cdb602ca96b13c9aba1cb35ee9b6ee0e59df496859aacc54a2f1dc90d414abeed0e126991e08ffc457f32991624a2c394f5c519d1b32d5cb1571ba9d153b4ffc6066f60b8aadca811da1bd4ce5ee6ad789c5813ba17c8045f9d08ff,z 0x20acb6e1269cbafd4a752dd89c9f5e2c1412991595010b9b4834cdf955164a95ef69ef1b65bd381f4697f639a028d6cb63d05595bb847bacc9bfa61e98c4fd29eb6a0b38c46c3cf579a390d35e4c915ce030d222cd4ed6f24d2b2c731baff971d6385d13827172dfd2f276bb8cfe543b2f0efb77c9730e1b4924e9c2327e2cefa09d0ec80e77b445c0de26ae74a6648b2929834aa594fa694685992adaad573266e18e1acd7008c26ca1ffd3f3dd325c5d28933c6f3a9a7ea2f7dfd4e2475ecf8c1cc05fafa3d3d686196093a1df4ee849a5ff3683c7b181004b41953e5fef87b13990847db8554cd146f3f151db662ba07f,z 0x4342bc8c8348013d1c837908ff941c0dc1d49b7d18c87a48aba31bac20a32d2dbb0e126626999f38e5169dea18dee51d6d2f0b5d33bbfd3605a9f2dc04795d96f5751fb079b9ebfa620ddd64c762326f98db08d2dd9c9969a3e114ebb261e54612aec86cf72b549f99a51f40cbb8a05b2529dca1d19d087d134f3cc1a61b5221bebabaf1a9b128098c1854b684b85fbe82f70f74141aebccc95225325365cd8dcb471ee36a6b9f1dcf6bc98b32a10d1189c818c05e30f26a222c498d9a2b0c611e96949fe758d64822f2a94b820740ce34a27b2104799d04f66f0ad4288b4c1130d89ecf022cce5f1c478905488ff27919f552fb1da23514d308f56c8e395a22172e14d06494400e91949e4cad9331d983b927c20a99b664c9abc1badc0a06930882883c53126b8d3e2e41ce0f59ee15430d528c403c4d80611c883f4e42c8c02440220e1aaa8e549081e7cbd6ba00d5bc76d7ea984710deae2e53eb0c2fd93ca3fff,z 0xd8d6667252dd36038c346bc797bee1865b75c4d14fdd468c542db3ef328250d23b003b4a68a1a619ae5a12544dd610a288d9b6a3427d7fb70b61c01cf9dd6482fbb77762876e6b39ce19e7c61a0f5ff4c6d3ffd962759d10039a57fc337cbc722e9ec1b07c2d23b492cd968b01213dc59abe36bf175eb72487a22b8361686a6f90783437fee6dafce4b543de6437934b40952a79d24cdab8a79fff,z 0x897703b073ca869c1443ea977ca18ed870e99f7ee07187c6eb6e124e7fc5992e620b40bc4864a705257de1e4426014390ae0ab389f3ac85f51ede66ea4b5cc18d857a2f545d69a122e2d21f65498a534bbb230b8945acadcb5372f45c016f3919a62b87e05b23183681a13d89ed14ec37b2f0d96859cb16f474f7597ce1269ff,z 0x6dee04918034132fb9ce9de13c6b53b938c08320faad2f7e71f3754f52dec4cea146f1903657f9caeaeedf895dd4aa51234f1e3147ae7be81b68fca00b7c959ddebcb4dc32584ff3a6668fda58a4824c03a5f526f48acc5b56c514174926dc9bff0a279550bf79416780379f5778b303abb80b1b193c96bf65ee41af5ca45d0dd44afff,z 0x9cfc1ce0e6926f12652c9839cbb4c571d4d3e7861c530b3e353e212ded12ca83641614fffbb05b0ff40b35390938719ab326f3fcf304f2f5162ce4060af8efbe83ce29ac3c211a6103a0b5147dc5a442e232064a12783b768723ed651ee49a1753f2c64191eb224d493d44cba361fff,z 0x50523e8d7e2256a002a1b7b6778aed767fd98d5da4eac664f840537ec2cf854d8b71cd421e5ef49cb6bbbf5896a7238cbb8c529c654cf2d1ad54ca7da95ad124a8b0d48537d2768a7e6a4f8f0ad05a3fee5462043141ff,z 0x14bb921e6690efcd36895540aecdc155d46d7238eb3d5f02c83861dcbff,(1,[0x10e34a69aa3625ca51fcee63ded8eb3aa4004d66411dea03addfea4e9cddcc743c0ee4cb2dd9efa934840d3ec0732926a89e04fee8e0cadd7be56687372437cb09fc0092aaa2e631f7ddfdb402b6631de5e73698556f78c659b97205345487a42b9baed41803f8343578877cd454a4eee50a088e2537ecc506a89c366ea8fd6d2ed2ce5b3bc960eb2d587176f2bba7af5cbdaed765e661ebef444233ca38e95bf260c136babcac03c48568f92336c46988fb24be5b97d56489468f5acc2236aaec19c0a1adae138c9c58d4fdaee80c4947051182c033e436d9d1ef2bca0440ae49786767e7ebe58a0ac3585de10709aeacabfa14330ef256992e670cf3f864aff7ae28d0e8dc1b259c5fb54457ce3ec6fde9a950393b41d7d2081bd43262dff,0x389201f8cac4129ebb05498217fa42c89500704d865621708d82fa69e85c927c46ab28241b4f921bf464e904641bc65c02b83b0cf46ac6a4e85f4e51095aa88959b51486e6ef17ab1f0d7f3c7aef30129d7cedd396478fca48c115f59a890b13097cd3b1b76603e11f35a2f177b56131f3599dae414783d445e1ad26448b0633f38fcc56749fc603278bddc2f62dd3e6f2a76374e7fc246a4c0f463783498f04486a5501ae30df823a1512477e268ae2c442111110a3f0f9c8f09c76c1a5dc01f53d2600111dfac49f833efe09b62e24d7523e57820f4098b3d23633d5cab03f71844a286f347025917c3f86295d6a1ffc3633d2c32272ec4d9477fde87da84ba78d60097c202f43f39a04bf95bada568899daddbd8143aebd7bfffffffffffffffffffffffffdeb25ff]),(1,[0xb6d8686b338cb88c800a5817b13c7978f0c122edd6e27fb8e0d161e3b5a97a22199c322773019514753ddeeb93fec760600f507dfd47785b1edd6384a7233bbe5695348d72fdd5ea2ea25ed4d620eb5b1d2afdf28ec25d382a6e4388a6e509842ca389711823ad8233116eacdc9432c09360c2902554527e8bfc6a3c50355242bfd03d6bfdaa6a32c44a29ab7d36fc2ecbc286fc154de3759731a2f3de735f169f49aa55446914dfe9c13e8b3f5e3e1ad614f7fa53332645afb0d898ae028dbe9e1a763d8e6e48747afec60e10fda35a397dd1b9938ccd7774658b3c1ed50aff150bf443b04e2698a6c04b22484a71b669233efc0583384174590ac1b665b5c5077f06f7679f28272af5f627a78abe6d27f9e51db67c1789df6d695b90dc32317a90a81e7b459c87560370de2574f280276e0cfe8450621bb5ca10d7119e1a75620dd2da33edf25897b65429136754ff,0x2bfd5b1854eafcb8d510f9b090e2480778ab06660b81bcfe405eb891adcb784373240286c829d414b7c71c04a609d690f736305ef0a0dfffff]),z 0x51244374dd78bc3d68e005fae6f2d725feed5df2df885f12eb372fabcb171ca951079342881fec25c319730233586ec28f369e53c7a4afccd538af45ac35aa850d47c1d9deefbe171abc2c6fb0e2560cc93e3066066e68c18d6c6fe9478ff6cff675d7e2ec1f8b7e0bc86c2c6e68a9d00bf812172a9fff8cd42d0d400d0b8f2aaf3f2adfded4131321d3287eadeca8f05f85938a46d50d99ae4cc6c38822afa947469f1ec0634f712d4886be4dbb59e8712e3cb218ad082d165a54233ac11ff6bc24f34ad69566e7855f2ce884affa054cbb37c9791028417fc6ca668b42280513ef9edd57ad83e405246709b7f336f5fb29d75c65ea1c9e155b5afc0fc08355fe2c29a4e5a219dbf10291c216051161a8531c23d17ca5a78b57f8abd9b0da94287f,z 0x266a78de1e9eadbae995d0fa797196aa635af9f71da73b6574ba727e1b46464457e1e79df0396cc80d0de712f441843f65c0f53186a03acd232b80b95a6c57d1191ffd0e63ffffffff,(15,[0x11f129274b43d1d2dd5320a000000000]),z 0x10ff31fe852896845516b2fb62c35034c514ad4999d31386e7264a888e1ea27334f92875e87926a64af45246bdd5976b7046f17f3abaf0a5ea761696066446fb1c7dc59733cd02bcec64075d996afc9468f2d4598544028c3b1a0cd6e886ed791aefb2f562b8e201d9aaec2664b85d9c12c5feeca7c358285b3d1baf8af12b5a54f1c6385af9af09980f59b8bf9acf796220fbc1616abe0d416a902f6f6ac4b1e645ec5ff676ef614374c46d9b45eff,z 0xac66703d772e6ab6c5e9b3c00edab676ff4cf0ce33ad5fbcda485edf62d6a69128197f72afc7dce3b51da1beee352a7bc2a547f516e83e4b2299058a50c564620121ca2815936a9ceb63ab2a1831d69d6a9496e0b2d89d0693f6f8e600b036d47c77f49d71f5b788e43a7ea8886f60cb7eaba0d909f2bae8c4e3e287f,z 0x7851d9fc477fe81528044e4c3eee4e18a4a1095ae7fbeb352b253f516fcd705f7d4a327f0af3ec1283b49d035c63adeb4b0cbec15425833cc7f,(15,[0x0]),z 0x1100d374217006ad1fd66859973258a8b058adc6022b32a87035fb8b2c1923e001430a93518fdc907c6c80845585649b366bbb53123b389306a6a918b41e2b6abb5bd39a5645c49937c7cfea04cda170dea14f6885958432bd77bf13909a2c3c137e2fa1e0ae65bb5b5ffb5f40130248411b10c7b66a593fdee2f18d6cf952cf43d9cafbf45b96886a4b6b3ab671f794e05d4bb1f5c61d59f208fa258b31047f88e6c14eced93bd57398d14f6dfefcf25b2ff1e5ccb83eac99e7969eeffe1b060461a6890325d08914c22c22b9907684ca0fbcca3c28e4af5b452497d43ee506732edc2f2f6c51f9244e6ec99b5fd727e844583877090215624f2b17243eb,z 0x675c9fa8d2d1f0f3f3f5f1f44c1d0238f4efae742d771aa1b6f2f7c1c28f461916e7a2a736274b801d77e6dd721b5c674da09e253cf0fb9ddcdc255f739642d795d8c29a59929006ed48518b41b43b0da3c2455cf4b385c3989c61dae1456e842e8a7427e513e45b41af203bceebc3ee64e4ff49ec0777caeca41e414b48ffbda9c11001563e37b44e9ac306e5c437eb6335dc951bef1c4097125d4f5ad18d30778298c18b861e8d08d027fba5a4ca63324d4628b407657979051a710bfa01578cffff,z 0x388a192481555cafb3a14e9f0d0f6da933d1b8bfb325d971d9ca2a153acfd936b40a93500e3c286f68a478862e145c0642f88f71fcfed5ca4ee6b481ba5fce32ddf001c1ab4e87d8aa6d32d66ce5cc254f09fc8282106f768f0a3bafdec3b9d90fd0b13fb63615d3bc625e14b6940a92f406328cf2b7a6fb5841043e14c0571475f3a5e91be212110f4834b13f0999f37b42c34bed302e2783119ef6068009b95f508e9cf31fec58323614019dc64109fce1972047cb54caa1ee0ec508a5ee5d35479598a8e9663a8ee9822e1c50bbf,z 0x64d928c92543a5b8ba0d7f7bf6dbd91c80bff9c71e379e2719d633cf1d88c53ba808c79e70c711d94e4011b7c39a25948a64f6fba436bdb9587d342287e5b01522d4e651109ea5485bb1799f3bcb3b3a8a9ce2a313cad14c64e1fb01506d471d1aa0846be1bfb4f56c02357e87febcbab2c8ab84e18fe2b5d04e087a083ffe389ade3b259b1ef596be5df666fbd583ba5cfb5eb8f7b1f431c96a7a5cbc211c333d1939ef76e53079a7d74ff4c178c58011e6d62c077c02f508f6271b,z 0x11f55d228cd9ad738913e249d5b15e2fd00d01e810be761cce6ca140f63257f15fcf8892461dfb2253a897d3812b17b9566bd91e8b7e86d936d6206b0761f45231511bf25993ee69657aa622eb2ad38a67c0d8633ebf227cb1fb3194692aed231ca6e814882c22d021902e1d39f101bdad79bc6549dc39adca19369b8c2cfdb55dba3cbb5b1f6e4df5060bc7eafee0c85d839f3960d303f0b64f68561f118c667d815c0f9a5b9369d5b9dd1d8a4b5ed101ea4b305f7e87b6c0153f9023e34e320b,z 0x138e42aeaadde8f86a08171bc84e0a78ad9953e816c2721eac7178504e9db74a611507dc53029535b326b83963a8261d1e41def6da79aa3d802859e419d1c27ba7ee375bf9e8f80b202da11e2a12a3717054145a74f69b69d0311636219711520c610ea77aaaadc2187ee5e0f20ec4386e5a587f1da2cb9ba5691b1050f7f28da264bc4cf0874cf97e797e8ce27ed46d1042c5ccad4ac764797cabc51437e12b1b4755e6e95fb7a9ce27ebcb0c9ce81771e0e7711d010f4862fa727,z 0x1a64941946e29ea9af0dc024452d5e4f7eb532d02df74d6b712e83a453289c8f6e698efd3f1f2f50ef2afe5a8a6cef1d14928d7715949c70489acab8b6ef23dcba53eab2bf552492f5b7d53befe162758f721761953634bc1c0b7edcf1c9c46b,z 0x28ce865af504df921acb40e5ca6d789a25338cabf39d07ec81b34d1c2e2378acedcc31a1e529050166af2bae3bd9f32c74a9318788b31bab535c4a916eda1dcd82489d41703a515084c04b74bf06362d10e085d50657ef8ed5d63b0a165a60c4d0800af9f0028871c90c7024ecf8ab0b75ec207c322e19661c0f27853e350a2273024cc203880479243f9d1187fffffedf417,z 0x9ac5ade2dc24171607264b139e26a3c73304b6026d0308964d15cf531dddfd15332f10fa3216534f91b0f20fd30686ad1481f7b8c9cc5726e9225e114bb3cde45d9c34474d235d50964ec55f95cdf0fdd0453b9e85d787e6b690b3e88018e8a44eb7312d905aab0e229f3e81d4eeba481dac9b6a8421443c6fb11a7812c98d90f772eae850abbdb412fd85b1483f0797650aed3e1cdeaf123,z 0x251da24e861178f02f106dbf2a577fcc7beab32ec82ff0bfeda922ba4e11dcf53a9b764cf2c4478b2a8ff50675599684bcb8e9fe1def8546f5580e50acb6f9c126f4d3de1c7b4ee785cc933c94ec6578e6af5bff9741131e18afc66d4c4f0f41aef3c6f1cf9265e53604f7104ada509f5a1897123ad92ee08b5cbea0a68961b3f0f009bc91136d7fd0e452a3,z 0x545b91ed64eb89e6f65635545892708fdeaa654d5ae4c0ff831fb0acb17e3e16be6b77232d436745a47640614b12391dff5f7ea3e676982010f0a38683e6ef517fdb4ad102a0824a6a21eebc7803c5a794856f6536cb9934da9c9404631520a8ceaa5ff0f7b24120d8b605b,z 0x166b110dfbb3e5a39a278311b99b8689458c046e400b3c08a42dbd0e83503410bd5ab8eedd78ff91023a7716b0aff88b1b991de623dfbffce167a315c514f57488b6f48863b220e5aea2906c0af4622f9917a165fcddb24c07c7be4166ae6bcd334b78e129c129fb7f9fa571bb1e8472b77e937f87e372593532a49b48aab2c1d2293899ad59d52e0bcf92a9ffd06d1a3a06b471441080315d2744dd98909d9c38bf7243aacc7b623,z 0x136c7e3a3c862b259dc7fa6f8ece5704fa808ebbfde80e9f63082afa0778e1f0b724d06e3f0498c709475758924c786a75de9a8ef43985229c66c60fb8c4dbaf04fe820b9187b13e08a617f209976d447b5a6a9ce437a1383839837380060124451110dc4967b80b2824ded1782011e23e177d563,z 0x642349c2b1d566838c68c45e941ab1649a68ae4c1b84ad8c8695ab8e0175bf4a2351a764e67d62780183ce37f61e8eda3ece6309cce98ef0de6da5cf68b9511ac9e19bf72508b4e59519f261fa4e40fd78d46878ad1bd0aa59040aec8ad6cac2511b397c7f5f8fee94a873f96c32643653c5f726f8b51cd9a1665595817fb,z 0xb6c54be13ecc93445d354415f1be27cec7f91bd3b2ea38303c2d8009f4a9192536d58692e15ee65bc42331a9149526a327da8a8951b3ac6647e9bfb17da8f6db7027ddf1c53e69e960ef3dc6b4bb0ad5da895e7e03faa8230dc61f0cd5228358b402c9d2a05cfb456d8b50628f2eff5448cd1cae9e1ec9b97ebb90818118cd3dd65bd9263d75f110ad5b09ac8a09a51b064092cef7a8d2db1ae36611e46435b637f083f5b2ee1e8eee0df2cf37,z 0x37c5a5a9ab68e3a45e09153963b63550217366d3260434f2284f998efb65c92a9d6c2a38948890c7dd39e71b994b7db28bc5b83574defcf61c8b7391a5d2eb8744808f0b6465f53df4d3ab7f7bd0c94b64edd1ddf6bdd61a63a0859dbb44c04bf87184a345b66f91ce9fae0cbe7f57a5de4c1dcf4a87468ab4e6526c2072ebbb531a284af5252955a38e85caa59d5f5f1e74d53,z 0x3123d353ae7758bf614241cf6d5c3cfcba9f590e119ca5d07c6d3bef8ada3e168920d47dd3357ee46da5e266777869be0d4e4e8e1bbdc2890d40323b140bf8ed354f5a851f1c67a0fce5ba887ef5802082c4b2d87713e4073105fb7083c77541cba9fd002af1b23ca7685acd3c1a3,z 0xa1a529c35e7509b4c948b2597b9a951b8e8c7cb8c89c9e008c73154c9509ae7aebbe646697915f669f80f60b5f169eadff263b45c1cf796df94c6a920040952c2ee52c38fb5a3e46a7770cfd7d07000a7944217d594cc02c6df9e64a76d396dc4ca005151f32b14ff2eb861bd08c8b5904901eefd4a5977d2d20535b23a88bf22ea986242afef955945d4ba0d3439b3f192b34effd9a28f65058cda0869ee1a6510f0692293,z 0x10f333dd5b9b1c17ab7bac6eebfa5e72283e24ae756253bceedcd9e5862d11089257a74ae3cc8d6e27c9e2bbe8d9ad066f4713e8ee9764279d2994031910911aac944e3b8d84981351284844bb9ab13e2f1984e9bce741b5395ae73cd1b31bd63,z 0x733898dec61a4262522e014f515d7601cc10ead030cc880da774f2c26ddbe1f8bbdf40a510fa556581bb61da3cd293fc02c191f59ece549d1d5ae27eec31055e6aeaed9fe7896e25fac8778a082d9840910b76b8c61ea84c0ef7c44935046d52f115e24bd047d9a094dcfdc77a4b414b4ecf0d9347b8192ecbe53e52735853a2aec84134db473d53b7923ab62e220c109b00199ae603eb3110c7642504e8260b3fcbb58e68bdf8cc7422bdb6a423b0447c7e1c3c2545552d68568b92cdbbb92f724d8c67f1c061685d63f2bd577c5534e1ce3,z 0xb713b7bb6a41886a2f0a8f46d8b31c993d7224babe43dfed9bc6747642f5413ca12aa878bfd69f3d0a38a501d58be37c86fffa51582af5d5075870262d0d1783a0da0a61bbf0f308b8e5f3b390356faa9aec844b3d6980ace1a60d4436a5bba22a1799caa9993fa3dbb3b3c8ef86ab89d8217eb000c59e800414057cdac0f42071d081d405711e81b754b6c019438ac34bc8ef92f81d414b9b240effffffff91eccd7a63,z 0x29d205195bb312e9a924b1dbcfd8be7f49b88c7b0bf703980c28620a2ea01293c98c3bcb5555f7d4fbffbac370c61c5637d20f119a493fad9f37e2717546d3893f791533bce63d0e9568bfd30c68a94288fa76c02b7e828e0159dea6d17dd0f4a412737f062290c2a08db6068947441b8fe06abb045858e2483586c2d10454425df0eb13d4d251159d8ab22c77f75fd1e7094ed61e9db987a53587f805140e2c7170c7cec16480fc8f93cb9bac1a0c0b8f018ddd4d01ed7914e1db87ee5ab2600fdd2a05d49223834f3eacf53471ff75e9dec88d0afd23034a50118f55cb3f28e3c3b14100a17d37871185901a5e4e512b,z 0x9656f81238561caeb6db22f73e78f680d0d98063bfe6eba712f9eeb7d47ed98f23651244b4531bdf590600ef962cdc8e133856440a2c01cf80c24765f39058c30702c32d8d3f5eb25aa53c58466a6d70a2d7f624a5a48aae68f057c9addaf2418e28aba1384815213ae3e570a4097f43f7edae40bbf372846289b229d611662a204cb8ca4dc17ee10047f6cdb13cc063,z 0x187ccb156aa2543e6f7c5e0c69b98ce9b416f065a0a9a413a4a3307fe797957e0d51a5374a13a995720d4256b88c1a075cdb62eecf2e9664ee4ed912d4e718aa9d4d66509316fb2f4bb13c66ad643fb97a0a7a2d64ea8f132c1207f62555578d259f562e3d85fb2ef8ef86acab5858618b1b4fd99a481c76620e0cffd37d719b7e354f2d2424bb556952bec94f3f11177405e88bf2ee022396c49fc4b1a75328f3860c3c328e8f44621a8a57664f59522bc11564795d8e855818f48907bef53ea9f06168ffc46cb6110af1ee64a5e97,z 0xa3ff1df4cb0c5d9bccfd0cbb3881f737b22ebe59a500768d67cd0ff91ce585c6653549bac447968493c46be2faa7f937b2e1186e0132f0a98758492558794d00809c38c8e1a51f12ff13ae5a7aeb35ec0759f66f161797d19c5ef724afbbac8f54a584fd0e308bd1ad57d7824f66104cba1ff104c0c4ab212983e5f,(1,[0xefd7842d86dccdf96febec61e0bed3d15c9381682d9e7394e672df45e79c0293470d7eab672966584cee89773e02f3cf2058cab40fdbdd8b6983a308d22c2f2b4683432d01f6d9e6be0581e7f521b711e0af5baeca207d1ca7378e488420348d6cceb5d0b561a563c63d8171a582770af3c1e7df4215555a9a946f721c32dd364ef345e4722d22e75e495c9b9565dcb84235ea9493b3a1f8c6c3400ed448776a312611d332e99179fec7080913e596fdfb18541b2fce272341010f1943fa4bafd0633b8fd7a853f1bef095f7cc9acf2123fe15442daf967b40f33ccf81a8dcd367e2cba64c2ad9e1ec9995001bc01493f6969f1a64004c0972d3c307976b6f85fb5323a07770670d5442faf07353faba7917d1a017f553d78b471abcb41e83e47424682847f5e0101690a663f698ec86952261b406357ca7e84a8b1a0e163b9f8df07ca13d075440027ecfde1882ab865f5acd2f52f9668f6f5030134b3d824443abf24feb26fb87dce70096a63a543fce9f74642d4c68d7437231f344d597ce097e651e34c30bb007e8690d81d4b190af60cb3a906c07b09baafcd5e7868edd1e422ef40932f9b659f51fc1875a2038d27fdc4f286ae4b9d060aecbfff,0x1a542b36ad9deb712a70446b620068d655855cd07de18334830c73376261de3d94606adc237073c92dadcc99e5c17d2dbdb8d1086cd110e733acbb737bfe8d43489c85805dfdedfa199bdb5076cd06c7648373118cea0bd3e708b9e0ea35a9179b094f841d68d7fbf7078a2784e9de35a9675f068a895c936e0eb974edb029d8f72b1023d3745c9536d67be483269cdea364efc92920a9b3ccfcb37753b970fc0959ac462e8eff3a35045f71ac53e6f875d809e245f05bfa5e3efc62a0fd860fbc3598c788dda6e077905905193b030790c084cca0cdba9cda8341422bf8561e955c068e4e1cbcb0776f9c7a59bc8fafbdca07c481dd9ddf8e8276f4ebdbc3e9da689bf6895c4c9029e6a455262452e6e3c70217de04b8d8e21110a492eb1f5ede9acb7172ad8463a0e058bb1a21354a5c98b7a829eee86f808f3481c7c1dbf3dde70b3eb95935c086043f9aa6117f1e6c8d0a1b608843d9d19281c3afae427a473e0cf9c235801670c0339b2207762d82bf711dbffd08a03fff]),z 0x25647600fc1537fc639e639cf1c182ac1516de464f71e0339a394baf31ec98ff5aedb9cd7ca42402d7335ce47b9a178b0c3ca141f3ed033d0c33d61b077848054e14324890a95dd29155ef77c70da3ee9bbadd772ea6bf716aedd17f885ffe55edbab38599199aa7094d97f53117d1ed7b20e5f6b373b0a92c01423075f45ff56b2337691ed728fb56b1d14e547ac11c13045c5fa6a3acd3c519e16aebeda7e8b76280453daa1f374130969435db8941407b7a331c57157be62af0f6d29ad0756946936ebbf92dce8af47d30b5d2aac86ca2cae1537d4f76cf5540cca1f3632faeb39cfc1bf9601ab1833bb458c5243fff,z 0xfdc5cc2f457998a11aff6ffb769a53a710b323c9b0c332223f75049d6f626284ef360c68a53a1ffa33cf3e85e07cf32bb251e9ea010bdfc6f19c041546b234879be5d4c2c5bae68924fbab39a8fb35b9f48c69ed2638dcd9fe0ce0f22f67becac436667f1fbe1191dbac2d6a1d27b15d5bc3caf0a350d46b89eb250191371b048e08b8c0a8e254c58b485c8018ba349489a6d7026b1e05e4de12292a1100fd0f1e0632d4c66223071d7717b4afb39918c505ef2d5ba9d86df083c6724142ffd5dab1f0e540726c79e0d196be746ce2853eee44cb196ab,z 0x14827f3e0fa4c71ac817a0bac90d33de69bdff2c90b7c60ee8d32a3b90b135d8c037f9204904647b87cf0ce29f56166ff92add7fb1a964798b7b99d91d194b05cfd3140dd5c4adde40cc22b6df712f1544ca809371889f77084c7df1b8b92704bd2ed8b69154c83aca03127da803bb24cd8851c9cbc09524e6cf935952c583b732d304b1954e22fbd913,z 0x109aaaf5771fa12eb95d340fc324924a902dd21abd9949837449d60048ea197fc3f3e62368285706aa5d3d58f9c1fa82d43be0c6ae38dc642e16a087fdd24bac0f3b4bd52ae65ad5d9f58ca69a37f03dc616649d52745d41ed1fb6990edafbac1bc4ac30df2ea1357c7c0d4a1d2544c7,z 0x1c48a0c93cd486a79f3c91d196b47399801d300f675c30a5152dafe2c07c2bd134283b2cc7bfba8eed5c2fcfc5169e9ec974eaba971317340fb972f1e1538bc0c9ea6e5804423d2da6675d6c2217cb9f97dfd31f47a5910afdb8894ff77b082f5ad9c5fda1b79c3ae2ebb42691ddea22abf344b48eec68cd10ddf0206a7b3bbda6514f4f5201f6241a00989ca1a66687e3eed292a192530c09643e8ec9bd5c3a2c227623fd59bd29c6867ec881012654ba53745972ef4139b87bafaba926a3ba31b1e78c95a0176d712de3343a3173b116befe4fe5c0bcdc4b293f15fac2ca0edffa6ba5b229597dde5ac3,z 0x1d3c726564d2429b3f953f4fffe137d575265e12670e3ac102721de0143658482a1030e167856647ab01cc1ff735f9870b7c65baa6e9d59ed62fe08fd72896364c1cfc20799d2b21ee7d24f27cba1f1bcc821f88c59ce9a479c76aecd5d6b627db,z 0x2bcdac1b3e8112b8dad083bbed5e14d98c6b49a654b5dc2dd04a74686e1a1b81112b45e3e69d16988c60479ce8ef7f118131a2f3cdffb6fd64a5052e2d6eb0d6aff88f937befff288e3806b66468e84fd69182e3da1d3d03d89fa9c21fb5c8dcf9a8c9157298bdc82dc0a7e678a75ebf2edc5121b0dca1d3c5398792db,z 0x2097131e28739b34ae5cb880b26bdf76e8758ba922e67ed5e4be7e38114f8441237c1db122cdd3d2b43edc8861754128a55a9201635e756e3baebde97b4708dce6ab79827ba8031355db982704f310cdae859e6e0556b16c71ff993056241e309429e91669e19b,z 0xc4dea3a40162577b2d684fb9e38ddc8c4a61e7f7b99b68b15f2da1452d4ced0520f117bc77a270e05faab109ce372bdf815913cefb1a4997ac6c208f971f7a7c0539e61f228fd5346008f3ef23bbe5b5359f6dcd360d392ef5cdc655f35098170b16749ad0553a816f5f24fd05b40ef4f2dc7f0c01beeae38ecb9da50b13f23e37fe651cb04d827010daef12948140c2cdc919038f762a1b633c7f3eaf93e4a758f01c0b8a677ad6b68048ef1e1f95f5d7a591535a575d9c5135cc1a73998915cabf8503b,z 0x9666c6b24bf36000167862126239cfdfc214d6ae143c829c23b813905a8616b95168362cb63dfb4e22b2effd9e79d7cea73a665160abd65146eb83145817ed310cd2f94f5d4c42fc1e345e4bd2cb3c72bab31bb6a28a1fa4282a77881645fe5aee5d103fcbca0af730ce926925f565b8cdb9170c9166b71f258c5eb9050be31d4dacd4e2a817b3211f98aa03eeb1e49200b9f2b8940a331ecc2a386fc218e737bceb605d4f9da6cf4bc7c29b9cd031a359810d768f181efa7bbb3913,z 0xc4009efc5511ba1ee01b65573f7689e86ab6b7bf113081c0dabfe997ae270fa0df8f61fdbe7cfdcc36641f45cf19451c79e09bb07c42d1c5d3367bb6a2b8c18b0a27d5951e86a309067ddef6dfea7a4e93f150cd3753d48644b279403485b0d0efe859273139b0043e1c3b897b,z 0x14f3843990faf647ac0de7f3000343604d8c0831d38e882a9651d3328448044cd5f4b99a3ad62cee51bf50482ad9e0434196a9918e681c7184d7c8c75bf9c5a5018192ae900cae99a7da1bd1c429c4079ef806bcc566ad4c526cb6cb474074d096b898d58bbe7dc25a588e02c2ba06f67f2228839630cb46bcc1c8c70a6bd7378933cc87594c89a5468af0dfca3508ebc35bd4d8155d377c5666dfe866a5289c21d5f1e3c355f7034ed0d8fd903,z 0x17cefbd57fd1f9fdf39fe6a6b61a93719fb62d707c0914fef9aba88260c5b59fcc19afb34978b3b2105d4ec02f7a955990351cbdf96d5a96a6a439b685ea0527063a5e3141983300fd5441b0d21bcbb4de7e7d359d46f69d2c9cabbda32cef1ade6c84df00dea3f18a626c9a093cccaa75f6b36101cf51e7897b,z 0x3acaf544f6dae501780562cc0f7496570089e10c850fcd0d06388f2c2a215604af12b93273c80cc7ba537575205044446cf698c01076695f418e176c37e85a1ecc1664f616357eeb8b89417e65e661fab208302aa35d28a4c747e769b38d5a39b8b9254bf646711ec2c58795d5c4b2a1c41ff88738003a09dfff80c43,z 0x5723dc79ecf6b844dc37998d8b7bc32663a38415423f2cc7f2ee28fff53e666c30b9cac62a4b95a092797d05614dce1d4950a98d3bd8cb110b1e70c78c01077b7e6e225c87554b8ab761147fa5d3c7c730b7126240b,z 0xbd7322363d2143c4a99090d52eb6d1a86c2911dff0787b9c0d9894cd356b7071ede6f0c52e4573737283261b9a2072acb56a2bd2954d57e05bd8685d80828238ab6fc73d0b7693cc38ddfe670e58c1c4fae0be195f338bb17c0c3ec40f892f70f71f83df2846e32aeb8d1f79fbcbf4f055a989bff368cfdf4bd484ffd9469194480cfc93d1db76b1984e22de444a3bcb,z 0x1a2152c447e6f38b4025346dec7398923dcdd0fd10df73abd07ac6ab58f52cc3d04fc5ebcd79a89f754072938c65df6788eaf6ea8000341ed87041117ccb2de7d5697a42ebd6cdd56823399bd77f4f94c97323e65ffbd89aaa13ed37bcaa9028cd3efb3cdc7658677761783be7b62948573c5765d0359993a4ce884297dfb3ff7cc595db262f1325c14c546a50c4f588245b8e0e3356b4133a75df2c387f022ec0b4b03577d44dea8bcf101281dac66f25f30200c92360d37e660aad0877d95d23c7b9278a362a153d65b,z 0x14f1be048f93e74f35b8e8e4b4aaa9e82891241846206e0d3ac4667fe739e37533291719601dc9c014fd2a08c5b368378acda3fda1098d861173b18fbf40bd8a4eb749c20d80751d5f1dac90a8c9cf7af6a12829fffd69490973b,z 0x7474431bec6cdc552d3eb3caa651c0d8b8d9dbb17cb5e444524c8d6070747820a4ea14e0242c3145231ece54f45cc4126260d7ea6b0637d7bd55972f4fd25ca8578b9e48f784cd4e28baac296a33bc26a4056b25a60b12e92c32697157f0ac43cb67fbd6a7971f1b46c63f6d3b03f892dea7e884d1dee6f13,z 0x12aeb4182cf5429d03b1caf4a58308bf8ca0f9132e7625b15af44e35b7ee232399547b422ef8fa985e603a1342b763ede0ce31638ed6788ca30a7353672a89ee4cfff03aab01aceddc942ce3ac4655e7b763d3c407a4ce6a4d4a6112a7c8e48d023598dba844ccc2c18fea73b48dc3465258f48c47df814f76898d024b3b2078d501351cf31f31ff786cad43e7d9e0c8530c231cda22108b37eee3b76689ea57e4665aceef3753,z 0xbdff9f08fedaa1b8afd67fd5394552ab8cf12472e4b4c1810a817740b99a0db079db678df4ff684cb74d31ae9ccc3eee2f5728d479a2e465593427056cc1a1c137e5d7a7443d3dab3628f9225b58a6a2939a0e7adbb1d11a531608cb5157d8d2198ca8b7fcdf0d2b9d7234fe7e58f2a52eb48de815b727455849a2fec63d5d1e25cc370a85b69faf2ce995ef890a9f0456ad365f1152c3affc49451e10dc0db7c2ce6ef070978b6eb17b187ef3062f180b590c2be451a63f17f620649914f3cc4434cb5ab3,z 0x1aac52443de77c50b2eca0341df92b967ed8c6e6cf40d71a217a2655005a7a1dd8425767a3f59b2bf278a694bffb56cc4a7a5bfc92b64e2fe64563827af0b4962898655fea40a774593e902b4b170e7054a70edbe7fbd26a450913adcf3acb9905b46b886ec125e53b3dc1fe7bba16690b4e432208cbdc23e1f4b95325405d40c0ab7a3fe74164fed6eb0b25011544a58aba913c2776d383dcc84397cf148ea7b174e2e90f136f6ab332e9744a9818f20f9d1c2dd78c3b79e36e816c2fa52f5d17d53d1d9121a37e9832ac945d4ad944abc07330a5226b77ac18d6f66754ac4cd1130f974b839b60645194cdf99ffbf59c32de4c14adaca57a8510a959546b486246eed73cdbf0576a943d179b3e5e17,z 0x46cd388909f263c369aa5e2811b2c6aee50114def64854f877e7ab880ff7934d0eb8cc42075089216bb647fc4229c3a60903560158f3b7121dfbe7727fe97565e0dc181e27f0241001f834b76d8d08968ec8dd441b84bf4c0e97223eb7424efc6f3eca2892c2f9a67b23382cf82a81146081ad7831d4b8a5b4ab22221a897b6565d348190ec57f3f9fc24e6c02feeb699ff59ca07ff5c5d3d5f1498285828be708e2355e2fb,z 0x92f6425d7dca5e322544ba0ef704ea1aaa34125302b64416fa684e525f84f8e132d4ab613332127a6135a5c8167a516b335370576d6203e6e784c372841d2f3e5bef57fb8b7b0bc34503b20f080a3aa32ebf9847c9cd6f13089e41c5b2a5962f12b3f348943316c2017274a010746a0032d54043e4e72a62d7d92a8ad34664d123b1b25b967da8f8fd157fc9040ca5f6825360fe36d35b837017caefc075836af322295840f29401576a4f6757fb836f81852fcf5daf853,z 0xbb851a950e570d03c8f7d5976b8cf663793d3f617400cfd4d0e8e20fe83111d6e10759674e68a84d752b299b3b52b7818c7d22f2ff2e205beb8e9ef75d0cedb7f8875acf4021e523c861fbb7b4da7c405558a762090a133eedf0c7b2725357b3de20d6762c4ebdeea492cdd655faa334edc4a285a9fd372d1c8ffb15bcbafd2b8a66ee21001ab63112772f379b50d293f27751d92021698dcc3d9e1d636d15487a91980c3b59ee790ee83561c4f28b5b,z 0x4461830cb2f4fab3b10c13157fe754c4b60ba405cd586bea0090aa6fe2ef077e74581b2f5550da251a31c371be8cce558b58b1508e3618f26909bb88278d7f5a260781fb60cdd22c852eae4bf1e592b90a23690a423f53025dddd135bba39596a87e7159f1146c110fe04a6db2c9d3223997d9f09344d5ad3718bb4d477878f9af8b,z 0x153e83ff551812c8618cd71a9466f078b0bf98cd2e634e519723208d23d2c0574fc57f97e8181cb823cbc192b12810d6952490d2674e367e460626897f0f2a6c763d251d12422e2e24393eec7cba0c5e7185eca73465147b6f33c90c77b15de458aed06e264dbc7df1bbc5130041691ebf11dc9bdbeeb5588347b428475a9a43919b4e6157f44adac07afd2f5c723f6eed2dc50c60f8736eed492ab8676abc333ec401107700796c53f0a3442428b7425b036ed06e34d5a36a171e5e854eb,z 0x42e3d965d6feddff5d1620c93d5bdfcfc29a74624ecb74d9ed23ee8294cba96dd97cca33fdc376765f27420c4377dc1e19f6c1bda33b47c13dab6d6245ae7e0aa0bbce7536e33688b2df27f94e1b3dbb41472a94f797c158045eb9fc2ea74897789b053b40416b5fe72e64244628f5f548ed1c6c55b27d874f453be2504592bc5c3bd72b0ce240dddbd8b189b1bfbb6e049c9a53e7779f6850fb7fc0352e730021c676211d728a1251e27984b5933,z 0x1f4927e85eaa2251ca0fc7918d9a37b321d5668ba5f5664a7d58838be907152e17780e3cd6cffc741cf476f7e548fc966e0d9758e49b2c7255f077c4c722b7fa51ef8b419c4045db137071541c20d800674ef6518e8f22948305acb9f993020b83fa58556c723b77a04cad232394fc3ff3b6fb061a31f1592b0832c3918093bf4e8f057f20effff558db,z 0xaba6c845d4690246955e3d266ccdb034cbe4aa54093639045dcf46dd7a1e72f042a2cdaebdc54df80efc11dd423d6101cf3d6331152b2ff7d985c55d8fa2b0b30df390cb25d565544c10357beb3bf07d5773d64c746cd24d218071a34cc6359ddf702dd1525e45242cecb268386c545c15a186b3d49009373028cc71c4ee1da0ed3f8d37b,z 0x1e71c09b97700742c6106bbcc3575b7b2f47ab071d9b9fd770dbe388276706bca04f0afb1a1909f6f5551989157b164d69813e0824e6432a581c7f4b03384b985126f9291262b7893dde547c767ef153b693e4cb073acd9bfb161fe8427460e9c081a1c3a32a16baa8c2d34ba129c43cda344894726d13657bbcf91d0f6ddd4b437da2db5f2598207b362f868209d050877098254749fc1b0d0f8c9be1060fb6463b1cfbd05ac6dfdfbc3]
def cert15 : List (ℕ × List ℕ) := [z 0x31ab4655b8a5ca27b4288aea8921010a4499a3775083bef0188d0cc4b9c6fb20a78929f028078c0e8aedc323fcd8c8a289dbc765fba2ab5f5bad68d1363fb88d48c1019d93654e09c03d072497045c7109b83f0f843274f2eff1cfe18336040818f1f114c0dccdb87c7eb38f35394e2efae4a0fb6a9d7797fdfc7f56d2b4050b3f60409f1122cc419273fd72d7e607d01adf959cd2626581781d0681010399a79900922fb0e8e2b74f4385cc1468a0fc73c10f4ac7442225982ad72be480a951ffc99c552bb7ec841dd3e96d0e7bdc273ef8d2dbab429de01910aff60082c376d84fafee4f6edf4a9d176a837fc4d9a7fec1798cf6ca231486ca88a6b0f6ae10ebc6be33c6a78ab7ced8f5166e20ade5e6fd514993da901aac149b3154026b197f9ef0f0c449de4e0d47553ef0997e2d5d378c48597635fe1acaae567d82e7e5eb3113,z 0xb6027aefa836254d9add03d250efc5442454b1077acddd868379aa2e97c98c2a90ed3417932f47ed1c8b9fcb4926414397c8413052314183c735afdd041b562b6a93d8b32f43644449ddad30c1055467bd03d45a6d1603bede3c29e6df267806e0ddd6627a48d203eb90242cb934cd5e60ba2a03f86e4a6993,z 0x61cbb182b01884948e913db00afcb268eb78ebf4234d8a6d7bcc7ebbfd19b7aa59db862762700a8985c1f3fab2c4f164111f8c087411111000059ac3c5d01e6661059fb0505d17902c9c3787d386c586fe4c9789f137e8f22a5d670b55a3b26d35b3ad3d879e37f30e35ef9cf460354fdc4ad104a4f592d8413,z 0xcbb203547af8ec743fa50b8c8377cbaadd791b8184f1e1984c20d9cfec4ffe51ea7cfb4a01e56f7e40a8ffdc3346a91b1947ea74116d3981d10d74e429a7f734a971d3d09af57b2a6edf3d69ec248a22af1450496fba3f6f800c93725366e8885ca8d693efca54e3c2fbb98a4c068a11c7041b4a3e867e126780f02356a434c54ed63eb912ad26bbb20bbfc6f32ea5b9fb1cc9e45abf5e3ea26e5b8bc2558b47ce5fb2eaebf1df010262ab2f0cb0bf2ea608fef48db95b0c14acc0370c4aecdf2410e73592b6bb0d3f98e8e91142ef12a5a8053a8f64ff2f7c0eb7ab70ada2ff88b,z 0x7b1c1f71a663a97acf3303bdbefcc96f48f80e6c60fb57e4584f6576f788229c226275fcd612560785dbeb6d780942c2bd65ae507598cf4f6f50b5de102c08d2aecd4b3864ad7aaf61d7780d8af03265d0876324f66bb0ebacfb5e8021b8c0c37690d90b653105023d7ff68a4d8e0c279065bcc55d67e7861bbd4de6e6b1993b86f00f8df6ffb2509296c27d8d3c4f684978a7f518e9103dba634fa4897c64179b2908b02ef289c824687d0a4b9d18adf8b042100deb815053c14fbcf06bf09fea9ae4dd00052609d6086ea86e412551642f8526c717,z 0xc84564f8b71fe014da3548ce37a4511366a385d69e4c998f3ac0c55d97a1351464683530faff546665e42e961c7698a4a3e18161603f6eff418ba7d02fa1869b7f22340303a5c899260961e369ed825c405d2467df19a7c34ed32fa08c7a5fdf670a27ab4eaf2229b0166510e0c228db523eae55088391798c62f68af948387b66efaf96aa975642c0b44b0293c17e8dc7639f24eb3fc25ad2b38e988a08d21093f2370219cea28c150295cb86ac205765e32dfa28057fbc7829730f9af84d5f28f7007b74998d406307272f95f18d93,(1,[0x196db6d97709b2e5f3d315d34549c94ed375ab5b24d9a4c615f2252eaba167264d5c7c885e2b43a35e6f02a153300fe3ca53b6fd818805032da510348dd3d653a55064bbee05321b3c79d986e4529120b5a6fec2a9ae68a3739ff0340e3090cbeb86818d967a44640beeec2a3b470dc501f9b2a6f495810df3fa178c86cdcc18a4d6aa9c1e83c011986a316c74c2ecf4c33261ae9ebf57cab082fa20c3f822f5c7daaef1df982163dce78f10f5ec3740a6ee376f6d78fbe54da18500efc358a823b8117797eb69ba41b3acb5789e6833afde69c3201d07b8fc1de169b8e873882c5e8316c251b9808f6dc4da6b032fb4a72d2e0b66f2c1222e54cd607196a42257344da2d0374040f70bd720ac5092ee13cecacfffffc417fff,0x7f7d2f9e906d7466034133959edb67d9a64ab7aaf7e3dec53a6079e5bf64cc833a9ed3912b33bd320395a9100a72685c2276dd784ef5c84882c372b1320262d7d35cb8b]),z 0x837ea92c603312995313a0ad85500c7bdbcbfb4a31d0eabee9b0dd711de9738e1e9602429f9008d0c29a5f0f840fe1ebccd6aa33ad2622d81aa2c9b91c57fade58e874ae74e10e0631df559fe73a2df6c49b92316b8ce254142fdca36a5c44d70a3f7e3d123c8338057d8e73b43b7484bab38c7a089c47435647ac61252f3bf7980bfb47fb51b0ffbdbe231fec00c4417dd8b5db19ac8e249dd33e51145a2f5db35b86ea8c05406a860efcc22a3fd8223d1106dfcc9ad6c04e77b59fc6bfd5c05b3aba571cb0b82a03a8deae11f391d90cb598985c6e4f410d4d531c716bea365b1cbc9fb0b5760f139954f445ee0496deef5ff1cb842afcf809bc6991553365643132d786d27bf5517d40b49a42114248e2cbf21e56592aa924ba742a2f12fd479c29ac24cf4dd873eed755659dd286e9ccdf6be7b13ae2c9ec7597eae2238b2186a40a1c33767deb6accd5c7829bcf0219ea4fce2b73a3b87ab863b444abbb42326110b0a6aeb61d371ef3b,z 0x1f47d49428036c7bbefd4b500ba3d6f976cb8c7156bfab06280b62dd1a44922c810428a4f378fa9a498baf04c4327c23d4e732b5ca45e8f89f393d326a2d804290be826fa65494358f4d6b6752a6701def77e11e4a13bb207e9ccee1d714c211a44e0b206d7f7c9c600709803bc9ccd1cf23cc8ad4df2579947491d4d87174d7cd9eb5c811eb97c85269d647007dbaa93,z 0x2256819f1b4b8dff4fcdf06086e38e4b28bfa51a222fa45d0535c46a457bb560e5d2d823cd0c322e7ba4082f073be289e28639c750e207d3bb0e5fa71ac63ed59904e1e116d94064b3b7387cd08192cda9873a79ef9ca56d00baf2f882dad2e7b78204ac01e34cb1f533f145942a149041267fec513873154eceb5f61c9e0cf4603a0f9510c49104e21b950df9380da6c0a3c96db7bcca984b7e3cf84225763c93b4a6bbb2018a3007b09e24c7421c79bcd38ce77740ac0c2e4bc0ae8bc983fcf81fd4f0cd700b79a65434eb9ea0ec38b2df827cd9782b89e33130031ad62f26d37a6864c1646499cb10c982a00b8d8e48d7db3a8682aa896bdca498f007a4cfd8365fb710c3685b,z 0x1ee03e3504ed5cccd76848c3888f850d39bda2632b1bd2a4a18af12ae8a5245e1bc6fc4c4b696879828727e927d4179c4a4e2b2e818431e8b9896c2795cbc06f3ed11776b1727a912a088c5364a90b328c1f1804d17f52bc175049967ec4044174d978af82567d36df20547f96440738c3f7e31d11e5a9b09b7e1a0c242d37b7cddf833e0b8c69197f4f4249f1957aef63f1d9723aa6e8e19a18b0d7ec34229275a0ff10243ecf059d9d7497e7d2286b0ecb02493c0a14ce77e45efbd409f6371075f30151052af9097f79dca9922e3c355582d2d6d2396503c8568e1a00ba85f3260f0b26fd35f3e3391444753c99422134cbdbabb2a92b49591e74f33f1297563dc814e58ce388222e74f204dd706cf858785a50e258689d5ac68887ed9ed912f11c0cf5d143894746a7670a523450ee996065839d9efa60bb48aca16c54cf037164d4c412e93bd8d51afce1cf98c518eafac0b6b35af03117,z 0x25e9722fa4e8098b4ccc6beeb0524c9cfa3db2ad647b1af4014904e5187e37ac2c48188a129ba02eb3a988993901af2e7735381641a9db64ed44181ba6abe0ed4e341aa41d1b22f4f442a4e52ded0997c119afb8b8758dfe576752ae40f3c948779add993dd9cf8d7cbe08dad674f6c2967048f4b94104672074b6d9202fd4c8f8f85c23bc978381eda6fd6c8d689e2f59df2d8cd6411ae3984c90afc66113ff5ee48371f58847d21cab7eec8d4c5154282aa8c098b,z 0x3e3035aeb7d24b91541ec248c331b2f1aec3c37db954266d3edd14e107660dec1958b64922234dfef2d008ab3c0cde3468f31d5278203dcdc08c750648a8c6f011f185d4303ec3d2ad1ced6d9d1b09d45131d7a00342c0a2da0b80670beb0bcaed10310db0f9a503f003781f1b2d8ff987c1ae4adacea3baa64190aa36053e53ef60bbcd84c289250046868b,z 0x19c8f0d51973a6ee099c84a4956710ca7da953df65c54e61a732904d2fef542c43677eda189d101b8a9a52620032fe36bafb49cd036c484827beb54938c4965389ae3f007c456794020b8264d48168051e86f264c322618d6df408e043833bf587a8c4458a42be08a2ae4693b3d7aa4c8af061e05d1518351f81b56ff05d7f9690544c41c0626bc8df6a6dfeea6863c437669a82a099013a95c0cff1af1397be5fd0aa2fe6814f4476fe0c43a7416915eb158943d4cddd35eab4cd2663bd074d94652c7f0b5853e07d8daa0f436a8b,z 0x336939798b751129283e7770264a1d3a0e3988a67e3bc017f73ac3370225acffbc80fa4a877162030a1a7e922a12ded9879b670128c6164a5fee134182371e1839c1af9e1cafcfa4a56d3d2726dc4dba6f4d5f678c5adb6c5818a77f65ec999e0148bd1d4ffa07c17730ee342044cb39cb462ff1d53873574feff7b54785fe13,z 0xd1a8c022239428f6e2811dd1b4a45808e77448861cd82a472f59e146f30bd152ce40bee3840ff2256b425b72d4aaabe9bf99b8542fcdc7e8e485cae3bae2640da5e9f635c70739a8852c014945bdc5746c2ef51b1995d9a8bf0b58f5c86f6e3e934b9463efcc3368062ca70238f34ab220c6d227ae997b61e6b21eebcb25ac26078dd58ee3ee534e7c562a59f9781f1ba92ca298b62efc08033c493c430f60fed8576e62e9561e1cce713a722216d3a0ccea30c2718f9f1804913c81cb5980bf40c438c4f228f43aacfa112c6a9583b7d732969c68d8bd912262d965f1a4a868e3,z 0x3529492915d3b89ba53d97e3fd0a9f7f39dfb753e2892f957cf172a65a2437a3c917b457cf7b77a411e136eef476e7c5044df4ec2f56aa4eddf00d603b55e5b26df62dbcdd59b5f363b030bb98b44698b2fed96e19065bb7a8b3f40956e3a5a7dca1ed425164d8b87280c22c90a6485ddab00840b10067362d428915b12c4d9887786909e19e2c9aae0b31c893e2dd298d3c9fb3689dc3c3894ae0f3e65aa0a1fa9f3414832530264e972c930494d668ee8b,z 0x1f798acf68291d563e8a5ff3ca1b8bd5eefbf14a65caf92da65ded2a24701ff7d2b9d33cb189ba74280c12e205dc9c69ee2b5bebb3464f47752407beada12517895cb65f409a569a78e3f281b33ad24a065cdebf901e3aceb37891dda7d2dd07d8430c7961d389e0cecc61f21792113aef67870c0567211af51e3fb3417e75d6f0da9fdfde8710a19f07806e63a5dfba05fc0edd5b7a53cd7ac6d0c04271043f47b63c19d231838b,z 0x26ec171486f4912bb51d5df41bf6f209db03d85b6d5679a91e35043701e33a13d527f9b898132e57f0a0473c1349b36c77a067af616a6722a813f693d9d01f9a9a0f4a278832bcdfd78a16af286079a96b6aa590abc8d4f229addae09c6afe702a572338284a67291d8c8fb726f6536747222642b528f98a1021dd7290f14c16dcc88f40a46756e3cf22d4c83082334cb3adb71efceb00df95b16afaa004edf80920b82ad0ff41d4a3e950fa54090cae56048db335f0dc3c205db232fe7adcd057f70fc769d4c01427de007ede013,z 0x1d82049f07ebf4351fe84bbc5d4c6d523c588e0e5915c7072435f6840730142f4e3310285fdc882cc07363785e92da840f86a772a0703567f910036dab2890116304c64422d77c3de6ae8ad72a4aeb2d6b16c5269dab0efa16380dbb85ecb09427f7157dd4288dd70294a28d75f0a48e3d5daaa189163666337b6b5ce760ce228a6b28105c6f2de00bb5afe982942d8f2f04412eeb3c26b7fe7f8ed99426fadb2587764e6ba6d6540b,z 0x8781ea77797749013b23ddd4bba77b1c9787af16c3284036a02dec2d7e859bb66b39109c2b87a09b99608f24da25d1be8050a3936eec1da2f08391456ad30a8a8a5291baf866dad7898de78b6f8008a8079d62b8c290a974fbaf9023a319cf131eb025eace0a493894ee481eae5b6fae76c1db731348ed73f3197445c98a56a4b34090b63388bd5d3eca4b844f64bddabe7ad439dcc48497702ce7b9fe2e69958fd128423dc89db50573780b5a446d02d92eb0039b0d1367e15904d69313fd72591b9e07f6a394c12d10d9480e392efb8b,z 0x7e9dfde4318a70d9b6ae5c4d5e051d9584b2c94e50592c2bc4fa401550adca9c50659eddd2a09896f30243cd0fc5ba14490e472a5331d6ec8582cac6f7219c2a10be88fc6df98f9e856c630eabd87f0894a791def2ebe02d5d7a4d7bfa558ee64bf4cdb5c54070cbeb98be520c231fbc333f78d978ae7e42f7f3c0f58c4458be5810ce409872f406e809f9018572f6f9302109fa99bc37b413be2004b7a92d3ea784187119480e7c9f7cd16515384e1a11e85dacfa05afb2391af0fe5a07c10b0b,z 0xa667e6207b3430af612a754385fa0bebd87abc80872bdb3fc46de4d66008383a1c8c0eaf36b7210c1572c2a9ac7560b1b2a01c9ff3b65aee34952759b86ae1e1504459670b0f62e1bc27f3ae4cda4f7f608d13f980dcdb5075e264bc3bc2ba575df52450a0a017ccbd65b8f63c2aac49f89c056455406f08fd44edce3332e80564686bd9f95a139fff5f88b82e5e47224050ec7cf1ac5a67ee4efc8c333292b89ff4c44373993d21e0cccb7a948e5354a891d5fdcb6b1f06cdc6b69426c91187b52ff31d6c53c8c38d91fc930520efa79c8645f8bd5a1af19aa063f4b50735327293ef34a57230b,z 0x868088d427b671f8a8dcffa12520981e7097f88f37b7100e72e4b45f9ec5b049cef6a7af7119f16ed80d92fa17113ad95fc5501755e8b63ce2be50492207076c575a93f4e96fede9d7afc270499382027672ec0bfc6d9f68619e10d7ac7ad2b419554ad5a9f1ff869f60557fa40fd6bfe8ad83c59e5d49bec1131a7ae0313bf345aa9f07e4efd57db243bf2ff0b910dece746a5d40a917aa6fda7bf9470f6045db07f2f6f9e8e71fe1f68dc54cf39e020138d84baf20449bb7bb481aa22b2bd5585ff7041fd74541164da4c9983c5f6f818a07f118fea28edab4f20c7b8b47f6ff93a13,z 0x6d2e4f60b11591e98781343bca64237bb18b6f3928b0a7611a9e0cd3b01b05e38f629d00bb3dc56e81a908215e9cf6b4c567a192cc79d2fa31acf2ad74e387cb3c3eb71c8ec8a34fd2bcc01905bf841b68e3ca14d89da26fd21f75cba76a445786336068ef046f448b16cfe01f1e2b2728944cea04fd55762be41f8f2b8942cdcb47f00399d1ee5d7209cd5e05780012c8502b328752fba3d1037832dbd74033f3e0ceadb1a37aa32d8e3c51a81676ae9b5d9d31bd9b7ff0a033b3bdf411b0690969a29a6a9cced13b51deb50ccdf969099906c21919b481266d8d058fc97db9352a516df960b,z 0xb6525fcf96033858e74f6f5742e081c8780fb7d9908748612abcbc09c7ef2d955358fbfa46209b79ed76f27bd8b4ed87f05c6721e4e37d6cdc57efd96fa88086799604cdda7f9e645759fff9668b5bdbccbb81710990b55e8eb036b510648122bb5aed5cbeb9911710131c7e3e50c2089deda2dd4cc1e2f613041e4629349a2bbd11f55ccc679facbac05dad64325bee1e14932c17f306841773d77eded1def7f00473c479aa80a10ec8eddf18d718f976fa807362a7e0cad3b60531a32fa13db9a2419845d5d6ad607a7f8102a7d79722ce2f620357e8b4772a55b3f11d637f65722885cc63a39140b,z 0x680fa4a3ed4db90cd5122f69f400fb86ded53e70bff5e4ef39208f25303a21e6547e7d792311d6d2db84f336a411ae2ab0dadf9658a9ef628c5c4c6516d8bf2ccaf7f971e4e28dcd4b5cfef4dbb4577770eb5e9a12e3d41d9c8fb87168ad2e001e351749d8a4236e655ddc6a812f038d755de59bf9ecc82dd559909d203b8c4328b9cd27237c7e84a57abfe57fe23a74909a20c9ad55ad3968770db62005d82a73f0f27eebdd4de087b155cf4be5d661ab345710b,z 0x3a740d232179ed79de4dff6f0fc5dde6611a5439aedc2c98ddf9a32d1594ebd8dbdbbbbbb4172845a131c8ec13c7a66988bca5c7ed58a80a6d5f887b1b2dc950d80e4ccf4681ced7de6121efff3cadcf804d9b6bcced54b073e013ce4adc4c40f8ff77c429eb17624d747f6800f472a1648aca8d684a3823c0a9b27e64d51d81c70805990b797441bae3cc851808e757a7c758291069d2bf43f5af4c000c81daa35f23c3c2bba3e54224b9812476abba20b,z 0x1d60e97e50549c785d4f0a57411b8a52c52f1c9a81a92f1a682b4ee834ec95a8d35fe2cfd77f1efece5524579cdef5d0d89ef418dcd431c6413e3f4eacdf2868f8bd249a54423bf303335b1c27987262ebf8c8c0d5d90414d5c5f458fa195e993418b6dd2e5afb0a5dc849cfa4289df1d4edc4f60b389ebf1d39d094ea64f2df55400bbc4a21d505cf7998f7f4f2cdfb8e89bdc947054fd54d93930b751fd7f08e867b29ec4c1addb4f2be63c9fcbe696ce5f901ab7e2b4da49bb7ba708ae492c9835d0756a4f4bdb78f5a77219d1dd68267e2b7ec8e39655c3ab7b54b27,z 0xae7f82ceecf4ebcd67a0a1f6731675c6695e1a54cec8b337e935d14750e92f56abc8f4ed009dffbfb3f6f5994b583de37126b5214f4045a729a37a478dc65ed0f751d4078a70f489ac59ef803b5ab12d7a47df6a278a301c54c5f5fe1c9ed889ea62cf436cf318c581e7ac1a1f005f9797a53047d98dfade69d19b22ce73df3cab8dec329c40ccefa73b0bef55d0b046e7a315bea4373550de2312f5c49e736e43f7d9beba40b77cbcb24e63ef48944aefd24ab4ecc23206ef0bf6668e1ee823edc5f3cf8eb64b21f266c1c7bed34ee90992fac1680ec2838fca7753ede4119194b968d7b7c5a00e03f41405ce6a81dbca617e395bf6310b,z 0x54f96ba5b0b3fd905dfad2d703a16f6c47c4d91fc5adddb88c670f3400e951580efa62f46ade84dde3c239cb39f86bb1ee5a43517a090995532ccb0059fbcb8e08edf105be200aa2b66818badc155af46c22225725a99fd45442e6c2c820beaf8903630e1cdae7cbd969a0c42c285b3edf4b21f7079e0861e88dd4461cbd11abedd6535cca523663666d9493a858d49ebfe7b279c071cb2003b10afdfa45d31905dded9f7a590a40ac2b8cf91c7070ec678089fb884f0b,z 0x1dbdda15e68c410cee72deed662a7cc9d410aa887c2bc534082ad0e33daaa950fb533ecf69a87fe0b33daaf23466a587bd8b37795ea7fa9fe5061dcb0229b6706f039b59851e887f902df12a1c444a9c6c9c5b1fcaadd4b05a6b375d8dfd95204259268c09fa587d9d8f472a77494e73dfd3318bcd60c8c0d1a065589dd5f14011f5d437f746b47403d6f3d9e3dba95f77a348a353ef8271f35739795a5051693c6bb9ec88cc17bf8be7cee0d44216cab8d21fcba266a4e5a129aa45bd5313,z 0x18d801850b78e22cb721231c915e5d0ede99e97c696b43ae1819f70d9e8072d0c360777157b6874333b4b6717cfc37e93482ff8346f8fafedd7add95e12662ebe1e3ef58c91fcfae11f1d4e5ef0f769cd59fe19a657339b97057ead7cdca3cdb8be24bb3149306623672378ecd2db8523ea0800f800c04c5e36b987ea3b258bb854dc14f2f4cf1008feb9628ae7ded208dae042528ae9002ffb1b301fe2a3368dd0fe7795d936eca333030519dc43540077f1c61a1856df24a3af736b893,z 0x4a391baf5cd79bf61d74b5dbfb951235bee29116be6bbfe42ced9c3b73e96185fa65bbd3d9ae8cf3fab114efae4e153d051927bf9a396ea1296cb2f3d2f0ed0538494ed24dfe7e1e6d4584eb10331cc8150241196c11c2d3e44bc5ceab97d5e08942e09aa4936f997d900816eb98045655851999073a6d69f1883d52b6cd691d8fac70bf83ff3e5752cfc9d18168f2c063f4550f1b86c6182e11ae788466ee5272039343ee49125f7aaeedcc446514aff03338b,z 0x2f000428723c595af911a7a1c7e046940d8ad82882dfabd760994773328122d2816217cac50ca802e650a5f3dc0fc1ea7754419e6f792750ec3cebd01ae2761860b785390d85da1904e96f1f732fc0e3db3567f7ab2f0dfdeb7d6a2ce7805e6108113661ea286f1c0c73774b364852b49451ae61e0ba86f1201f555d9c72185dbc82dd61d676a2c4e987a0945e1d5cbd3a1beaaf6540a964fc92771a633386b0f4ca777d84cfc35918da42b34860f00d506127e197977ad4aef41d85fb50678e5f2f0fba1243,z 0x79bfefc6cd22b6852831afb610f67c372dcaccf4e1813f4d93913b5124477a3cf983257fd52cb650bf728cb9d327e68424cfae39f20beafa189dc2c3fcaf16bbb6bcfd0222dc02d461c3ef8b76000c94f89f96407ec74d0a368a1b76c4f51b4b2f315c3ce74e385e782056bfda27c78269fa7d5fe4ba999917fe0fe7d401eb4af668b59d40618251906ddfa11b7726a598137e56ebac654934ec51b722c9918f32ffb9b21f2857d27b6e9960c8d28ba63cbf6ed100f307ffc873f4c438ac520b6e8b,z 0x8a8ee137534ccacdc7f58fb51aed1a1e5de14b275a4df47112bab81ef5246020846ab4b01ec7cde8ecf52bf778e994cc378c73d02d208c7d4a3d6929d5e3dcd78672eea28cf40fb480441e2928d84091acfaf031e5d5c2dcfd00d2c8a6e9d807e122259914ab792a24e00bae0782d2508321d897e66561dfd668e73f054b56468191738362474211f2e0547a6b994c4ab7bb14c0df17,z 0x1167a7fec10feb956f128f547a88b70e3685451c752a1f9cc71fbc02b5ce7fff7d7dec7ea1e64f33ae0d1e83bf91b53c400ae378b19bc0eb5e9f45812ce1be937be5e14161dfa11ee0fe8ec0f46e336262b1aa57d484948fabc20ad172d2faf650fc5e457b34fa4eb4abf1c7c8dd395e2fb546540da47c1a47eb6302bf169ddd5c38b3e6f22589569b22e91b504eba91fd359242e0a160149208470e29f81524b48474dd26eb07114a0ff930caf1d4b12bff701faa25da9ab98c5f3668dc6c0b,z 0xd1140a59871e8308368e769bb23807aa71f63f052318b799cee2c125eaa8fa9ab9009427e320094e206b5bb29d7fac1a931679f5306955a1f2dc49a58d959ff4aaf63b3da61bad165db7eeb2701b921047250a8dd42deb5636ff494fe652d2e2f5e67a606cb91be97bf5ec475c45fde6f0a207f482c9e0dcf4ef35c0d867f389b572089833d7d50fdad1ca4a992e35b1480f2517bf05986c53df1c81917df72d2702924e10d68554ad1a6b91da881723238b1d8a1ce577aef5ce0cb7376ffeca1d080adcb77862f569245a5c10fc08e55176d911616888eb,z 0x790c8406882949f9f1a671c363e60024d731cf933bda673d5ba52e57f7af6b8d7d7b78ac6b64cba4b1955f6d2a95ee966738f8ffbfef363d8675faf5f78a7d40863f80398e42ddd764b0278bd8809f43e1d007d2bc923785c69e60867cc4ea092aad2445a1c2bcbe3e898eb8a31ade81ed3cb4123e8122e297221a32599be5727ebc793e9f79a54892ca07eb7000a2e0a6308c6098b04ef1d77bf54346efa24d40557544e4580f2c58e7b44645f9d88f1ff52c99ae072b820f11bbdc9dfbbffa28d4eeffa5ca1fa4539c3d091693c52391ef83b33,z 0x1bdc369f74facefe5dc5037e5e5e4eca8243517f6a381ae5174d68068be59795a7d0dd336a972fb6ac7f48eb553eda677b1e3514a9bc2886ad767f39d5b913012457d3c439a0c5243b75e92f756f10467357c0d83240a9aa2576ee6a1cd0e01b7fab251c4d0fbe97ae06d8f0210e159388e00683ac924b11c828c149dd2564c8a9c7fa0b9cb64fc6fe849953fc52319d503e65ad7a0d780ad7d7dabfc1dde7f36587872452de409853861cc5d0b,z 0x82c71f77795c36ab583e6ad6ae126b6a206c98821f1a4fb08fd8128a3b8e3f7ac514c773e1e1fdfda4670cdc00f3acd32f83567c2b67ca5c5a8177cbd37d91203e327ed63bc314659f4741960faee30c69ae187cfcae2a4887d47f0eb52d82c02ebf53c6ef3e83bc2b11bb1479d6fca968a501aa63913f5f6167a6d57e0e56531267e17aab40cca2c64e025e8471c2f0b90f7b5737a5e5ea1e5632e8027f38b,z 0x29053e8ebb90c73c676e12e6559da7c20e621628daa1d0a4108cfa0903a2ce52e96bab4c968f94a6bc055deb3b7c35e95b09c6f340be8f723aab177ee7cb777e0b82cc7c45f49055917d89307c60ab693042b979ee9467398e7d992779ee86483cdedc27c4027c6cecdc43fc7a30499c5bd3613a73d5b9b65c4ba5e0eabc2f9a75b2b8b7451107858eafec2badfed21971f9e16a9c92cbe9585674e9b951c086535469d2e2e6ff8c30e235c2753945c19b16a55a4941205c4c75301d49ebb1809f706e302ddb5daeff166ab0017,z 0x1dc9a8c0cf911b630f3248ec84c07f0d4d038147d65be21ba9c6540d45da1598df49bc5e3885ee3968c03298cf3871cf5700bce9ad784e44a7184e1dabd4283269583fc814cdb5974ad3ac21e53400446f6ef9b518212178db2dcc812a40ac313991746f8887cf257f8b16c68002195510e8564e099edd6f7aab593997690ae6a5ffaf3bdfc967e8f4a0cd57e947f1a53e08d0624b3c27da1ba4b3e90b,z 0x4824ef3ce64e918ecae0626b321ae7ce122cfec30b266ba4f928481ba3145ab731222ab0f5f953248ef0cd887220d1faafab751a4c709717695564eb1868e31a312abea6f31a68c2201f5a59fea49448e88e395908110cc0baced85ff0fcbf51e4f97fb4f3d784bd6db160e78d14b074d698c77a67ec060e9d3ec830c1718121ae2414ae5c9e798aa27838d9aa0b,z 0x59c8f5f6d82b788be842b74aefdecb13c6ebfe2563f42d109fe709ede4402c977702178346631fe3e767bf0cd68cd10317ad1fc75a215037dbb0ea878e9ae1a2466a7c8280419fa8b204cff4591f0d5250e97c89da86ff195b7edc45466c2a37e0e297c6b1b683a5c3b74a66102877375adb37789023fe4a8334136298bd6c5884aa0f99a08bf0749185bda34e81c6a4878b29dd880f88cba3fafb73c3da744880d2bf5a9ccff85139b7b7ca9e2b7e57976b9dd72c863,z 0xae33a8f2fd083ee9e9eaaf6aed45dfef5af5dd6a842a564317dff0936a35b9f1caa7527ab3db26be3f5a2e8b8ff208b5d715791dbbccf783be5da4a2384681283ccea356af4c635fb57b50d50dca7abbff9e3108518daa723517499857f919f8a1adf6aeb15a67bac8d8f4bd90f731e4f46225435305772d0df203c69d1aef18055dec213a005b35261b99a3d25fe7a1389a275ff649ad21a9d0b0248c98f878c74643610fdbf114313fbedded3ea496fa3f0c6baa7a99ba9d84c6b2f411e7ac7699d0d98aa6fcdf144d6f6a0985c12fc9edd80b98e4b4c13,z 0x10b3532808627b9b24ee36529fb78719b9783611a000563fc06b58a9a904c3ead5f8390b7e436daba83a37924d1aaea015dd3aea2dcc99ba801b3494250f21c709d7b5fc599a9136c96a4f472cbb9068d4b22a562c7bd47e75881cc44036915cc446340304436740042548dd08025c4bf28213523a627c0a06b60c99e368095dc82751c27e7b59c55cd528eb2a14f43a708554022b01c59691bbec5590bf99572b4716d0e3c9f59627fc4d9089b4260ec7dca2477fb859212ee96c2fe5b8bbf2e6950e13,z 0xa9157471907cf2dd861a082df18c74ea4d50deb9600c3c50030c28bb3190161a8005c591ca7d6b4ea22157f6d1c806225c9230ebbed2b5b503343028b2b8a5ec98489862bc9e51f57f1ff9fce17a217f63f7e06e69d0207f9aec0a97165146f7472b84badf81704f57bf368f16365d53a90cd5822a5be4bab80479ba4159bb185aa39a1f12dcd133fd19bc2b027d56490e7a418dd153adfd262dfdafd6c5b7f5d089d7ac5961049b765664bc4aee6b4cc6cc2cf467ebf8b,z 0x24c04f0dcac414a90afc7b1f09d414c75ace18b1ddb5c3ed42fb131a616bcce9d73c39c674cf6280ae84b860c2eead4cf4da683b670fc1d82d5c825fdcf10d4458cb1dd4236f4e5dab2a8a5b08acdc2917d79093fc8a204335c2127c3e0d7bda4049bf7907169c7a6befd45fbf34c870ca768319e4b69d9007fab2000029dcf71d32bb799a53ebb670ab92d2a93253f8abda0787c1754fcb92c80cdfac6794c7fa7ada8afe4c91b36758d483ba27e0a4999e46be83c65483c796b5565f86d0b05d4249ca2c72e7a11612b3fb52e693ca490ceeb41be75164b9b756d6f0f73cafa6236c4e48c26a73d133e28c21fb070086e7d7126336679a4993198b,z 0x51adeca4c5ca0692370849d298c1e37f262631bee9fe8d43a5d1433383180f14bc59100a72d5e5f6153ceccb59726c63f6e45f6501f050dbd12c7c79235b1c97fffe81a03fad29111243f42aaab8cf51750c4c6852e0ad235038376ce4231fbdb019f8e8f836dd18a33df2c62f9d6d9b7f99d3dfb0d8edffa22bf74cc3b70c52df37f2229f928beeae22963095aa62de8f4bb867442c6998e588844a45497ac471968e6ad5d88f2e921b8f8c29036698ce2c8bfbbe647b5f724dcef09c94f4480fcd60fc120e8f01a50bc421995f58971a4f393b440dce3b,z 0xca4e5d93a072b7976118ba096e9f36054d73299d3ed17adb97a5e64db24d156da50c3826ce556801ccf049be601ac72c0d9193e5a7b57301a02f7bda03a9d3aae021454dc7a223c36b7813d7beea0c2eb4f9967f8503ff800e7b9d830165f99d24a7a82a1a7b0eee5e4cabc1943385e81d7e4a82be09a3e5d03c8264c41e75e198d092f86a1da496a561bf7e5aff38dcf9edd6ce47aa62ca1332a2525ea25d8d0ae676cd199e1c5af0bc0d6b214c76659659084bd782982fa3bbcd8abd3c64b7d43cf29060fed99d892d1ab38116ed022345270b16f54bd0ca244214743de296d55aa8730822f063,z 0x19a507d927aa0503066d83a5512684e133e67e7a85742ae5cfd248aa7bdc94fad2b0f39ec3223e5656a7627aa576bbd911c6f613d12cd552bcf59e884fea62e059071068bd9ae27ca05e064fbe1751cee648d1cc1f3d45575c03a5c3ba9be3c73c7d92ad0272b3da184432fa47c4a0bffcbf6df4a551a60629c0f984c5949f845aee0606d5a37b8f45ba9e7650bcb637a09418f49bfa1fc087f9a098c7e58bff9004412b57eac4159801f35eb3a7d1534b3f3321addb6fcbb085d2371387014f22dd870436d1c5467f89fd962bb4d9adc2511f9a13f78fe0fec97c4eb0d66d4640e9a23ffc5b360a5cd8a4716a7d1f0115dce065cca3b,z 0xbb5857f41b8743df8655f2e5aaa0eabf7ad48cbe659388fe61bf1823803339d6b45adc289f0103ca18d97b409b5899493e9bfed577fd9054f04105457b3d27d605185c9f0831d47a20053c99f0ba4d987de70fd0b3e8f4e0561ca1a85b93c88fa2d206383a5fe1b50c5876c55efac32367190c667a2233678cb468304fe54d95f520283bbea16376ee055abf673d382fe59eeaa2fcf5c70aa41153334431f4415d22246f99847385cb339ea4434f2eea2323eaa33cbe3231338528de4242eb61aa94d5ded86f89b2539c8c215f6668dbfc294d58e59825c4e99442330d31ed27aa94ae058c4d0811ae6f5d5549ef06c5d88a9168724e2ed6bdd6d5e6df8cd02f0a211e458004f1552015e43921db21fd02c6fafa0e53a98498a76a27c72d3903b8df979c4a4b,z 0x20280d4fcc14e6f4166e8704539bcaca23df3ce43dd535a5dc0a7e988d18e9084680f1a4c4b95a03571408455b783af7a1d16a31161dd1b43ee2608e9f5a0d04750038dd26bb36b94dc4dd1d72dd7af69f2b28bbaba3967d31a90f3bbc74971a3acade91d2e7e71daffa8cb182c97cc25a01d47861e99729f9b90bd82fcbfee50550ba9d8c16bb240bfbe5474079d6af09f0a133299b7607a27ce7e36a81b9f81ad406b28ab0549f52feb1f2ba90003dae9efa425256ef9c64b152907103a2a3,z 0x13e9ffd8df41440b29d4d8844ab56cbb8f841a32eb68af4f6c752e946d72eeb2ccf188f71dbb9c2b198da6a6435ce19c7e201320b4da40881d04c7d864630f98b97039c28ba000d791d6a6914dae6f6d8d42c6b002b1671d3392ca658a17c01e61044c341019c613ce085f23455b0a235e0659bb1928ab759c39b834495a9317e91cc311c8c0cfe62c2eae6b56bfdb7976f0bf551e268b557b516a48437689105520ea817fb8145f8aaacc28d516dbb9945e10355742b9cba5c1561fe4d74a03c15f9da4d80c08c0a77358e491b394a0a02a6ae1f1aeee0ba5b19a4d372bf31a05dc951b5064f6fba308b3a091b3461c468f6e359b104ba5a90a0508f9ce8db711a70e398ca60f0466fa4f935e9bfe99d17,z 0x4125c9368172fe79d1c6c2b99f9545fd4ebda3f6445344a88864c53ae92ed70dd349148063b17076a0506bbb284b8eb7009c8f8a0a71de57745a8e0a2a3707dc6e92094e9a186864e0976514cef0eecdf3b6778932cd979bf3dd6c395eea0e493a1316b2b86cd4d7c5510c91a13596d626d045987563f57bc3171f2b06c32993177b3e0d298b,z 0xdfdd867d55c9068088a028db9dba4271b983168af3135dc08998b8caee96874d87d168d4748598bc48f0ceffefd4477bb4b777d65ff2e5e496bbbe88c063d68de958eacf03a5cda5f7758cf3c1fe2645986dccb4b1b2d3f98f77eca198c6a3c54859431413a802d179c620b1201e37d476299467e289e19de4476e08fe63c24e252a0e4e4bd7561a059df4b16a3b4581d54e0d022a34578995e4e705a2cc0219ac21defba6a44bf72eb6d602bb371806b2de0d3ad5c88ffd81ccad25429598b51c0cd6c52b6c63848a8b39bb2cad6f49edb02e8073,z 0x62941f6613e278da9f2c1975c361305d14b3df162354d478068a08ff656d4da8f98f93d9c9f4ebfb3c982696fc0727c68cf3058fa4bf696504d13adfe353a0e3767379b53d9b130c81469c8b93d3d7054a51b17a192477fe52a347cdce289210bed55860f7f50f44cc4b09c6193f04936ae06fe33cf284cbf602782a88cdd3dc0026965e72d9f468b914950668c6a805341cd596d88c6ca4649a3d1580aaa23819e39150843f46ecb8891140d98c5f6e0ba0588c6b4b8d878db5ab4dc343bde6e56b7a229fbb482e2873,z 0x524801413393ffa5c759b05e0dfe2031ce9b6b8b2bbdd8c1a2f8bc6c33ef9aa1b59644d0bffeba96d67e591e9db387d6d31e8e329d48e59986849699b7efb943fe45a9c760012ba4de963c79c0daf80a78c02c78a0483a9377d1a2d4bb7ef8489408554655c8ea789debf5be668d8eb69ee45fb69af351a4c4598efe0d3db2d1a13d719c77750af6ec6aeddc5e9719c08e1cf5fb7609261e1d3b8ed8107617a216d1666b57b7716faaf72ff0670ba3eadfe8ddde4cedc39307b534f67c6b,z 0xec76accd26e5e88cad737f9e5304b91ccfc54251b638af4e80be49d89a470db49ad4afcb3a98a1394773e1efade7e624871f302b032683672f73766043e091b29c99e64b96a494b9c07300f4632cc3fbdb28cef6f2aef0a7b4ade273a61ebfb8ebc2e42423a524676836b9fc0842a2ea73a0d5f3f50b1218bbd4778c92c90f044d44671faf1216023265983bcd0cc7e38436f012962829b725640246c5a213,z 0x120da5bc2b8474d6075a9166ca4ec9ca6bb0e9ff95df6d3c9f0c1e90cd264c7e96c6dc798a7b9fc28eaadc902871b405c2cf32472e2a087ce24fae3a82fbf7727afc61613dcf59308c0eae22f5ab061d6186ff689971f2870eaed1a1e70db95af9be17f56483f0f68cd653ede2e889e18eb64d0bd5b5f7be7e80a8f26d44a4502f1026ae50b0c8a198689fb1adc85b015e021bee217c1e50a15835d98869afe2229c9d13f271d57420c09c51e2b8974ebc075014d11ea0820b6f9dc979bd83696b842b924ce191e6085ee481a92e3,z 0x77cf2724fadb43e87716362330434c45b887df7f5993f4b9b23973580e24e07ffb8f5db29e6ced383587b32882f7b165da9f31fac8fe47d0e544f8cd611cbbc9c1be7030df7b920ae1f49e8d9b07474ffc2d95845d517754e18b9113fa8cac9655820699eda93332102dfd28335c35fc4adb9cc9c218d2fbeec9543cf2e03b514900a625fa5cc17e28da64b33854954edb0729d590c61d2367a0edae309d01054c454be04b748113f4b044f63d474c647b56158b,z 0xed22e718e3ed05a26fe6c383c6a41ad0aa9c0630f706c73056ec0ea0bdefaed156a5ddee5e541f6d00153e9347bf7c720328b6ab3339d737c220d382ca4dc2dffd46f7974174f3109662d72bbdb5c3e9765331008baf3fa9edccb47287596cddbb23391cb0e328bc4ca8c7dfc5fd94d984b5366f73fa45c192a9fda3982d7e8b665fceb6e39a7598ed0166b63e634b59f627105bf2607ac87e6aaf8c442b6b89be3a73db4bfd93253e0ccac9c5a6479ed077e2c46fa7fa52d5573cf6262a55b43a02aada3e31175fc30704ed790e3f28d66528b,z 0x2f4716b4be51e0f436ccc4529e1706444358b7fef7ce4143ece2e7dda47185cec639d605117c25f24ff8b563979f5543e39117951e855edb1c427b3b942dee20acce0fde8b419dc6d8f04645233d5d40a7c94ae2459f00ca0477cf3d481da804fd1a3e18a8ba729adbb92104abd443e9412e66ddbeea3188b1532f8e8db1b63192d709f59194e7ef00f83634d7cc849e5ca14630556bb271afa2cf4ec5256c4c5372a23a180f2b07f0177616d22e1878c11fef002e3e4d36014630b1d4ced5a867df68f1b48a0ce9b4f089f287cf80a925b25e4997ff11a0fec28aa3f36dee2be47768b4f6fd845ab12f15577655d87852a9b146e097ee0fec38972b1d3f9f03a94abd27918b24456abe95576b77d7c53dc644a11abc0b9e9494f819a003b696bddc850b30cbe06891543996bc0022a98c5bcc5317,z 0x2649c03a0db626c7685a2a573be3898d507b675a21baea1e2857d7acd819858c0cfa5c2c492bcf92fdfa112a8b86f0919468a9be700cced7655a0ba180606a48903b27e6ef9ff361825437c54150e01e783c983348866f667de9d16ee9d32eaee3ad0db2df23bf4465b890d3466a6b78e73ef74c4b829bf076ca9cfa74fa73921a32b6b88a0a618250177767b676178d7221d950ec5ca7bfd38b873daf039afbb9ca6de794d8f762fcb9fb93e590b,z 0x539c8996686e8f93b4fc37c8910cdfad03ac94c85a7e108e73182b78f583c350b51cda7b4dd9d90af8ad2674b257937d0b76d96c28c07257e45b9a1334c2c7892518e4fa0ad969db18f8e770cd4aa622b2cfec06c0f4b7536fa3aaa0514e56dbaa70cd5ec3935b085bbd39fd16f359a3e144b191ac6f922444893328efde4c40c4cdd42861fb0f50fee2e26f0cb7c96411df300b2c29aec240d8b4b9bef7fba6371bc28c89700fd26847e5677b70dfb9ff47289ce378fad5919e8034c00af5fa4fe492dac4b055d1508ff69dd7b29c9ccd3f309cf2fd98815946b7b6b77274343d8fd494aec087669f85293f6c772d8f313826b7c30e25ebe03924f75636a124054d50463aaa0774ced7bd8f3b511a929f897313c550eacf5a68f924bbd3f757a912468427c15a3ecc1f5559890ea1b974e782bdba9a27,z 0x17a79c0a5bfba2b7dc6d93a85ffb64e16ab24a16ffd98f602de28b3069936e30f37a9850c658e43bbd1d2d120f9b8965bdabebe20ca5901c3ec80c570e90132d313b54f4c21098fa92eb6f32d5aa7c5be0583f6309d8735b39b1c868c34067bd37c812f6349bfc90b558dea09caf450a258d80588ef4da4f2192b79fbfaa6df04477d1bf69de0fc0de67fc0cc6e23b353210e49ce186ee2bd870c100c07362de188b,z 0x268461b5450fb6e3cb46197601a66dd2f14873a7e762fb4550022f0526b41a8e19fb02418d74bc69254ca7b8faf3949e7d3f21f6cdf076e21a33fa3009f2d0b3ba4b381185b435b111b5547165def68109f84c03421a78158e6e1affdd134bd48321927dd80815d1ee2da4a42b83e27658c4b830068ac5de14e12d12948a470fb5a4877e0696004de720ed02471d06dcb1655c2f3bdbc0d8c33e63ffa05c31ec932ec32142c06f13f36e1003b3b9dbbacd30862df50939c1edf8a67da2a1f7bf315e2cd1d5de5a313e7c64279b8202034f576b8fc860b,z 0xba58673601f0b201a51f1df52e7710e4132291417a3ee14fb3c2aea00e5256150b459c191e3e80321d12eba9dbc80352eec2d5c138a4056a1292a35f4d68aefd2acf421554221eea2a271fe327662e436985c59e51590b171d42ffc4d7332e593831c2a4c013caeb6fa146455500a39224eef3ec812cf713d1a16e7956e4bfb6aa2003fc101c35d564bd8979f733a0ad9ed88c112e35705e023d134280761e789ab2f359237f639dd6d337509de337133d3315b23dbe49fba2f697d1ef089ba5c1c9739cdb1a4bd3b7c289c8f7bb5b3a15e9a454f690c444ba955546dbaba01e0a4ea6c0b,z 0x167a99fb4f77aa1734100594595b55658326e6564297739f95027e591fed8abd14bd58bd6bf34ba1867ba8b6667a12a2cff1ddcabe2d4f2427016b3db6d8f346d38616e592620ea6b6514def2148ce4b47193f6dd983ac606bca17c53b577f6196f3536554d634c986456ffd738ce99d65a886a9ea91cd31bc1f77b06944fd7eba21daba42cb2b4d5e76bde67b46348a02122b17ef4e22927f114caf940e47f8e66eaa7b91fd3aab6f07ac414ff02910b,z 0x247299b34823d9a313e6e1a151c3d0829c0977b72cce3e46f5268d5e62357716c7c969df9ae8f86fcf13b905650e6893c12e1d71bb7c014f138a9f8c433c97fcae147c21c00024a6c27ed18aad7c64a2f9775d7e1da044c922bfa577a77038c97d89c7ad1785b1368e26f46b5b7028301ed11d20caede3e47c03352d6af85939bf1ac80e279073356abbdce3268eac6c2b178f0db4e47947b611d918176efe6046403151c83276fd4467865f08868302888288c405f51f609cd58fde6851cb6e12b6b78895fa03b92a16a371f2659ede20b,z 0x3e447410b36f1fb44b2aa9f81dc0f0048f342f1f8b8a98eb68ea6a4400222049a26c517b5482c14826ca967fd1007312e30e663d504598506520f88d526e5cf304382ab7964857e21ae26e3249a5e683e2c2178a4fc87af372c9932c229b01ea75f305c63970570dc024d922f2bb4424b418e21c7cd8786c46f02422a882d215ec0fef7e5ca73c0e0acf02bc3af6289b7f04ff949e491584c78644472693103c3db2046533efcd4b95ebb829351e3f5b77481d5675d58e2f0d1c1bcca9e43abbf480c347f85ddc2d142d40ff8b6af867a7888d874ddb63167993901eb9f3a6fb318e673177d81d92112ab3e8dea1e74f88d186c7b061e9db9daebf51afc00f4bcc71cfc4bc6b02d0c77c072c3b9c89de5829a368fab44f1a32ed08e33391546c4b678aeda331c2fca28071510813f2721437e0353f2147a61255947e3d058526ab764f1b1076ac6ecac248ba4153,z 0x114e2b1692d172490d6709223e85d41bdd3e867863918b813d3f4699b0335ba8165d08209e11c406c8ed318f62d6b0184e88b76dd9f7de3b51418dcf38106d98ee64aa12d156aa3234bbd2e22a0cc33ae59feba979da3faaebd086c6f14d6c1afbcdf0b6914dedcf3f984d50a67acb6c909e46171f18ece85b85ec346187bf71ff83a0ec670d1b0405a8e4a5df46885396f9b72783e6134ead8c29ac65ea79e9bfe75114b2efe8a4f1122a1e03759d374ed62d68f42472781156c6c071db41b8a735ec3ba300e5c336d131a644034dc4725474061e6d073daaa614dc1bb454ee269c8cb5c739617de82f53dee6bcb5f73034ff008302f121e5c813e7d30fd710bf682419574c0489bf5944403834b762d244279343a8b8b79e590be6a6cf0530ca3e51c65c19f95eb2de8f3ed0ef672e434b08b5c367a665df3b,z 0x6ce83e33dfb81c6ff0ed5b372ea27940b57ffb6899a064f31492d8da4bdfd08bfbcd6e709aa5fe7566f92321c6f3aab3ee37d896aa9f2f61c5333e632cb17062a941be92db30a777836e3c6fc23bd21709bf34f18c652b6e1d25185cc7e8ba3ad271dd987d702adbd3bc7c746fd210f319c4629d1cc6056bb4c7b3b36266f0be77a58650763728015cb2ef052ada5cc9c54d8c3f11e431c1f93962718071fa24a6870165d9539eb7e83c24eea4a2f6b255483020ce93178ad7e678ae80bae6d49301a981eae4e1fd897460507a47b1ed8efba41f9ae7051d676a3c43dd3427cd4a19ead634a1cb887ad39ecdc1b67d7e303e62dccc9c23ab470b1e0b3f380cdfffbef3d0e39a4e3d8a6f3ead12b09334b87191ce4fbb8805596122fc689048cdcca0b34fdfa67c30b,z 0x5bf550cbce0efd7f24f3d591a9c12d779ff1cb6efbf86c6f9aee7cb37010680422a5eb4226124bc16b765ff2dff9b40a7278e76ceb2caa74eb5002a33e272e89d0f74f644fb803b48db87dd2da9b069c8561b6f932f2a89910c7a4a00707c48a91947348f07eb54e9aad17b466b5adab6ce441eed2786f05fd5bcfbe7febff6778a58797d1c9e4e070e71ebcb0bb963194c848e02d5374badc9ba5556b6d27b00ce070eed1d113b95199e36ea527d5135bb9a29bebfa1467e93,z 0x27bc23523b0d0a3d060a2fa3c476f820aed227fd396e6098bb7fb73736d25c767c4d9f1ed1af3f1f98957fc6609d3fb8986adb775f43f9c9da2f164ce2fc5288878741d4a7625f9a042375bc0cd85289f27364a5ca47b645ef06a3ce7ad055456e1a8601dbb7ca8d82f7876bafc7d65c73880a62fddbbd15e8abc99c4d91908bb260eccda7008d3a195c6a0c945c2ed7a402b3b2f7bae4593d86f950b3de4c4d651a57a4347996dd5e0ccc230a0daecd6591434e55dedfd2b9d2bc55d9939e0cd84b1ff0fe6a01b42cda0b4dedcf55946fc6118742482cab8a1ce774685c0327a59cd8658ec344f6ba5975e905b2c3d6c09a1c03dc4ff5aa18d9ba370d895958acaa43f92fff0d22fe9601809bf3f1d36f2e250c67fca3ef5a4f2d05892418fcc8eca44cdf6d63f944efa2cef206462575d9080f63464a1abb2fda9dfa861025f9d4b6a6436bfd074431a2fb865c145129c950c8f86cbf405146f9565b16523b8004acfed6a8e84d4c607b4a3b8c437b3b378471f04b48b96fee514196fabefbf97ad4f748310e934c65c5de54475fd649dd1bcd513c3a795f94bb315bd05a15f219da039e25e3575b91bcf8d6699ca23e15cef6054cd22a09e5b,z 0xd97744b08d31400dafde27354bc982a9f614053b6f1ddc0c315bd4c4da76b38dbdee1765a18e70b2abaa0f79ce0a39418474416154ee1c4afda4c56d2bf9f9e4cea47abb31eb513de75f1e2cbb03f54014960d80deb5814f55e4396d3f35d5b3f6d422eb0f6edc0e1a11aa8c077b689b0c9fbb62f049e3480d79828bac744629c804fe1d99ac1c95817f2a87d6063010e1b30fb1f969a980d6f03a24c9245ff5871ced372c0579d8a03882db190e47eb77cf8a8430365fcea280b,z 0x60fe1f363a30beefffeb0803a61f6e42e21e88ba8c4069a53310d0a29ca7f7b837d955663c6cc3f1e39eefef5ebe3c1bc903a206ec8608d0797412363aac26ca665ab3079336427916b84f5970d8dbf70208fdf4f370668328ac4fee7c9c881467ab4c9ce8a44f682906d3e4abb1e17c5c7a8396eed4cd41f74de9d9d4dee8e631ded3533270090a018fdefcc0db2e2898f833540b7bc67d1b3ba90ae4dec7668a4b33452b880b912eb138922bf8b,z 0xa0b47a9f6cd496a973c962c347f34176233dac775afc92a80778a5a5432c4ae3b54585565bec92af7275533480d0159d4345fb7cb540b0d31f460e51ef695f32e3debb53d7366e99ca8a392569473e72ef0fb14e9a8d2f072c01755d85872cfc280b25580dc7e3831f01f1756821be490caf42a31ce5cf12494cbfa008a2d9fbe7dd27edce388abbad811eaf0a3c77501deaea902fcacf236030703088b646c5206d38c8a08e2d1a6229cf42b215a789511fefef5ac1fb3a1a534bbe4c656ec360000c0bd4c816ba36673d9096c78076523c32dc7769fab00814e0977667ea92878c031a72b863e6fb3d7829f230d427c3a5fcd945abf942b4a920b292458fdf40da8f644e4da062efe93c936a28e106658dd3c949b82a14e5b7af3e65fa3118be7c47d6150825c0092e24449627e82832367996624c436caad7124879f060ebdea538f4af018e572e08287671dccfbd6a82e90c98dd46927,z 0x232a847192ff3d9ea045ff831230e5161446d4c025c6ef762b5ba37d86c8fea0ca6e316bf9e9804fa54c65dc79ea9e98183ee62b8897b5801bf0a596d0504623d30760c1f3cb37c3ba1005d545cddd9f1304fb3638d154b5f568c7ee6b495bc28f2c2f6ca6b79c9213b121d5ed15492631936707f68e6a49b459b7651f5248e5dad635388e55661565d679e00e65f232943b32289f708cfff093,(1,[0x403d668c08e369697e446e59f6d8cc0e8453c71c510040528b892220695785f30a6e3d38ed05740cb66eb67f75bf32e414e521a131ca8c1e94815c1a5391b6936e1cf42e84ea6c5814b61539c9478958e81cce7a86f3e7d5cc374a6753b0bebdd157354a60f834a6e8fa4302aaa9540b2ed5479b46acf5213ed2cfc85428ee72ead7ced015bebdad5ec0ede9806a9269f471c0bb2ba7b5938b9904ea7a6ac4882c3df761165010e747f94001b21dac2501a11aeb7c2153cdd63fc9347ffabdeb71c5cb9e01519d2fd45abaef5a6fb29db2ccee13e5a7f120d0a723f3d635dd57774886c754bfd6f7b7cc1a0915e6d5b5d94ad7dc1381d3f122aee14d4cd4b1e8008cb7d37a0e0a2ea37879a246ce0f314b3904b786423dbf958ba6559c233d3eeb82ec8373a4fd0a1d2139f74c7385d97af7882f3815385828fe1c38c63dfc65248d6691380f3e6f5ed9b0b6f8baae72464c8936e2e86392fe8c153a1d94428021425fc02aa9bb9a7285779edf2c201e172270ab2b2a6d5a055af3698508284a711081368e2a339f5469874e96d8b1ba520e7509cdfb8e34956ad50202da7644484865c62c68b8a95224b416901835d1a2fdf68a49490fabda8eccdef2f520429ed4b63b5754cba10c1f65c40ffcb7fca27429ea82c55277ef2b968ffc457ee9aa0b546fbec6a19222a6dbdf9523fba55b525481a938723d930036ad40db8f236a4bc19d587cc3f8f713accf7f3937861f829d7b33b4d70f73ea979450b52ccab0ef148f14ec6e77c7d96ca7a5160bb478c73214199ae2375316111f8f4166cc2a115915ea8da0e150eeb98bed8880bf6434c4c78fe8a3e027,0xafb625794ff65a7143d966a7bad59dfe88afa1a725ed804b87526e6720fc5caeb2ed8f66c4a3b4582a6454d8573199e33aef695ee0432e67579da41ffabd12d4a9be0ebf2f0b9b733a5cc1b5fe29d0c8be5c0d697d313ad]),z 0x1ccecf52eb939ea77949d08c08642dfad9c106fed2e6398b8a9b9f2badf409267587e6db1636e591d8615bf22d3358d5939c8894e4c5f8aa49fd09b7264051843e154bdb4325a9352d515e41be2b33d3aaf23991873819df0d45b70b1d1911d6f4087b88df93c199a96e8aa338eb6c587e26aa7811f6eba5c322b8bf7cc993ea4b5c7a90dbb9b5afa2c465b1411235fd2efa2a82d4a6f30a8fe572329caaa485722abe716ff827816dc8b33fadd782726f2c2f764d4dec958ae3fcf0a86249677c7447b33a0db4c35d880d533082f58583fb997bda2816665b9c233bf22d84792bb91ffe482fc94e9fdeb5fb12bc33f41aa3289140f0afd88620b3f3e6e6ba0b43,z 0x4cdf7309c46a3ce83b234aa21f44a54739197463a4b3b047b90c74b4ce97c5d2ba41cb6fe1507631bed79681c5411fd2a77e963ce2e28d135c37282748bb91f287a9874d59da76c60b394b9748e00b08f712635adb182a41a4c15f26aa096a0c266a0a5d1cec92483cbf25092d2712c511a3b043bf6059f239c5eb6fafb961ef62feea26399304fd150880f98e6311da46e5ef670ea548e4f344ed3038224aaf0b7a524e5445a3d4bc18ad79e53b3e41221dc4c69ad2eedc95d3ca7e1f1f4cbc95d16d7d1e057c746a958c9de624f1590230706e09f1b96049058221f0dd218c58bdd5288a1b778495919d81455aa3c7288fc5a9db96963d3f306f7bd038fa593b2742f519149795457a1b7d5aaf6bc006f187f58e2fb09bc4e350e2f9ba753,z 0x560cf87b2974e940a1f63bc90388a989f5f0919bd7d7f5edc90f30eafcdbb92774a10b3ccb7589325d3e88de62bca80fad7cafe25b2c0dc8941d2f9636217c2564eefe6dfe5a275879d959468abfbc1b323116cb4be11b9c41009689b39b446043717128f834c394d0abdebf04d4ef83fd338563874b7c11a4fe8cd9fd73b31c152487110a3bc3a63ba5a562ff55c7f0712f2f8c2410d130888d324bb433423164d7e1afd45f699d61e3f936472d8dd4f509e91f702f27a72a693aeffc541c60bc3,z 0x690ce963d47831c09f27f2a7c2bb9615db293c69d0e1c4ab54c2d16e0bcedadb51dd9ac7c7fd82dc7a7525cb125b6483449aaf4154e088e267f0522e08a9647d24847246c42f734eeabc281cf0b4a5e3698e3d06eded36ae47265274e87facdcf64c53c8b6b27d5faa49296a9c2067b513815bab9af3880aea25636e19eb2556c9d784732b4ed4ead269a6ba0b43,z 0x3c1bbfc7195fff36b9adb7dba00c65cbbfc586d231044a1e94f903f7367119c36edab2e3fb30add941a31e9217f0f8ad45c0ccb4c6edfb3df66a3de1210dd6ff145bb12468c3453f06c6ffb5cd81a78fbcfd0b12bf7346e0506c07b8010bc773a0896077405aa6c38804c09447da8df694466318d087eda09a533516eb6ceca1f6b462b6934325bf8891d5286d3a671fd6d24892fd912dd788b,z 0x208dd73bfcbf35d9f56820e5a8df3291467e3b3210d4c40a592cbbabd2f05ced594ac8c84cb2de8b4ddb7e3728605c3e59f470c6d92e0a4105a4f7a17fb66e526af592dc76fc68310f3e50d14e728136dfae37986a2c550bd268fd8df38f5d0983ca5cb972925651ca0ae1a40800fefb8fabbc9fe4763f86ca8a5d030248d8d2d1ce3f3eed1b715defd6bc1aee6608f231b6edffa48ffcc854d4964cc5b5960695e59b75fccc41e4be7e9c1299c66d04c7dc534f6f341ffbc5872480b,z 0x1f851800f101f396e2dfcad70b36e1d766a3c1fedd55103889b680f4b8b6caeade0d66e9de806ff120397ff79167be590c872fd0fa5b0f12425d6f4a7bf86ac8aed02efe4010f6e5a3aefa2ad9f9861c161a0ef13e4bd54394253ab7cc4162d8dceaff279d366abf995121ec7db51c892088a94ee8fa4a05d3bf2502125ad37057f0b9f6a30da13fd7e4c4d95ebed40717c2df3c44a48bd00e95ca86ab3ab8b9d5a04ec39678746500c5a07c5a5112b88d8a0eaa6781cf20555cd9f73f43ad43f8dd52403b0b,z 0x921678407b767be9f402c6fabf8223f54d33a1ce8257a744acee4a3827983836922569fd3282c8757a4c46203c5e3def884639aa00e424ee00e4a56010fff065af3edb05532b6a2f997f245428acdcdd2b3b2daa43f3265d772d89a8c5e65c52836c20766fd56ca9e6ce250ee84a29e4894c20508f72bca49fbe1bba61703f738d23b97d8b05dc45900f579d65d892bd0d67f3136709fdd7f4fa1c3fad181992991d523cd74641d8e2f664655f69f08e4211dc71bb351eaac0afa06d96208c9d163d23b23b7feca2e3090d9c8090e046249564300cf7b37ea9636c40829653e4d8a0ec9ac132e287e0b44b02a9f337557f1ec7d9270bd24233f1c2c1c6a8e4cc24c26fb6e36d69013130e70ccb015625113d9cd27d63dd100511f969bbd9df3e0b68cf02b4836e043e05d880a70dffbb8505a04705acaea0f0759af6cf735ce29cc2ab40b7a38e8936444e008da9e5ccffa1e4c7a3bbb39c5fa106e38f1426355818887b6b0929d80795c208ec7c8fb431a9f636302a96dcbcbfe9fb82ae40e625c473aef76dc09351ea0d978a6661cc899c96a7d578bb155bbaa711c330415414349bd18d40b09c779d5b4f73f37a5ba06b765e8c7ad46b1324649b5ce69c2c4cf092ca0427af278e1201974debb1d4b5fd88d8e49e7893423fd0afb9b06ff2cff609b76e693738f48d4475ed78d6b2240f53e8d578e7b007170beeba8b38c162a66f83afeb3a1d45d59dfe72773ce958f51590bdfe3a2fe6a95232afb9e0667e0c3ca69b303120a553a2031aca13bd96fec3c87e66291dd5539b7f609563417ae23a996b14413b10ce2f438318b66c1c7c80c4334f4e84e34bd3ade69b3db6356a04f8ca65d1ef396441939b9208d4bc3cd9d313b3109dcdabb0b,z 0x68e0aef07901ce90a35fe3de9acccfe48ef9ecb00431b753ec5b4a5d32a8d56c2d673fca4692ba1db616ab697911292d6dc4a1d3cbd8378bf5323416ffaa0446298a8f00b5097703da2d4c321a0dbe14f49d5086fbf7fac84ed8f57b58fb0764dab145d00b6e3c43f8d4b87832fc70c46d38f3f0f22699062d2fb819491cf5719af17e21e969520087d77e19f03a7cdbb8a4ac73b7c6f9ae3e91281585944b78c65873dfcb40494be848255dde8dac48cbb88fe498e98752d016464ce9b5d6ce8359366d05234d0a208cfabe71463bce6469e269671b3672a66522c77e1dc74506db1c83743471c72500de94384196d74b1a36866bbe4ca05f88b,z 0x4d16d58c16e27f1c280de05be4df042f378cfc86b140f6f9ffcd9db6566ce46a3e1242a4664c409712fe6adacb54f940e5139478933452aa180f96f918440cefc11aca751155b455e50eea2a3c94ac829e067bdfe087962ee928e00020ff2d516ab921a92050abe38fef4f1a76fd9dd2b313e535ac792b772676c46573d17fbf9fb08239ba3363b740934cf29cccfb1383be223f98cbff23f3a432e195de3a44b3dd8f23d71b7e959373cb816e8e8fcc7d4cdc08d222f0a49ac48301e543cc59a78fc1c0adfa07c4eeaec9c28851a0a9ad7ab40a7489641280e9d84061a707b8605749e643f7d0f5083f2be76d54055faf2c610829fa17d677a71f47ab318aed4cef6fdfafd0152e344b85aa16003d27776ae67868bf130fd6a6616ff3ef48f395054d3ba1ebb6e7585dc2b93365e76b93b799e2adab296d14be6edb069485fa3aa5fb4eee17f2105fa9a5d44914b23f79f718f978f75e05f7af91f9967ca915132bf0b3db01c6d6fa8e7dbc696e8968560a3b87b0e2052af4c2f2f7c42b00d073bd54c2d519bbc8d1215ce1cc3d081df1d36dde0675645af3b539e2df122c853b4c57104e6ac1bac5bd543173551bc5ebf29bcf4af3a8b0fd32ef633c4521b7cc8ceb8e6f6177a3693845519808e6b5e12ed53381ec796b1b8f42ad5a0e3e0db692cfd66d81bdbba3abc21072a5c703c1473f1ae1f78ae4c7ddd4a52b88c8e7005dbc4af9476fa102ab7c02500101b10bbe1f8cc00b302a06349355e1855cd41e84b7941eb9117,z 0xbfccc75beade40cdbd43fe3724827002ba3dae3df005804c8b8db59b0d105dfee16e9027a44d27f9f9474f37106c4195a37e60c7f73f3edad6f746ee7691fd5abb69ff44db383ff7ed9b6d17559119fc9b4b469c522a002661370e09cf44c28f1f4ad37664e6c5add8e692c0e23460c920e52b24e570bb0906ea5d45bd0cefe78470cbac0bed4f15d19be44ba9c5cddc0d5ebaa23022af9b73c943f108d66a6507334276a5e2400ebd671b49f65ed30f8055c3c699793561496efccc51cb034f93a51abe6389198e2c96de7872a215234d38c4eab180c575a394b8c1140631ddc077ca3ad4d9217d84e981f562a65518d0ca189b71130dae21ad6652cb1be35868da50d0deeb5317b1cd219e23da7b724312e7b169800cbe2c38b73f74cd0c17907d197783d64d1dfba62e1a7fcd77071e42c2ba6c02a63f23da9d936ebcce6b85614680a5c264a15c9ad41884f984857a1905dbe87d433ab6611fade1603a338da4022bffe13d699bfbd2ed8d1243b3596b265fb885f380610b55de0d0a0a5521d88094a4bc4eabb0f971c9627f5ff453229ec2f6131e8d56289b9b8027310a8313bef3467ce54d7089c45043c11820d0c3a0127fb6c7d5e2c8b24241f8654eafe649d29b2baf37a9f7c2b66fb0c54e24222df3ed20099d5360708b6345e685e7938a60caf8ec70f7e18c2102fa1f40fa5fe451d146986bf32861a8ba97786b388b08151e9364cdcaeca1e2c23db157e58957b44cdfbe64798db170728b,z 0x297cd1652ec2b7b03881b95ab46d19d75b42f58ec2c0fb7826ddb1eff9e2da70f5ab6f289387dc825974469397e0a546c264d561dd52fbf32b664372dc019e6fd030c9317ba0670629dcf9759a56e4fbd3384ac6d05136005704b12f9cea364fd50391adc10319baf43278132fd243a29efd143e556e026a9b5be063acc1834b5563fec72760bfae16d3158de4e1971088b73406e07f88e6fb96ac763b51b57b6c760864acfecad8ee3098dfdf0c5a2b1545dc135071ebea8b155c5d3024c7e33e7b499c5d0be72f265ac4ef90c46d07db3ec5a6f962deb9ca60c308f5c7d9cec6c7cd5753f94d6adff4d858bd48b31505ec1489959d446d812e26c28cd55823613760c99690edb15578a7bea62dfba0d4b1bdc35c43b8d836f97309100fbcbbd1f701cff77bb7249c19b1ab,z 0x53c0887350755b353a7459f1ccbad81a1864c69620f93bdab8925bba42d7b71d6148ec3440bf29d18fe0f7112e3502a9708ef0c268aac847a00bb849fdbcf4f833a30e3c8a9fc444e5a495b22cae8fb3116711c224a2f05e86978a951a9a5de91327ff2a8ae101991f405238e3ad6b3205bb86b3bd992b5970d3d0542dba570691c0991a79133435557559999df885b370fec8c323cb4f38652975379de420de7ef8603bf2e0e81d00d34c4f2f5a6d478db0403ff2750b,z 0x5265c40c8145f77c052d20b6eaf985b2db8d51369667883e35683abe3d8252e5fef94e06237365f2cbdfecd2c91089ec8a3fbfa0b07d5664f38932e579d4c2294ff63856ce8b472c2ed034f3a01c3ca523b37ccb5b6e8a225350fd3a53a9f9a3096304db113acac3f62a8de1f5da2039d2031550b9a2d5a3bac8d152e8c9f2f09e181dbf1ae51148a59c216ce590d02d5a48a232ec040b,z 0x2bd5c754053e3dd1bd898f3d635be9392ac85f4e43b6f995c5dc2a2b961e9cf1a2728277964d239823d11722d1fae4096075ec212a1dc17fe4654575734aca15a3d6a1161847abd86fce9f82892ce7dd562262807e164aaa785cb9755326337b9647712de3b2ca538a37864c313334a59efa6d04723a7a31796645b421263b1a1edab41b04dd1ca75afc4865cc0a16cb5d0f34bd1012f7adc03f6af0cdc8171dd4edd92056c81033be816badf06b9e21cd4fae8b9d9c1366715dfb19fff,z 0x86fde9d36631489266146f1db8ace36876c3007f0d4ee748a9015719a378127b959a274c6fd9b9b836e30d2bf6e98a8843ff21e2b1402ecf9db9a0b11b129b258a8a02495dec1e5c5ea31379dcc8ed4c585b03e632a46f7c0e77b41f880163971fbafad50c903477a8d162a8912ed3ce3688d9edd442d285c26981e453ada6cce4c6dd0cd19eadbd5a4d7884f0de577475d5c912149b16b230b,z 0xa5312ba66c023eb90f4d26e2f30fa97acb0b44b7cc494ab4669b3c2092508bf4a2261b0beddeab5caf56f6345ef2497fb33a491d9dd5b3c972a32635fb723c481228208fedfb7d40cc3c43f2236562294772d998779e05e1a2cd763ccac6cb33879756f731e6eb8912921020d5fcf8823be8e1679180c75f8ba07dd50abf9d2b787c0fa4996c7cc8fc2395499a6e5af0bcfe3ae38440d2ee395ecbe4da61732a0b110fa5df60b68efe8b19d055a540a51fccc8f1cbc5077c3123f513d250416066310f54d677cbba617babfcfa44a3a0b,z 0x28c9e74f2dfa79a43a1da35c30d3c193bcc877642a0ecdd9d54b54ccc7bc2867defe44fa3dca046705d78918454d3681d42e13125378a0204d36e317a04ba691d669a24de9eec8c029e6cd04e6faf9ea045cfa7571c1d49a49a188fc7995b9f06a46b110199ed6f14dffa294e27dace5ef2320832621bba499b47490af9ca6495fca0e2aaf3a12ae5da6ddd52e36d11d5fd9118cae0282199b7c9a55e45b137d9336ec1c99bb220b,z 0x4006d37b0110ce80262ff3029a7b91560188e36a6dabf8c7a504e183b4e5faebd6385923738fbe44c437ec701366393e90f83b5df94fe61fea1538bd5f4d2efa0d010bab19aff1d07eddaef02aaaf77d9eacd0c52adff66cf7f6e106a009f073521bdcbd21b356ec764b4589d7ef4fe6c86430b57ec77019f6e16549eb5559d6837bc608830d30389bba921752a4e401df346eaf06c0acb30526f394d2cf1a0ee390176bb55bf8ed7825dbb8ed2773b,z 0x7b1598f53703375aeac508def1548e26e30688633743e252a65fb0e65b1f1c1f195d6e41394cbd2a7ece79d0f2d9db033e1088b2c4b099838e06284483dd34f44129363808b29ec3b3de60b981ffb31c880d6d098309d081d55a2769274394667e94a5a54e21762cef85348f057bc6b99f30e93b2649459509907d38d3771297caa8c8a016f6c90391060806348e045b1b9ac3c6c211565c8f027b89bda97cf255c7aa83bf2fea21c98ceb30b78c682e7dd86f52d928e9e15f9edd1a8733f8a619338e80121f58e237d8b,z 0xf9abb1f1236610bf38b6508af6fd944b66b916d6f00fd307244647dc94194f651412367aa07f8bf8149b1144b11cece031650835595e895d670e630c306a0d3f1d74e1c1ffea31d28765d48ac0f199b92e3919c08b412ae0eb4d178f393800a7799255fd26473c85001b1208068ed7160cb84e0e7a3bd06295f56b0e025fe7a17ba1bd2536ddd04eb8ab3ddb3fa42a0e3a6c2dda5aa2f2c24b1d4844d46262bf8a9c8dee0bc37726bbe917e5c07c440122aec2959e357e45128b854b38a927523bc6f84cc3345d470b01cdb08e1111aed75f738ef0fa3ae7bc6d9a35136adf7c359746be4acb,z 0x1c12cde6bcf40ecd763e2025018e8f3238bb426ad050b3123d849799b519e3876e9bb77c8bd41fa24583e58b595e5de396b05bfb02c97e0ad896cc3c6c3ae129914d55f2340300990fd8cf2c8228148a25ce3b686e151dc11325241bb41f371509801024af63847cbd503fbb32dfc3a3cdcb3919321284967e6ac3609aeb03978c7813cb137ff98671d15595a2854b1a9d48431370f948c985b5f0f48f573909800a1b96bbd030b00e0b68f5244f138335139ff747f6f283d910e49c592d3a0caf486cefbce60b74558e2cf18745bae7e0654b74bc1e899a4b8a42413f39fd6356a81afd24e66d2e3bbbc868aa525a831c14ffe63c02646cdda2c175f262f4c1a722119dce38d40a45e3f66e610d25dfc0ac8df4329409398f28f9c300238f8b,z 0x19bfd03089327f8253d8987bebc7f7aff37c10cd0e0e1b588b1e59fe3b4da89aec570610a708e9fc16d3f9fba8593a75d52990ab348e4586b1cb50063a9e7a21ea8a257eb1ac24a4c1d9d219d5827cf2777ca21697a78f6e19d8ce37f6b83ee7ecc9a13c8c50ef53df3167b6d9afe6f80ecf68fe94ccd7da46f8a81284ee97158b16a90ba8678ddf36c56fb2d0360e412b2b1f05cd2e54dc6247c22c1968d3265ae6e4f6bae01b864219975fdca1395599487b8fb8a59ab289aa16e5e0aa7413afb87ca2ee1931b07349ec4fbc43b6e2d00fc6d22090b0d9bde60b,z 0x1bf60f7516c17d770852f5b4946c1c5bfd1f85b036b4cc63d797cd40e28a49799b57acf1f1add2235eb63895d1ab0111e6ad3ec9c4312ac768d61d95479bbfa513ed0f28172a4acc8063dcd915dd9838a232ca86aa3a0e0b50e3ae960d933c016d888487d179ba60bf1cf8816693a63374d1ff558ccb1dcf2a045429027cc00aeb953fa1936331a8c1b257a97f0822592250dcb4493dece06271ef6b0d71331ae960532544b,z 0x3a1c5cbac65c459b42171e294bea3b07e6716cbd2e416c89e5b69b0a3e38c3426870bc958c295002e841a851e77f4109bf513ca94fa06a624187a3fbf6dd50d6980fe5071b6d5b6ce84384bcd8ab55d05edc17d282e1162b15e0b9cd59aa6b3278b92513a77d77027ebe39367503f462768f09046bee18ca0599be7bbe7cf2bc3fa5da96e72015ca7fb6d60e07c7923c084e281fc6e12acb67ce8b2b05f8b,z 0xb8ae00e30a0b9b76a5fa1f01efe9d318c675a7b80f387f1570c976b44c19d66f6560a12282a003e09b7a5801bc830dc01b4698c013016cf64856f7838959973a4af26751a08f34136d837a2f17613211826e455f8d106432b08af0f48bbba6b331b82c928d931eb2bb3b31e00765197ab8bc0dfeb08df75bf8fbc8a94fb2f74acc0c78ee55ecab3f555c86191ba57cb,z 0x17899144850959905691102785379ff828d9c17bfe89bc9082208d77e1ed2d1bc96b50ae1c323e1ecdb2e1b834ae66d79f3a45efff6e50169c4741f82e0d6e0e16bd705947d89633ac58eedff8f7616dd7d43dd1d1a9f381c811da68dfd80c9975b0e7fe5ed8c333,z 0x3e3efcd1117156d968011391a3c972f58bbdd8cd529eb916a0f455899350b7a50257c43aed482d88088501cec863bd690ed8a475d01de49c47680f9ad8f8134fe3ea6856c4479dca8d136a2e672b319183f72f02fe660a4ea57ed54503ada33f653ad9ff41f837e0b79305567002ce7f09b6076ca414ca3d613d05a5887a915e8da8a79bf3e4d519c6181a963f81ef003dd75960fab946f78b,z 0x3222faa58c57d9bfdc63b5d4f5af5f6179c2cd340436cab4967955d5e8cee798aef3caa64f781ee6fb3883c90cb2d7ef26c858e1b89c05fd4d0343f32ac756e5b7b88c085199f00cc68359f826f2a9980c2c5f24a8f03ec8d2733cb246eb719a046a231386e2883bc3b3d97929964a114072a6f912e39200488f9c4a797b2cf5eb1d0b,z 0x7c1fcd186cbef5acefe81821fbc9cf865708ea7bda3193c82904a809fad6f33a472a7710a2c584593a42d49ee0e17a240785f368dbd6cd30870c7066bbb47e1b4c79a9fe1850f55d6016f77ae8551b73f2bdcfe7c98d93f6cf79f9ee8760c1324113fc2aba21537e67f6dce15633eaab8e1926a9a9f3561a4bb25b975bcb7628b808d1075111220cc1551675de7d80b115695c3b61053477dc920e7d6b45b80db128c9fa2b74b77ec39991dc53694d85b8736b401e1e78702c1ae7fd20bf2c8abd520750c6ae9828940df6129c9a03900370e2cf7f02675c8b,z 0x528a567324b5c17bbec9ad88afea9c20924c7649ebe53cd96b7c266bc6ecd81bb01bea4fb04c7f2931e248e4e1f1fa0132e2a92da435a7285c83c53f6264ce4e0ddc404c535584d7aa131951314133eb97e26368d3a47bdc927be4ab3e20d063d8f5c1983a5bc37e4dbfc698f45ac4844296862bb5ef854aa92b427fbbb97a31469f9e4ed3387789078ed1a7df239f22df7fc584779808554533cc03f950b82eb5142c1efb5f29d158ea72fe8308193345b62f9bc7ae51019dedf85d396904ede2a4fd4fb3e9c5e5b9429eb645dc122113b5efc50ada9ee72e0542cfbbdb7e13da67170cf4cfc3fff24004ee3db32635c1aeb0237103300653e033c20103043e64cc94d040d39b186a54554a1e6b52853,z 0x279694b46171a66a754727847198b3f89f91bf30bb9fa9df1c8cc5184373ed7a434e6211f2a3c6b8fc5c1f211d15947b68e6cc75ac48a55c7abc923981cb6223da938eda723bbe7a3fe5b0af9f667e2a04145416b09ab47eb11045364961a92221c975cbfc5a1c3dd254dbf18ec6f3621ea980b,z 0x71c064d9e5c2134bf747cbe61fe1cec6220e17b250547e28304be314b857013a9559176a34ce1d3fc7db943d9cab5be01061312f0a10d2fd1cac7f40f6950fe7598ca591e3f75277e98dbe3a66d9a82d6843967fc43b68cbda61323525a15216bca3ac1defa3219202216ce5bad3b8a8ff33123e106f337474adc7ce905a5ffb2f54065d16da56a2f0c6458f2716d6a809bce0280c55985be033e6ff9d941fa8778f91a0940cd7a9d875f1cf3e7785c90fff1dfc0b,z 0xea877a80255301b040b76b357cc7e7ec555dbeab0432492b9477b565b624208361f57a03eb9604ca9bd325f5be7a5f0d2fb38976f38065b10673a7baa51e028920b99ee23abeb2f9e1009f1dea830e132770e8cdc73af37d35ba6e53d9aaf018bee585a2fabbcc4d120ff0eacba0341472590a2ca789b2948a65d8ceb2725e18348456abf833cc108eeed95ec0b8b0c7717d0cb1d26c214fb466d1c30a24d49e47cb030aacfd445a3961630087548e66bb95d47d206090ea60baae28b4769543c803d61ca11b218c5586f267873ec7dfede565dd328a1472aa5e48b0b248ee1d4835024dd0260090cd071c566a993199abd4dc8fac50c181e8cf905390c262476f8715af39539120668533429692fb2090cd479f92f523d2fa00518fad816280df3fdc08079fafbc1d7445865c93a9d99a4ccbe2297d3047d8bb349f3064e01dafb98e7b369bdf2bb4d66e4b817329295260469220754e2553d7159386b2d6b544c276a3a54fa959d0f358649400ee691f6cc6c490eb670920fd1633784f40b380cdbd77bce9c34d8bd3b41a77bd34871d654e97f57972b15b688a2d48f70156467e2c537ea17b5b6b1debe310b,z 0x10a3f7cf0715b4b895c84c86771392c33a9fc1b9dfc3f667599f2518d21b1f5f1e75db156c77ac1cb4c9b4654c498f09423caee350956a857d82680b8279888b90a8d2bf43666f54231ac641053879a3b4b90bdc32a1f65280064951442484dee9c8e070a99ef4d0b04749f441a9b91de45e2753df22d0a67a8c3d3349304a4725718004ee21b5a12626939418999c71be337ac685b8066d1618083e8a10b74232f41d51439ec97f096740ef08a571eb40f01a7e1c42cfa9095865dc9b4fb17316922ef104e5dd4150d4f07e09f6a5c54b72d4e56648b0367506c898b055448ad6971fe9f34ab9eb593536d15a04da1cd560b9d2b067eb03fa6f7e804cd5e814e199f029470ba1043,z 0x532cf7663d513909c4416f5eefe21845a4a03e4994d326314cd220d11056fd83a3ac55e14046fd3f5c22c1ad02cb6cf84ad1041f08beb9a55093d2ce49dd2061997b6d95954b3a752b932d47da4f8224b950ac3ae57e7f7cb4bf25a1bc03e52e872b28afbbf7713146f69812aa6dd7e35392f784bc23d6e80c3e5d759898f5a23e2d2a7aff0eeff347b11dd189bb4246702fbfae050a0b0b4fd83eead5ebea170a12cae0319c4abf9e3f0649adf95c42b8805e56b20a1c433f505d718dc077038c5bdbcb039870c71290b,z 0x4a901d5c919cf8be2af806b88d0c748359abff8ee41da9564c12ec51f0d53a2e763ecfb38a563e808abd97ee86dfaed7b297c158c25f2d96ba650594defc1d5a660711da467804c7b96fa5a2e163f3ccb77e0b9b30d4909f0c221a7a758bc249afedcaf155b58d7cca16f8cba30eca18ae9effa7fc4e206d94eaa7dc52967b369ff6362a427257fc2e1aeed1a687710d27b7ad4ecd9b1209820b,z 0x1ce9156f703fac7e22ebd371eea3ba91d12abeb0936d13d599c3fbe20e73d11096799e61b8a6d938dd75effc3bdd5ef1f7705db49088925ca44bda264f3d3f0bf1f1fd18659572b1ff57622a1fbdb8890abd303b31757171ef77d08b6059cc1c65c15a85e2df62936b9d85e2b46572b50f2939be631bc6784ca4db5d1da7d0cb2d88e53ef12c850c4522aa3f8d6d539e41e179223daeea3f766643cf8e1e1529a6b257c2a2b6b8becac904a0f59783090b,z 0x1ec1d4a09b2dcafdffa415d8c36b241f6d5982a409e4b5059c705df8d349a5e127583f26440d7dfbd236827e86ea685a9cf4cf6307e9c8d330c3e66e3389dce9ee699b8e824c64dcb60435712290b3cba95dff94d9b78a822b2862818a3d272aa15a49868a9ea8f6fecbb198517dc26e051bc8c028d784e37879f3ed4a6b1f502c8da3a7270a71bed0587fd96d92557667c66ea3d7226a7301aeec6fecc75526e63693f4692e82fcecd2a7c26f37740ce65c74ccc3f99a72b26bbf4eb15aa8aa0bff1712a0b,z 0x36807390afacfabe4bbf1cec983c3eb2783a36594f7f20485784854ee11174ad4935961b921e106f4b8f4a75f762a2da4c29c85e84527b8fd133a7b78675af0fcea9725f129c7b0ebf4f3c5edba488a153c664eaa74f8c64d64631ad24ed1a9a9f5e7f497dc3ac3555b4a4fcbf72e0b16ff390b9098a302293da48ba7e44c9e72b32a5ca6d3fe532b1fe87f1bf8c6c215df949f955a33a75c5f7b03e24bfae3fb3b96583f39e58255ada485fdbe90b,z 0x2770a848dd66a1619b3deaa48e094b967bc28c464f678144b57391005b23d88ae3f877b9824206163f96b76685a1b74306c058e05f4ede9510bb613253fd9b0ba1102ca7017a365403d0041b116784be67223d5eda6b8dbf2c149d1af40cefdd5411136616ff8214cb9268ad089636a0e6cbd3fd614b13be9126e6b19ad4db238aa33bcc86a9194ac877c289fd6b844f7af198706af03be226fe48c3bcb60cc999ab5b781aee06ba6194cd75ba30721d10edafe7436ca76797013,z 0xd76028d1d68af5371e28ab34eff31ecad812cdf99b17ed88b5ae8e2af8338e48df6b9ac8cb1dad01355b533c76201da91696ed1f1d654c73a6b9855223442d7dc0d181ae536473e03ccd411bfdffcaee3ca2de9847cbdac3ef19b627c55bd5581fe60407696824724025c0148ebafe57ea4421b5daa8d718a76a818e392ac46621d283f653dc58a95756c66f878877e1ead0dba06cb1876d088a31dabcdcc09e3712ccf8c8d652e6e9dacbe5ccb834f19273258c62286290fba9283104b0aede13,z 0x3a99d9c25198b40f61704536ad0865480bb62ed733f752bf453108f467127240e69d7a94132d702bec5f377a5d6a46b89fefcc107b72b464816f7666511e32d5858dce75df0a304954f50b44b3c6b37a92c7807a46f026c457a7cae5d3271cd6fd2660009ecbb8ccbd118b298f18fc586108fd0d4a70c502cc074fc503ed0230c94c9fa67f5c5bdda7e361f7bdfedfb4385c149aaeffdbe542104f2c0cc225facea8ae817742d64f3b9f14234f672691244d9d27591c4535a4d0853,z 0x15e8ecdefcb411cd8a604dbf909188207d45a0c26e27a7edf564ed6b73f4d50c57a79746cb48260801b75a537ef61e55727a2d6f0c4aeb90b0d211ead5719671e42ce45d7655500384a84680ed8654d52ed162ae6ac837f98b93061293b9378f838f79046a144d3046c096a43aabfcf5f245b7145734b74ccc75a730b339671d6f667499db86c8f8c193e56978bae51b2a957c0062389a2c122a19363b0f3fb78be05a48449fc12462740d71173e0e6d1c1a38147098bc7f122b7bd019671ca27b3dd2aa8f2135e25ca8b0b803092c3a161db83e9ba8d948d60d520621c0cf05f0a5edfc206a21636ed628cd3a5583cd0d85b4d549ab9a1fbe95d810b9112b3,z 0x57c05b79c95c2efd97c5158b92b27658f1cb84b508dc959931bdd93eff067ac6ce914deefff1df50cb2a6537e182a7223fe0af1ff1dbc81c9dd18139f9ee6ad681be59c6069192ec4989f693c8303bc9614a09a061e340d5fed37025ae28b5dae943e101ab58f75e782ba6ca70bb6296fdd721a4b97afcd19a87e93776f63d9a60cddbe0f9b90ba2bf4ef2269f48ab6bf3e889efc46372705565324813a0e6b5a7e381b20a1b9b7e64c38d400afe33073687ba93f9fe3d85339b67fe0323768996111b89e175b4c1cfde3be50b,z 0xed6fe5eafcee123469c65268dcb696182e6df7c90776bdf074caa8fba827074c61913828cb299ef421a49aff6f6dd8e8e5894869393df387b4aea65af90c6c55996b42f4d7db9aafb149148ca9fddbe081f71c25d321af6094ca7e804e8ddbce1e1e71c8baefa8b4dbceef30ab8000e3ca6a62ba0ab8e0f72aeb48ace811c16b0d8df45a608020620fc8111942f58d58e11d35e862a23e6bd8291c0d1164325fd2b7e68daf408aa2bc0853d3a257b5592d9cb23f67e5eb8698d326aa75856e0b3ad5cbe1727fc3adb6b857e276c1f05786718f6a1f0ee5ca67c8ade004cec649c631d6626abf364d362bbe82db08a56e023ac3,z 0x6b9dbd2ee1cd94de677e9c1148ffea58091dbee40ada13c96428e5eb961b6cc1566e783dc5f8991bcc169ffb8bf18dd3f59678ac360b3a22d51ae6d0e042cea2c8fde891296e21c1e26d870a1b2dcacdb55d84661eb1c945c107dc6a980c1393eb04202576c3bdf8227130936dc87557a80fe909089aba133c53cf27fedd4676e80e89854689013d766e2637840112492e0666149ba0791f07da20ba0a61e096d0e3dcff73da498f04c9705fb4cf160e1a7b05d1c88b,z 0xe20a42bf89be6c4f936e248a8e1142f23f52e395528e0efdd2b94221018c00ffbde3a170ef66f1662de2dec213cdf3aff220e25c41bcebb61652425bb1085377132dcd8c50a4be7664bc3b465b7b02cfd2a28d67d574aef963f2222ac62706c89718266cc887ba976c38b95b4639a880b0d60137cc3301da4029beb82024994b115a7fbdc8c35e83e171d6a68c53ffe0243e87726de94bde777d55d684591aa0b,z 0x3a50692ef0bad649e5acf6637b7e547c95532e006bf3c96a3c1580549929634d824b308e153a2ee3b0d4de2425a7d7e1cd6e34f53f7c95ea0c86de7275baca564d07b09747450fdce159cf0e9c562c8fe19fb895160b25ceb80db5a7150d1f1c1e163687be99b15a2ad5b9bef48eda0844fe65551b7abb53ab5f887500fcf7ada0d68d9755c6810d0acdae86f7da6a5f952665507f31e5a79dd3c8fc9d94ce5e0d6723f4529fdcbe43a2a5f066fb041eb23bd5f50f2e8f3,z 0x192d2fb4a770e48dd61b637a64abbb47571af3dfa751511da6a1733f03597bd1ee4230b1d717bbd4970b33e84b0957275825502fdd398accda52ae7b8c4d002a03696afbfee1ace9c558024ab10026245c6de7d4d1c034103f21eae95364814bb1b37da3733ae29470917d8780c9ddf18154d802a57ec7837bdfc0082e630dadc30694ed027386502b14927db59ef9ceaedd6a70a09dd3744679035cafd1c75ce5b669dcb75a8ab6bcf83c54a1a3e272da8699a94659114bd96ec30037ba1d502b15c2a75f15684e3,z 0x1c37ecaf68c26d7c759593ed7ea47366bf0a1f72a5fe225050cecbdbc7951fe28322d8cdf33f5b29244bb95e169a39ee19595283c67e8a3c36e9a7a2fc65801bef6c3bd382c630de66c17701dcbba97105583cd05bef0da2ee25891f6a7e5a818ec4e8e9d0a3fbecc9bd8095ef71bc9ae22aac73cb391c1b1c691391dbcda672bd5757c2e7e53416365fe2f2878082cc69d50953f03f9cebeb3732fda17e59cc399c2bb60c6629cd0a61d1154f3e54509908c9bef27ad4823636e70a4aa56bbe116026803f13b0b,z 0x5a537c581e70f42d7e5bb352b0f9480c1fc31a3fb3dccb8f55cc46f53d5e6913daca87f47a125bf645d3823da99167014bdb1aead6aa7796560691b488710233e8236b1302f7bd35b12acb4ca3291d2068ea585ff3a6ea04a96a6b394ce16d99020566f48cbe2511dd99e3a7a2e19e4a52693b154d44c3f103cbdf914b204dc81d1fa5b92427cf711ebdd38645a0b09363d3e97d1f19c21f254a169326d03ac7df57acb4835df14ee73f7f8b1104da9c60c13,z 0x95fe986bca4c5a5baa992c052438337649238e63434e3847cd55760060027f7510225c94f670f1ce62ca770feb4cc5c1c185a8f59f2d665e3162be9b45e76f58366f7bb8bc8ba72b1cd68c47d6a313a45afa456cc5d2767c8a0e6c404ecde97ada80b73ca3a78442fbded44019170ff101aadba75aab8ad62203d4099b5d32f927bfdd27422f9c8277b29ceb2c296edaf3fa1fd63640ee66358d22a28f9bce378484f12ee9ddd163b5eaeff6a9d6e63276a28d1ead967a5fc76fa2116c5c92272f40b1fe53bb129968d2d827808551844f96608f904c6e8ca24fa8159a56cf6feee209d88b,z 0x5914bf20ebdc07b0c565cc85fabac8f6f937580865cf3da8239f0bb954fde18e6ae89be4f80e6edcf3944b0988faa6402ecc999117bba4987753b355be3012ddeaf74140b69d0f31da6298ec362cacbb8753db1c0833b27eddbc59a4c602900ecc9dbd2778e9ddf01bb69d8f40037ca40ececb08a57303d1a7de38b57ff4eb52449f1c7269408989bd874a85ae6c888af96af88d97afa898f0c1c6266229dc64abf730113d3972b48e4998a25566191d25053f40035eeadb70179f1b2717675b7d543cdf28e89fd6be2dfbc5f03a0de1783806530765b6af9b2e8fe9cc90d8b2cb19bc696dcc9b643d1c4f3933f1e49cceb28df8a9bb767a0b,z 0x3ce48e4ec46f6afe7464662009d64445449bd8e74493e660a9336e7a22abf40213cb1d19255feb31d2326bf5d838fcb38561663bf2484e44985e162b5c2ea78af832517d63dc03f4220809c54844cb0e5313531b49c19275a5e60e53e376cb6391f4b6c7d4dc3dda3085233c734c6ed2281b6af494cf7e52cfe8127fcdc2c4bb256f509efdcfc25c9c617f7a4b647da88f05a4f209582d7dd72e5522ae06eb7e3720bfd6364262c30a473f1affc90c7124173af6a0a1c89df12e5253afedf53c004d24afe53f6020d790f1da166cf3dea969570e7f5049cf2a87ef4cfede716f02e13335bdad3b5c4f5463230280b1d57c3e3338df3b9c3e9e49f3efe8380bec4285370437bc4dbc8a8820d8bea6f24b43b567b0011f80afdaf14e7c386030686e21f5353ceb037288495e5a7b6ad130fa6e3bc9e306aefcb4f223079211c7ae929ce510aa62e2bb2985aa6fafab01c4964490fe2cb59c668c77e3ee562a40a99475a0f24f8355b874c9eba8264fe3987eac1e2c602a2bcbb5f218b2bab912eaeb34355cc559fdb199721af08993aaa5bd3abf3b84c9c6cd4a7db34fc2e9427d4e0b358e3c6a0793a2ce73cbdd0d278c477a6ff8858d04fd45a89be2510424a2c34209622d8cd5e6ddcb025da4ec6c62d3e9923e86734e55102e7b11201440571d5b8b,z 0x29141134cd54235152cbec50028919ecc5eaa01db0adc90a53c0d9ad562e1f44bb8879f7a919b3b0a896a8576a8d210fc50a27f39442be274e33db46d3f02c1f4ee5e5e774cab1500565c823cfa2dac7752e8387ce76303d02665667376ead90764406e3d028fdf377d9b2bf3bb8ea82986066066d013a561fe069c0e28a6ccec80d655a5c13c621ae736f1aefbd89fa01bfba85aeced9e3a172a66f87a91c2cc7099816d87ccb35af08e2cedceb343430e665615516456e6eb379a75284a9cfcb4695ed8c805ff14d6c39989e935174c4614bd5cc8eb87b06adcdce20a1c930849d019a48fae1b54ed8bff3698647113719e0d0bdad2de31dec2a1c27ff2c96d928698629b1cdf1d801c62eee663600b6c00d22fd3798a1e69a65e1af51ee83e617ee65b40aa67a7026958164f7625cc027ce3df5eb87b8eb5c97f68635431bfa979955da2732c8b,z 0x1481082b409260609c992e6dd6fde8c07deb5ccf7443630a417a67278e49f2db776fe56de6d58190223ad3018487f2c8a6504f53c8d96365d8b23f49c4cda284919abbc41386f9fd23142378ebdc051299a7ddd41b51e824fc5fb5366095554c742433384cb3e06c96c10ec1541f36fad1d8674ab5c58adc6b4ad3c469fe6092c897ba4cb5f95e59c71d3ad2b2b59699c1a9f81b2d9364759b2ff8ae606db79052499538bd5208eca403999d35d0fed871d175a33ca01b4bbb7c5d0ff31eeeb9999c0d042674fe4e95e2eb6f6917d77189306c64ee3dbfed3ddcb60adc80e528e6be52221ea4a5a72f6f889ff359326e0158a19fd6c9cf03059fe5ad6873bc417b56af40e3fc3ba07856738e64ff1dc91094752317520cc7f185b52127a4ff562e3b73547c5ed5cb8d0bb1118e4b5ba01511c0338f3b18415e76153a1bda26db888a15ecc4511bea1fcbadcb2a51c4791d9a5d2b318739dd48c53182451b69288cee91d232cc6b3,z 0x91185dea92b78e11007f3652ccc78b25987e2b10fdfedf9fffa38c749dc3d944ce2f0b54a664b3ef561ab43a246363a42346fa4cc9f10715a7382d04568ee8991803adf114c663ccab8011d0e215a578669c90e275da77915ba82748cc0416fc852a23cf54ad18fc253eff700a109740014ae0eba26a3cf4dc1e0c22aa9d8cf14fb70ccf3aa5b262afa019ecf5cee55d46957e73bcc6a22b69bcfa63ddbfa42c1111c2c3faab2d7d165e52570820bf0eb7bf5e8a8009df4c628f1c6eb6fa6507f61d38f46ecf7e3422e7f4f7cb9fb96290459c9bd47cb1a418b3d6875546c47a7bc10268d833af130f47523da89e2b15f8e72008d1cea408ae13,z 0xa7fdae41a9368cae708cf0e166f8fdee2317309ab9c121d028de321f4565d3e79ce5ff95dcb33d9d0371e6d491234070d202b2fc0b419a4749e92419c69d40d4f67b1793dc29861d2e24b9b9a74277d6d3709dd1d65da144c1372c7d2a2e4592d88a39160e843bf242ced0fa31832a1f2b05714ac68acd876dfcd1a32d8415942bb6969ddb4b7481a6018a6ba99c54d4269c436452bb0b23b4245d08c47f71f04cc795b48bcbde6e9ca6860286adc3e7da02a4c55b38678ed3930c999dc5039866dd1c2432fb6afd8272942b01ff5a883db097d82d543de6f087e7b3d70fcb1dbb1f806e0d2d6e7c4ab997232041e19c538dd24a8896d5f7d2bfbab1e8e735b7c6019b17d55d0cb1162f3298ba5c45f,z 0x6b3a32cbaa9d9e481e821bba10bf18802d9c9211a9af9ff271bee7ff3fee91baa1f14a86da95f566f3bdaf9ef1457998fbb05d64b64f66389e8c92c273292223d0a6f7b9c66bcdde798c0ead2d284a188ef746226c5bc6c7a12f1f1acb34c5e08ef371221db67ef1b88ab9030273ee8c0662cb074b1a714c0689a2650ac1274fd88182ae3a2b91c99a0ce138c11cd4d4c9389bfc04ade5f23c5b1863cf2efc07edc86c41abc2521cc7865b6b6a8940b8e0f89b62e61116d2d26c55922d583c234a74780eab6e1eda0e40161c56490c2610c05438278b57f73677353432d213,z 0x196e841c317752245fd86c02ef0514e475f3c828222473c2e6ac69c868a41e6d4ec7b0cf3929c5a1eb59c92dfb4ffebf5fb6ed25a5ef3f1ca91707285a69463658ef5df79315562d55f86a3aea2b343a6618951afac48dd17fd31e9d0d96492f4944afe2db536659b2f6d450653a5eea2bca708984cf7c09135632517285001a0a7e9925e77f872b83a7e268a61a959d6b688fdc99da4fd4fe185840b307dd859edf1b58b2b7c28b,z 0x17b1ca46175f3f20c13d0f85c58ab2fb1028ec8ad14b0278b2c18fefb4a4ba5d837d6ed5234604570f76360bf5c98a70786698d00f7400a0050bb5e10bcf8f3dca72fd7aa10774d569f879be92942b8d3c343559c94e36d24a16986a5c5efe4f11c9e5a394aa48f8be1e93d27532f329dcac0fc802f0f0bf4c665e393744a01afca59d4635c8e966d1c20d3a67809eafb14d34aa4627875c18802627b5d1fc1b88671f5452f2f16645f923433b272bc2fc2338ce686499c991c4102ddb2b70bb7b44c79cc8cb6eb7fa3bf57b0923165dc6b6104bc67483e6e825c390b,z 0x189b4cb63aa3fd58ce61a069acde9f1f3a521726fd73169b47cdb46076e380f947bad511c3054b27e60344d711acf35f185b97e828634e394137a7763f4dec34cc06efef1f4ce6d2ff8bb86aea471946110a1bc7bcc7925cab19ea120d022c7828f2540f1632d25caf8a4b03c5cc7963d34a012a96ecdfc2d9c09e3b72cb17607ce140d7c903eb1a60a1c54d8a67bec8371cf3edf3bc11d485a1a0fc3ba32e5c78790186c9cc09fff8bd9006fcb3b29aa7bf7f6173968d6cc8b,z 0x3708c16f3c86e5b153c92490dcff859b71eb086c5dd0eec72120de06cef37f5d98c06a1109388dc6d3e04e3b79c2f1d8cde89315b2ce4a3944b3d5c83adac98b40c055e94884e6462f2c2688925eec452742e6c0f9b3b4ac637a47e1f989e904a9002acfaaf9136a1d3e211d2c4be3cc482728814e48a232eeaa0b,z 0x14c30ae89c030b9f765b421184cd0f5d6489abeffa83f4a83a51956b74c1b9768f84fc44f8055b995bc31097f7345e18476c013c87afca62f49300ce5a02d3fe79ddbb93a35fa9e9e95ac5ab707f38d96ed4c3669168fd9d5dd27b83437a62cded65d2816ffd2b53ebba1d0d82c03d1d41836a250c14f36e2d2405c123ed7b85a4d420a1874435fe9e5fd1b4fe134d93077edd9dea6333333cd96705eeea4ea27e6def91f1aaa08470f53d82d5db93b82c6640781a64e4e8c4e2abcb59d97013c0f033e548d5c8f1326b6049fc182e8fcf4dd0989ec13576683cec27c637298378fea742df397e05e32e3f5e863325b88c55ea71ed122b8ef04a97a8da2366f31b6f8d576bc9f86cfff,z 0x299e25dd94ac095ae3de350d287c1931eebbb7394cc5ddfcbbab2e77a00e8797a08505a5516665235954f6bd1710d1bc16ecc821859c8c92881c1ea037c4b06886df672e50d0122f0c845606cc8ab0da419adff63f1cff90b4e9e5057b20ab01f50a72c92579e9ec900f1237788212e3ebc2605211a0fcbbdca1e6bdc909166a436f7fc579b44b4cacdcecb8d28cb4de09854be9eac8bef172ee1ddf2553e82106f3545f7ddf2890b2de4dd7c64435236e9a61389d2ad13,z 0x2f38cba1eab8ed4baf8de3207e51176446c2d88bdaff236627f48007e3ee25142cac4cb2ac0a21c69a3d4975517b2556754fb90dbdd73f010898f0c7842c7fa63be5b501017013bc84ce27a397230b8a926ea87a3eb1e4b2e6c1c1eb32477a87c71ce2eebc1b7a92cb0341d0a15ebc3aa17c5dbb88f9cec7cd7abc55212373e31ef2531b9b9204d69dd09ace48e57eed35fca30e306fe69461775600fa64ed6761d7da1e32eebf73127d0cef3ab3415b496ca02173b32926f65318c1a572cdd827da492d8b0bb55667d8006a2f8c3d6068333f97e050793b5bb4b,z 0x2374f8a6f11d3dc098bb930a26af4ff24934fcf136969b9a13fee9598ef0d51b64fe3a1508b6281ae20519f2092296ef749860eaf37cbfc36c9a77ef6732fa9f89f7477653949263ef61cbf49b52081282a9c6abaf05ca4451097e3e45f707a9a8db9b377fd4b5fe35910169542d2595aaf0eaa1583872db9b57b9a8b2258a16a84a1426031db1e979afbca0d991139a596b99c8a8641069e6a38ebba0d77f352167a8131f5e49cfb4368420b,z 0x18dc885c2c9babc7817c44db8754152c334236f23afa7f7672c6bb768e63939dd4934d4609ae6e32292474f9e70eae64332f907ee98a9786126472c3f0f2aa85c4d92df8609bb3ec11764ab9697ce36c34b9de6b7d79a8d0996f417c7a96f77d6d401f59493ad1610887e5037090dbe6426ed6940321e6b11073d393ac92a2e8d0f3bc8ca2bba6bb57fc40979477d78cb827b4370909e17ad08860bbf5139e5fcf9ea10dc272fb5f4afa8f89c2076dc1a63b7212d9ffb6f8e34e6c1040fb6ecd622d0f853c7cdb4365634520de20f1dd9cebb87b86765b4a27ad32f4bb37d917dde755df28b,z 0x55757ab3fe551e30db6965b585f00c3f4690516d4c5e9a214e4dc72abd4e27e246b7e0a3f4c563f93af7fd0436f4e594495b42df95e6880b73dd474c7f2a9c54dd25974ba6c86a11a6c2d46cb03563b79c2909cfc477f1d68aac2e8b6859c1779ee02e2ed0375ec301ee1cc4f1a15fc3a485368717692ac889e11183e2120c815e7013aa07db7087c3a39b22e5a31e0218ad76e47cd39f09c245f23412f79185a268f92bcfe58416bf34f31e3246e2a352ad03923718b544e4f664454c7319b53261f7d9602cda10a41a2fda710ec3c0dce6121dbad2283a17bb4699dac39cbd56fdf96a3f44f92e670ac199787d1bc19d4d9425a6b5de0718a194d4a09b80adcd9fdecc2b2651785fd87c14c66a1c47dd979c0401b0b508c49b3c77649bb0f7b17,z 0x3b225d9b4941707a2ad1e107aefea4ef0cab03683d689869a047838a3e3ff70804e3aa137049c9587d130e4e2f9088cc18e5edc4f33af9926998a5e86d32a560f91fbead1a9c6f7b66d9c5fdd581297286e4889b789d8f70b07f467bf968e3b637638a1c1842b80ea1c872ec9e47f84cf2145371bee1d875cf724ca620ba62cdb523d6e958a0466df7c60f705d7a353a3b1015df976a48a5f9b7896863f3145d3019be9be5a0c1ec405c81ed90c2721754d000a22b6a0b926e679d4d30f8b9a64f5d308d1fee5fc830d1334bd287295b4f749088fd0f27d0efcfa7c29942c2f51d25028fb4007f370b3ad52c0720d8464d17ac6c25e0c36db4d537ba65cd9d1f33493ad740cb1cfdccb52c20c9417bf0c3bfb2b454f473f9fe2f3b13fc9f3267832d3fa0f1bfd9e2b862ae2d6257009686e71109c8a0547a78c2841a098e027fa290bfecf4a7d2d6779d915cdf968b,z 0x186aec81741ecec1c88f2ee6b2e2966665754e59d197c6255f6668ff70938e3d75e93d59b4247c90a719c0fe21c071a4e9d2df1493ea9dac8850b08889f7e799d43931b806c4597051abeb2067df002aad12bc3c21e12d6ae4ab904e5d85d9dbc4488eb8f5365d33e70626aa74026c90bfba5e81a2d7946a78e7962a95e870a8f0d36450558a51d1fcc77f8f9527943603dbeafd9f87a6f45314550aed79ded26e885ff651d4e7debaa90de56c441eb3e8c40ef91544eaf46b9ca18e0413604efa67dc677cf9e14a9bdb8de937d55d712b845f602024897dec6d1d9236ecbd228284e63c10b00606b971d1ac3c5e5eb14a3491a63191d68d2e443a7931857b47ab78dd52be156a97dfe079db1a857aae101c26cc13b5dc99b9153cb74f9620c4b65c728f5a2c2dfc226f1f1d42aa041dbc631791d1e015abab3659c43fbe4c849f9fed28af8a869fd969358ce6f48317,z 0x19a4700102ade30301bb7a244af3e100b0c0e055b2e1a1bc4bb97d5fdf2d0dc6c4dd22ebae492bab4a82092391b57dd6745f124d39825ed4802e83eab78e2036d3341eaf89aa63a0748f5277993c246631b3287fa513111f9699ea3346359ed3f766c0b20fd30e9bdfe69fd6655dcbcb4f8d0f751eefb1ac243c0265a5403a02e946118b613b3208197812a0a62df8f76a5c7963686a1142c0bd4f33fd1ea5f35ec669a0ab32431889bb15d07b028e3b9ae1f7ebcaf54746864ec7042719ebbd81a18c3e74a30f087ed13122f5a9b29f19e46d37e64060cd1521b8c5ea88c4c835c42231cc28037526b2fdb5f9ec609101fec8a6bb7f014982fd3017eab6d7ea6a3edadacdf71d3c8ab56dedf672a555e6275d131d908a1fda0ff1e51fc10a3e1a85379f7821eab86da03de29505ec4ebc94461d9724b1afe63c9388f54218f3ec506f36cc4ca41c9214cfa0e18efa0ae829fa1224581f7a820617,z 0x1e168f033a0c35756dacf0d57f85c3e9a5d834bc3f42b0babd36764508b5d2a2997a8f5f3fb86d01517c92e1be884ea7d63884c864897396c104e935c0a8605cba717dc1a48b44dcf4968b3e296ea36cbfd245fc310e9b00f7abd59347804d4a0963a3aa37c97fdcd7ceedba684bf885951b6fab86c66bc12fa92e30be9d23b4f92e23d4f81be8c2e44fe04350eb5afce3d621b19e8c94fba99b4b3b7658be74dd762aae5a372b75f17d4fc27253461c2a3504dc3f30a87cca545eca52429a51d1e1a2a53f4bcd4e17d00dc0f6f699057003e918c33d4071aa4ec09b9082d3ab2adac1a600b364f3ff6f5711c8bb1c82702a88967a8a50ce3ebe727756b94d56656cc63983f0cd2f24c3c179bc50d1444ead0bd1cf5f54e28303bb7d7cdf1d9580a9bb4aaf6bc4ac86a83bf545152430910cf326ac61ae10ba221fbf82395a8a6cf37779c924aa54c1f6332f259f4b6f6ee74b1532cc327,z 0x37de8f212ca56b2bb6394422410401dac86d2856a51e30686c5f4d0d00b6aa5658c2c2ee26b3346334f127c9ebde1d91b98bd408584488616c335d5226a0a2ed8cadaaad5b5f32a4ebe9a79c015e73d082d240ff7d04bcc9bf3a8494b8c0b009e494fad57f889038cef0fc62701d136e6399da7e38c263275164eaefc4d8c7a313ef8a379ba84b9ab3366088607bb54efdd754428916e8bb0cbb71a8dbf4d9d0a9f6da1820c728efee074bbb8b0f03a7594f15e0c9f7f225160bbba9c9d4f0d6e38f60085a7eb6dfdb98b920a3dfae867ac1fb812b6e1bbb29fa1046a378878aa5c8c791f38ca8546e8c343f44f09ac2b145cbf9a0a00ff464648155140a63b2101e466f2b4469afd06f885334e73842f99bbd39420487e890cd69154f4c5b3b55b104709d3ba66307d52896b0b,z 0x1003df11216cba6b4e8d392fabf259a5468d130c229d0db83204530578d98718a9de22d718cab0bfb7bfda0fc6dad8376d70c56550306600321a624e4f2265bf70c7961c2a69d966d007e375f34cd115388aad92e2f6bf74105c747fecac79b4e70582375fdb3124288190906deda2bb572267c176fe789ac99cb25a22a9c3adfd194c893a0a73d6a11e231715c289ff776d9a04d7f335c120ca2c57ad5273e3babd69132acc7b45ee9a596072c7ba4ec6e853655a73e0840aaf4ba7377c1152601911dc3054053da6a05ba7e2c9d6178648abf3bc3cc68fda536f234b83b3bfff655f73f427fff4ad2c6ef32942e6388b1e016ea6859110ef9b4327f234cb91557e18052f2b63d9ab6303141a7ecce61d6eab55b76380d2648d68378556a69401771117d9b8c661fc8902576ebfe267bc46575c9e153de02f073dd5143dae2da3eb63dce073eacf43856c410aa9d8a23c8c8a56cc50d7b9e66f78b38fd8461e6aeac2ffd89094d9a97cb8cf3162366045fe228d1aa5343da70e4efd96852fdfd48164f2827a55df44b0e4efd960cd6a5fc502a0a72862831a3387035b146b6f70206f7a8050be7d5af1f4e2e33ffead961bbd90ac56541c63094c156c3b45047dc75f18092b,z 0x9270819bd6c78dd3dd1e91aa01696a7761d8de7d64a18bc5e5ea7092b7a30e44900a514d6eea6ec2660ae68a455c9791c8deaaecd446e2fda06d7ad31ab45ebbc632e4622b36d1a248ac0e71173c55e484df7e343bda1b8927c68bd6c3beeb187ecc7d378205ebc1386cb4b0a37e56ec3b91610ba776ee6b5704e5353a4a0cc7ecd7e60730544d6c90c258344228c9fd9da7be2f298cfadd8d4c2d91878ffe6d55b08547e3f6b103b78eac3cbcbf5cf967931ab517efb8087e1d78a9007b39d66c10467858229f2c5cdd6edb2c50e211072ca0e0c7080a598e9be72db20d2aa3811bc54bfeb2e2fb9371721847f9b2a785744179dfdc7e4e0f94c10ccca4be737d5118e8c8255f565a1b53e8e1c993,(1,[0x11735bddb02e62652ebcae20091a57efe4d8e689da356355f35dcd6a198a5acf0b9e900a9131cebe799254de60b4980f7a017bc9e4f6c72be487796ad379c1f0e40eee1c52924368e38b96f83ce69401d3a66f68afaff65a75e223aa76ba402dddb8297e8339db1119bb17dc5d4644bc2b005c2fa30e95b9fc2c960defd3d6d4f30351600b3b610642a66ebf59cd39222f326a60a21e3e10f37d76f0fde2d81b4cb9c9a9dc2ca59eb714066c979acc14c3da6bcd5c5e0247047b6431c3c8f096954e9bf886c6da0e8659e8aa728cdbf79f9de04f2c60de37550c02ea148e8eaccc81bec5072d6a2efb785b8b8363e37054443043c4ad8361065ddac8c4cf8a15f6b7ac65e8e6dd5d1f4a79d6d5731d9f86a626ace92ec0614449098f2221dbe914572c715990db6233d38d0dd34b44b41fcf5f9ad9808db18368b00a7407aec9bef1d90ef4bc33a784e6c41d57db026310edffaf75234854df4c475b0ac75a5d60ce6035932725441288ed7d98fe11ce40197877e7826470a5e75d139348bd183813aa1d9f371a47c12afa95bb4469b03e2d6f3613931e3b12dfc45c7c7db3997d432049a33d9cc700f717e233b48d6022089f2e991b746a7fef0bdae6f33cabce024bb759bbfad8ff089e08238d3459f4768790ca441ba603f32313b9a330033b77d3a33a31c45cf3f42e878c23dd182a6fbbf1cb12636e48efeb2dfda6f81f5ef431fc4fcf68546223b950432de79a6774b00a3ba123272001c0fddda46b4281b096506e11d7cf845067c3281683fce2df8bdd95e7f31636c49a90828427cc75b48132460004d5b16afd42a662c29053f8bbd2a7e26c4e0f282f0841e77fc849885dd2d111f2078eaf17c010cfdafa57849d7ae90c9b1f8b26cabed15c0d422f2974ab511a48096aa00eb3ef4dc32566df35dc08420ab509853e8d0a242f94a54ea802e61befc976f11f8488795ab50f0a50563d9109ffdd16f4bf465c00fff,0x85eef658aaf84d70eb8ab8127f449a604e979e46ff00cd43843286be710cec5112ff25c57ffdae1e4a3e680ad609a51a37cbbc8b4ea3d3a8d145d71b116157680a2f1b2eec0c8ca9f2c2ea0362f5f7431abe7075829335c1dfecfafead41618b9247dee42cb892b500e1e372ed3efc73ca930e09a3df99579652d655669801ce5523930997af87788f40d3ff9536063128205b180e755e986019efd1488233133a786414147e723c7b332f4928a3c01be2b7b97b4479b76dc3d0c38772f5a6fdd64d63abc0b30c6d1bf]),z 0x2294fd16e2dfe4b0491e135cc4203a996bb491132db4bb3a9a5e75308b6adf5c7dc9acb6ae63f5ee97c354083887d4f458065827e506501d901945abc19e642006175000ceb4ff7b96582808f5dfb7cc51efbcc168445d78c3e2ecf60a081629ff1e1386bf9d82f9f4262f35f8e456ed6725d34fa83fbe5d124fba0ec105c202973d65920720cbc8143d923944ebe4e1266600707beb5b17533b145b083f82eafe51e73ed0be89e4243a4f59171be1e969e575b45a3e72960816f56cab38115ff9927d24763071266b99ed33447b443f1d2b8ce3db6c6b31059b7b3647679a9b5d870755a5ccc64c90d60915424c4f1ccff8213be2b60ad75c68172f5b1c821b9ef0b00b877aa15d11177414650a79058a69ca609be8d43ba3f9ef4df81473b1833a85e04223da02e6cea007db7647bc8868ac265cb15cd05fa038ba70484b3c8a15ffe7bec6fd5886cc426d9801269a7bdc0e613fd882fd5cf2122cf1b12d82107f9fb46c5ae08c70382c404182b319f63283eed1e0f97b3285579207fd702649a241a947341ffd863f3174081cc5257392337067888a6495497df21c3dce0a438204fc707f6f94d8c5d1a942ef00de135e3851253a8da8ceb8bc0cb2c2c76db6a823cba9686acf1c6af80adb391daa9572dac1b6fa0997f33de04031e79258ef39f858f22875b8932eb79c7138c648d833f2317f9e10369e6ff8b,z 0x4dd36f0a12c1967c2506909ab37033d1e412cbba505eb21f9a56e07438e06133649fd3e70c2740314f3854ec5d5b8e118d358e7c671921089aca3c10d6495e2481c676a573614ccc423702eaf863430cdfe366d0123c9067abc69d133658e490803e037d954f475d5b792c941d0ebfa845f0429362b081993374d97f211c17224ff1e66cc32444ae166aeee0a634f643d344ad6b5eaae810b1ee31a4075c72fb1158edd8889fe8670fe29f470a12913e1c8fdb977630bc2d46d3882df5dfc3deb9853d6e7d3bea74adaea17563af46a6917e0601e5d0ec42da694e20c2517037fac01ad3016a2fb3dd7f671209482f22fd93d4f6ffe64a344fa601dbe518ee1cb9333c3df41e2bcdda237d4f8a923a9bcc4525cda33f6302595c1ed71a9cfe21e12344ce3b2bec00d1721de8f78cc7695c0517c4881a12df66172e905a76df4af6c611057ac8b,z 0x2db04fb0f9e44c9e1aa78a09edb4487488a00b0de37bb7950ef5f147a0a5f564ae2bacdf3c0eae50e2b23336f38cd3de5a0162c91f9828afa18a983f5ba48d900faa24d13eef834ee0177237a60e6f90742ba4f352efe272064e9b402c4d6ca881c8aac946bc636f1bc820fc345eff5cbe0608ee9d51797fe45465e104bdbf9d9b81f58238e4f50cb75a3d80e8513b8b5ae8ff1af0f2974ae10af6d7fb4a8a8c73c97c7b8dfb177c4d4f430052164175fbd209b2fdb31d3881265836218abef43eac630a87af1b0ffd28c5e95981da774087978b7e0ff0cf5908230973192459327e50f6d265f4927149c7ffff,(1,[0x57e4f73713b3b6169835a722846adfb138ac053a1e531eb540ab36ae42ad8c80d9e6955a5829e3abb6dd7ed74d667b2efc51c170cb20f35e96e6f744a9d6e96614c7fa983adee4c4526d2e451f4b819a08b16685622c6819ea0d2c1bc5f577a014d5a171161989e8d5617d6ca6d786b6fe93e99eed2fbac7ad41ba1a044081a5a673c04b70d89a34938c53fdb318cf278af2bf7274450c5427665de1eb828f5bdd06e47c685f98a4d0de7ae6cb9b10bfb1a4c152256fe47c8b69d8643ff1a4360850c6c3d3dee0895f9c148d5bdb375c9055f83fc958082a9c332922168bba2174afc6c36f2b446ec57b46ba9c561cb8469945b33a37e5dd2cfe37cd17707cf8af7d76f024a952e50f5db9e627d6c023de1ed3c5cf55ded593831d39f7316b1a5ca51746356bf60e5509c6ff3e6e7af5cf93fa8c006449afb35e74e1297475261c00f597c6622c4c1e58a819035cf1fa1e761d1d7084082e435e5c8850fb1bffa405abe55a966d64897d451f7e0dfd1389b99763546cd76f9f9a497d9916db76087a584c572ceba82302ec75d33366cff20b29a94ddaf28dc02bf7f0a489c433cad994adaad081bbbda96da89d621894cc0fa53f4cd904353a485d41506092803079556b4a8aa8e56ad17e4b7f986a9ef28d32a3e8792ba5980ec3c380f6689091c8ff9f02b8fce9d7c0a891dff,0x20791cec97be5909c42778d9144a401bc5fc6968d1ba12f0ff232639ecb1ed18c1e95dd06a9eda5f22d9ed72f563ccc8c3db6d4edbcd02b9b5eeb0a152a05bf115b2be7dc778cf00a389548f648e18fbc6dc64f8d5c3e376b455627c89221a6d95c025ee8e7c59f17296fa18c2c51651335f5c120b8dec89b7d94a6f8f0cd65f0fc5ebcab3fcb5e719a41764a91d83733aea9d5229545d2e47402cd8adb3c32ef11d1753633e04de39cd068f4ee7257d9ca97264003f88c836e4604f572e34d4d1dca88f9ecb9b960ddf80a1161fef3e25582fc23fc859d7e2c64bdbdcbcc122a9c2fa760351d939b8e550790be0838ff5bf8f2bf48681df2391e2b727bee7db796dd663496a548b962b542042cee9ebc4f35b276e9431394ec67192b65a66c7694632f218b34799082a91c0e7392ad2b7badd2667507687da5e8174b5ebfbff8839afd5c592199a22f3991614606c45aa5fc1dff]),z 0xddd8261921f7c337a15b97e5094e329ff9dc4ebc84695283c1764484d2a021aaa22b26fa8acac96a49e01d5d56bde14a34094b2f2046dac164ca7383038af8d77e5020245aaf1962f44b01f87c08182927bf0eeb3efb9a05b609ce015386a75e4fee9c940a24a115896ac95ecf0ae96a50aaac025df984611487561359bb67c12e0248b603f44c977914ed9002e2964fad25fe7669d8f832f041830ffbd41a72bd9c500a3c200f0c4d60108605c3d9ef7df16d3522632c3f38bf4b1f07f5716242cb04688bdac11c4afe0eab3561a3a1c750643b251761c943a51de47303fb5aaf0c149a5abc340310143352d8d012913ea9d8673c67af403ca8aca60843fe9335f74cdd356e32c1e33301ff84322ecbea3bd138c15bea51f19060d727369f504f9a0138dc09c3ab00b7bb607e9fab2deace9ef68c860995a9a2700e486e4e7020cba39e7ddb82aa60ea6346ffcd50dff95343acf3119422614edabb1d856cb4a4c801e0360ecf41ad2077df5857f5cebb30e61ee31265013573ade81cb30f8284f52bd30b1bc1f02112c80439c590bca1f0fdc588a302649d8c0ad0f00ef9a9bbb00a007da7f07f1f92dbd28a557b52ee2dffff,z 0xb586609891562caac4d9aa84a8647601077ea3bc6f151be5f093365214fa853c8236c1c157d7db91640c09df5a01bce93da05923621a5720ff7a4d86c637cc85c8fc4aa873b56dc78ae40efa93138fccbebad3d024a99e0381405d0bf977f3ea47609369c26957b5067df6fa81770027aa1eef4c5e900162fd2dafde4d6d0d1efc04d09b13a3eea097c1ef4730a50a679a39f269754124d842d46a33c39fd7ab25ca98d4d364a5056aa3045c30b07ec53223f12a1a48e26483ca8571b7434a1ee2de4e234eb183d7f956de287bddd94849bad0145892c633c6caff,z 0x176f79812ccfce857e494c0605687511d9472054e99be0264f8b17cd8f8e355f3b7e0a3715e2f9ecd8dc8af89b05f73eee473d286633ed7d547f56f67ee19bbce641e321f16c09a4f2c1cf2b6f6f98e0bd7dd6b848746d517b1d00790bf7c7459a91f0778b826486e7d3699649ff4b1d99feed6ba1042696ca726b9c47f,z 0x5c80e53b2f693eaced45e8f19dedbc0b4a29a86c12e356996fc1631646c16c49a782bbd9ff,(16,[0x0]),z 0xa820f4b46ade4a53cb5ee4e2edbb630b1a1b0326e485a14d73a38c40b33bda2d685e8064d4d54cbe843bca1dee22458e4594320e3c22c0b9335d7b7e5ea8daafc57f625d2e7e0724f714862460e66c005b8c5ffee858a92ae2870722750e3dff479886fecada3f599629b7c432afc615a691f14e1c7f618c6bfb0eb5d6bebc55a25b3f4f3167efcd4cbc626a62b88192ac708258ed76514e85a5d2d5ffa181b5e3a5881fbfc74d469f827bc2e254054b9842d624e50946d78280e86d27f9db9b9d8f822af0c4555c951b5e323d5cdf414a3c6b91c866ea98431abee978d96701234750b34524c034e80046a9c5a20ed7dae8f04b6f68c05ddc87ac96f55f33de75afe5c91533007967a61faf6cc68a20ddefef0633ce79d61c9e5a4f7fa28e58ea28e32aeb1a2ae9ce8a7ed05c8b7afee67f6aa3554026791a7,z 0x2cf6bc303adc393931104f75a3f58853dc14c7cda3e55b7f2bac7f876dac6529c38d9fdb3aedeaf6796947c7846a9912a9c9e9bba8c42ae538799ca7b7f51d13ff42a66f89ac1abcae93b363bf02bbe35e4d27d52e7befa27c1ff2bbb0584ce84b1704a1acc9f970970f0cba0077baf6f8f4490f36b5494083989d2751cd81f5426ff0185240bb507d7030ce4bfc88554ca67dd61c1c6013cc2213297bdc20b560400324822c8297206238180e8c854d59b16b0d5d68eca6df2972a09765011c09c32a6a441b9304cfed3e5bfac251dd1fdacb8abe5be2e1eb83d3a14beb5652b706969a35f228a13014da9bd0ac42b20980f0eb16398cdc24af85cde49a10f37c4d0af128c79cda2ae6b48f633592efa97378e692d5691f4d221e7da84bbd223cbe42a874b55fb018bb8bdd984511b802cd229aefbaeaf58ad6825b1594c811b2d8b,z 0x3a237406531ec3b99e52efa141f08203bc251235a225ea652dad2554ff30e485250a9e78989baf6da911e3b3fec9296c38064aeadf8b98b79e293639ab2a1c632bb71893ddb5c6e03608501aca5bbc1a0dc5cdf22edeccae1bd69dcb939b9e48727882640f4f63ff6a304dd248d4fdc454bc99ce6aaf308b827a51b068f6f3e996e01de4b579f0ff9889ace24fb1a0658308169fa3d9aceba1d51e4c79ff2e6e4892e03e61d7c2ba2a8abe2bfaea70dbe6c9df346edc844ea0ce7c89dc81d6e06d88ea941111a10ec54465a01157c8891b8b,z 0x97cc6da50bb7e445b11820be95491cfc05c8196582b43748bb714541a469ecb3d45bc1b5f823cff1bc25703c740b39680696d1ecb7e280a0a0422b664d146d12535d4ed95fb44b1e14d8eb1b2c727859512706a7c4c43aa3e40bda7f6b08b09fc253f23f8183b479d1cf2a5d89cac9959e3c59527983ebc24a5c4bc405b94478d946218b623d687be94b52d599881769e126a167c3b0812a9c04850c6208120df494c79bc56a947c9b52fc60ad081feff1eb088fa17c841530d4dab1e4723ec17df211f39eb074c97fd706742f7a0aa813c53e030774ef55df46cc226df8b2e53a35cb,z 0x12a50a8a8423fdb95a97c1e8224ec5cb04b3a65fbebb87fede7d0be9e679e9b545049a9fe13335fb1dd98eafe63564ffd97e048fc4d8ad1d3dd2e35e32baecbe1cdf10452c1d2cffe2f7e692277ce6250826e514e8b0a03686709e2d63e78c2666678297848c3aa0b5325d422838d84d5811c79422bcbfd9085059b372cd6c558cf1ccfadc5969e5706c080798eaf46eaece8313dd530aa2e184111f0118ebc02ffc374bc9547468d3fedfb59dc40bb9639489bfc7a64c36813be60bd2a06ee8c6d403be2114aceb7b4b12cadcfacd6b2826a5210ae66518b,z 0x38028c9e417729b62bf64dbd94df1b270b8c7011a1595ce4b7f3e4ef99440d7c78fb457af4fd6def442e954e1410f56a8627ddd0bdc39730511c33b2a9c9b367d97c5cff127546db2e97271882eefb14a0576dd1e076274736bb09f0f6e674f3e389b98d55bdd3f622b59564c7fdc67668fa16696dc572a3cc580d4729a270700b5b42a01084bda96587b97abc407a57ede02b71af370c041540e84851c683fab1ce4a1ff709d9df9a183d2ec926a6ac830f46a96d05ae100018a9ca05d966e52593,z 0x24ecd23ed8a66028d5a73e1a137ee0915e39bd13276dcff383c3fed1d0928fb9ddb059035063bb7f41fd134c4b61d65c5e01d5ef0af9fc1e5186d61fd40e81448ba2f27df6febe45f06ede7feff14b3399dd9e46ac7105e23fb3e3367c6c613e3e430142c55ba1e51002a66360e516fc3e2c955d65c66a18991dc1371443bbf8a83d20706341b13cda95d84e76930247e0a8bfd465c6f4cab7d600147a461c56403dd2fff83ed7428320b46c852a2886b9b08ff98b27a187b4ccc8127be32370980e701354e97f91f0b9ff8808b,z 0xb3077a90ec26cad916f9514ff942dd08fdb2b7edc5038a3367c81a011bf16928a10eee3d4403beed302ca3d2280f62b27348940e6d9d5b3e54e83d7bb2134b0faea9268e7cd291c62dabe6beebe53be244ed621d888f7726eaabf943799f9481f57b779a2d8ef04555f997dea567e53f0d3866be4e50ed06ce5df285dc32d3195f6a3e84e5a417cf5dc2a4d12d0cfa3e584ecc8d0d8e5292802fdf1d0b87f53a4e2b695280a7b8912587d3e6fe59ee34d7075dadb89ac46e414d0e1b3a041ee2add74cfb00354407af81b43f4419b5cc561a148ed64b2d061fd22d4e9f2d46e73e3523695ccce41f8f63dfaf3604b,(1,[0x73beaee0ca2602c67fa73dcaed968184d5ca3b5a90c8292256ca069aa36e7fff9e6530b790be01a85b31fca902af02e1d847ad9760b8d475ccf188ff5a7ce9960878cc8bae2157dab8b5e62f9f14cf1523ee7af8304db8276334e6f69ba9892f0aee847f9e9cf17cec6461e75f2fb382e11d854c90592d3b821d63b71694349c2b38074675a7000bc9dd82a94fe2649a6b2edb76be0566668c6fd567eb69eb601eeb69a1bbd21687041744895d0d2e57badefd88f75c40c6d4eb02bc5f930f376e8b779569f1fb51b856c8502eba9b81e4695bc79961b002f1f6b6a50c16f247808eeb98268676f4a7e25458007c52f1755f473d042b161ebdae7b7686311009ac556bd765f196458e04cace29bac93294636320dc9e4ef8e52e9a82d564dfd53dd8c0060f26cef6331f6343a928a209f6c5e05b80457311d63ea6ea6f63741abc8b9a7271728fb216ad267e2a48449345f35ab2242a7e19a40ba751030dc90084ecfa8e346c3230888cd5c10d1d7ee88a0184deffef7611f70fe966d0cc046488c4abb83f65fff71a0705e84475b362409d1fc0ca224eb0318dc2649ec1963d6a24e0f6b498cc1da20e9ccff692b3d9b98f88b65de315a9209eae0e383325f44a8a19ce60ab18485573764cdf7eea6cfdcca2d784b3ca4e2c59c3ffae6ea6e131be3e691e14216dfdaa05e0ac1699feff330e9719bd2097f52bd284613919d97d9de5764c2ed21fa33b1900a00a417a1007cbcb6053c663baab6438b5e16e0194937967bb261eeb0c91c4099056bb91c7ca622fa1f130557aac05ae1675d0985fe412db93937ea22f42a018cea033c5611d54971e1d035fff,0xc23af75a3e9b7f215c29a890aea58540f75c126c0f6068d8eda70588c255b32a4ca2aa76237db94123b3d982b7105fc0bc2930f5d98588d9154db179f9ac850044927b822d6814e7140b8108279f60d000e31e7f64482ca1733f951f4ee0571eb57f7dcbe38bdaa2066f8b78d8ac7b26440b3b84e41d80a80beeece04718c07cf77bcfaa3d1979fe2297d089238c19ad134e84603f2f64d1b6e4869eef6576704e943c89e3993a9c254b613568897884c9b8b039bf0b0f224cd6918a14f47066a725713e7c155df823ef09a36ba83e48ea45268f6af87720b1d750e2065f70776d6455d0e854eca55021f7ba00d8e8126a4d0febbf40fcf424dffc73497a3c50a305d6c827d15b72985a767148408e38686d950a5cf1444c27c97741b475757f6074c93986c8eed8fa1b8bce6f6a886df096781661d7c6b120c9159ec7d172e73a4579310777966a4cf5af3ad3693732fd335312e47c5bf7a02e7fa0ea97e3df7e09921ac02dcedc7a8cd37240282c64f71053ccb05685a0ba37e7012d12cb6f24f653029dfa2e8f4afcd8f65b312085a7f1f81d5929982b0de67c0d42886e4bb7074d1e993dabe924529b2fffa6a18697e4f9d0908707263421e85b7dd02773a729be2a341f22620d747b4616960775d706a0e5b3f2be4e474b81085d53a6efb9e4693097e7296b37d1726461e9efa8d943ddd9a07d67998924aab75b2130f498c025790ca0241aac1a7529aa0c2ece7601d9564d0e0ac72211768b1852e4ac5c1d7dd626afacd8962035fff]),z 0x2592d04cc2f07ee2085d18a5d0815dd8aded586d6cdc973ef1744b7a048284b249d12f1e14402b3a9c5a7436363b3cb65c8d4008fc6749973726e659185e64662b73e3b62742502dec9007902ff5f15da78b2940f4edabda0b608ad2e54d7a9bc5393dca38d2b97cbbef85a1ded09cf603e2dbe720bd8f0fb2ee2ee2916ff99c11c6fc45001dbfb62ec3c68b2bbd3f2d4239a4e4f34c7a8dd5c18073e658150a590432ab872f0fc85bd8bf30cbee36e86f2d9c179935b90fb584a35ab6a71fcb66c442b8b2849fca24733122ab680670b1e7ff20a6e46de328cbea32d732f7d64b89dc70cb5a320bd179639680a8bb1b3efe6b09b370a3b34446ecba3271538855a09aedf2d6521180b947bd5c565eb61ab72c636bf0984b3cf55b,z 0x59acd05e05530d8c82552ad4d256d83ae2f2ca98bb91148a92951db43622e9a70c633af47010f6d26d1324274d6cce1fb5f03f1c8e44e52395df8b76d0862bd7c4c2d6cbe60b9940c2d8b34ff72e3c2b0fce9b72663d08bc4df4cafef5de63adecc68e7cb8d0077fdc17f41d54232477ad1d769f8f6455b8efff1b29c6d28a92a6bcafb5bb4a83cc9dcc7c71402af3beb92db03e7759fbed59bcc82ff496471334a009574f4d1f2da21d3a1ee90a8d1180b,z 0x2e282bd924b20fad69e9fcecadbb60945e47ee2bac56925113926832e1bce8d1d86684891f2433eba84b4838dde62f56b93f12b9c852afd0c457280e39581c1e939772131a81390e214a3c26e71d918984b9acdf1bde8227077df3b2e3e9de47d6901ba888f28ae2b5e3994372c900e2b16bcafc65dde17c547f2771c8b458cfc0d791586ae4f86129f2ae9f68913190bcec8b04a8b2bf124038d488da26a998e8f64752deb5bdfdcc63fd0fd3df7410b,z 0x238d7ef72cdb7a322f9189413b81898e70eeae446b113ec6f4d0250e79bb0abbee042556b87ff65c0abc952bed3cde183b4a3e3c4e128527f2f84090f2222ca60d0ce4736d24a8096024c9925715ca25d4e08103d8e9be9428729ab2875de0c5e6472ba808a35a6b0bbb746533ed30988dbc008ff4f21b53f4bc594accd78c206652fbda22d710b,z 0x46c742410094c8f5cbc934e32744f930242647f5c20c570685e06742092936cdec2798952f81b4e4ee139b258b5c854f316e1383d5612113c2bc7e162e651ed4056e8a4628006dbcd79cc82bbd16a06936b78a0c43e746f514de190ff34059889aca35e44d87b3b285ea431cb51b6af1eb6cbc3ff90999656dcbc3b10013e8144a946ae495851e48efdd08c17639b8f22d8d8b3aaaa91156b2935c3519e89827812e2a93e4e7af797977617,z 0x9762b83910561cdf5147e850cae7e344aa858cfeecce9c37799934597b10eee7f5f920cd6effb186d20fca0956dffb72a4e664f2e4af5e5e3258534bd799bae4e3a0b34ede7fbea47ba0809f4ff88163f5f6eb37efcd189626daa887085cca82c500c91ab27e675a50dfe6664594be9d03fc6d7dbf2ff82acfc2e83894305f19c8539b2f67a93ad6bf125bb0279c3fe4cf106673c0fd9bc9e290b,z 0x534e1c276e03a6b2555eb9377d94573b8c1d5740663f3bb2b35f21647c70bbb9a0df76c14836343438976245cbefbb284c9a950f1cb9a11ab45243f577a2a0dcfbbe79c837233b3b92948425cca04fd38257ab916b2515713a957739abfbd0a9f27172232649f92665db719500ec623050e9aa3d52468d65977e5384703d2ee829ef21ae0c0ec61eef0b96304e6f50ed6e74fe776c5d5bb40a7b8427d8cf343dd122f9f113ee98886a1bdcabaabfaae58df5b26b0f4b615dcf19f2d0bc2ab80301e41517]
def cert16 : List (ℕ × List ℕ) := [z 0x1ca84249cf4a87f1abdb9c633b25694a0af378c9254bf276f7081195bc0d5a987ff480ac9f03038b254ecf288141da28b0bc814f5eb4c04ea0aba5ebda3e25735512355084d5421c23bbf438bcb835bc7bbe895e3e19055fb4a49e9ca2ef50c29c9270d046f428ea1618edd18d8e82a4a3d0072e6aff7584a5f96a2630d188893eeb5da48ea834c553c02a0b,z 0x379d5dacca5715cce550d9bd4fb62a1cf298e45cdf9ceb1c0509d7982f2774a21a6ba7376ffc7f749775064d6c6722a61edad38b62713ee003bd409c5c0be73bdc68253c1160f1172189488e2240898b7d6da5670a226da2e1d8ea8d616dd464c1dd695d03221c9efc75aa910509db64f03df0b8a3b7818ff630395949a138571f7f8ffa124228014f75f83c23f8833c0b6e285f5f74bfa9b106e0e03e2e5c097730c4359c3f113dc13e877357d5493285a8b38cbd1867f13d59af498f8b4228e9c7ff361b38d7dc90ce609ee028698b6b553e8e812a32012eb7044a27c06e7a72725abd5521944c2d8e9d422e4102869dc4b6442a966f15da78800d1f4635a640537fd8c3fbad2e6e8cf9d3d30027d4683b1570c7027d3,z 0x2d419051d4f85ad87ff6753fcb2ce8ca6eee92f41eb03b4e2940d0e47e6821f9be8cde4d6f55c535733605358fa971773d2e398f21996bb4b0fb9ab0a84e1ff99d185cef84506c2f86eb4d7027fa4e8b8b227faccda7b5a35236bef0caa6d3844d23ef17dcedb83f731856e45b34faf1fa572b9e7f15a3e7b62eb53dcd615a483a03d35dca149f5e88e53abca70b2746635a69dc4103ee12c8fb4a294dcfbd5dee0c1ba5b2fa6e1972b4cb8096384eb94a9e2214e7133825ad77fc12e8cefa7693ed9cc0704c4dcd52c847ca70c80df529020897f692f4512b2465c8c1196c9184f3acfeb,(2,[0xc4d18fc50a677d470f6a689ebf9ec2818b1201084589c6ae31e5eaa276ee0c86d28b2089bc69294f92a8c21426735698ae669c468a5f2ced28ae9f6b700b67394399438ea8dfe5bd4d928c912c9328ec4438c20780d25fcea776441bc437f143805f26cd63a152af03e5c6a568a526546a6677639b37e086b8ceffb7eaa333c2b08e5c64dee520b3a8c5ca2332438c118a80316bd7850e27564a0b39ea9a97e1229eb79552074a808f5659b48ebb67441d2617e251c93ab6b6bf11f25364a2bd3b3f29ab5ae47bd5d5bc1145a96d1f2b9488c7bca40c2d3084a6f3945d584ef70f32e9310e609f2ad670f872c653179e25b4fbccdfbc11722f5761f400c34b9d331717ed309c4bf2b8db3f74b5f48bbb32c50877c6e7740235f4bd861fa7b9ada543bd2e919ae0b3582ad81b8bc2161440b7d146e676981f131ac1b82357bc78f92cdcc850d8cdab845510c1e8dbd927fbdd2c2928898158ea4272ed631191722495809545acff6a0f41664081355e0a7057070a5b6f351ff98396c3d0142825417385faf2367ead77e86d23098f5e24cd84d53c01a605d6d8517e6491dbe80a5fe722a6baa179f046a29a11ccd5da243f212eb7,0x180fb862581c3289a6e4107ad8793d7b57fbb2c9b3b02eec03f084396a11b7e7e3ba833844062d2cb3044c340a6f7d3d27591adb0f8698468a7c52506972dee222bda67bbe251190de183c2ea3e69e7220220a958163550a71b0b4216317b96a52483d56c4e28b58a4e9c2980a161b2590007846120f3e15260d077b06c27a4afb33cf08b4adf7191a652e28917e5ab67bdf9afd79e7494539357eb829df1a7bf6c7f0f1d3897838bbbff5685bf50c222d3b90d0c94df8b92d80dc20701657f3f172a755de44051ecf49b6ecfde367e440d7c1a50ae35c0e9a6d1fc2866f985c517b4054f9f103d1821b3b420b484a9c3628d1edc35376b2a0ada58f924bb2d361f91a81600f15cc4e6f3e75b913b1e40db9daf029963dced20587b22ace4ea6eb8a17d8661a6f756c3a4a6a2bc73e1728c7544af8d60dad796e999af7e5a912c909952cb77659e43a0b4bd11b89a34035b029c063dd6f3d814f402ca2208cda64fff,0x3468891e5d9d6e86edff91446d452b6cf837ba66fcccc997c6616ed69eab0438a15701c259f16019f843ace41ed24cc151b4200454333022a2479771fffd6965813a1e2ba3e883c6f221db5fd4a7a2473123d492d4326d98dd1942a79ae5a60fe9158e025953749dd1dd3e5d8da0c8bf8f4a3e6aa783ee22633e12bd3c3fce6c369031c1fcd0078fe04d0b8dcd56cff54218c863d3cd5ebb9561f603c8e1b11368d917ecd17a615f723311080dd9598b9a0719433edd1eaf9b37a82e4081c2c70bb9b76ebf936f92d26995e786da3f77b68797e7150870309d89baa39c662b6bbe1e64c7f7c13be1a4e0f67efc3778d8cf6ba0b88a8dc3af05f777ac825b328509bad9cba4f365b4f10a5fc1edc8d8adcfb83c8e154c6ffeeb63bc5b48de5915d47e549ef8e395449d527c75df09badc31d26244a48c0c547ca20b40e413f,0x172d22982cd037d9acd54373097ccc36232aba1d1c89f7b8ebb1be1a798b76a9720f1d98739b610e9d02d8cab538f14f66064b5a2f4bb6749e09343362fca9da229d660262773019e4f8d120368dcedc2080cc2986af07771c5]),z 0x127268178686f0984f89f365aea576633ca5318f3fccaf724984e76be6d10210be9821e5b34160c12d5772794d93d192b8e6f6952c66280eaeeacd7c84c7231e8085145a93470e3b3eda934de4b74ba515704aa109fa5f9fc903363ee8e5bb9cd3e455bb100f0cb4f15e82a9769f5e84015f7441536f5c46f8aa14fc27de32982be3e2d7acf21673df0a2be462796b3e339ec374066046a38568e75d7ed3f4d433f52f068334d17df7430859d9922716cecaeca7fbc02ba33082dcda492b,z 0x1c0adae8776422f42f5d0278187baae03a6af13f501b89ba798d90ff7aff94d20c13784f6bb5464535b5f5f00d3b23c47be272410881f95a6dbcae5cad906ad79ea02113a15ec85df42f508152e3abd6a986be2b58bfe13a92eef3ac2540c5451fe5abf0b9ad6f942ebbad69cb272b7ca35ff1ece654091325693644fc86a11c48f0dec4ed6452559a7cb8f3,z 0xa16f794f80caf0ea03162ac66a60f305f93e12b62151cf84dab9b9b94266f9545d5994c227a8a852e54f65ecbcbb8f836a8c2dfb4903c241cc530511dd7a2ce2ad0d7836eaa38b92c4b49c770c39ce02d3272d5aeb56b3b974af6fad199f079533f21ee2b915f883188d885e3d2734abdf662cd573b5e21994ce5a10ee7defacaee2d003cdcb64b83e5fef0697bb507beede5372f92fb58794b0db2fc879b005c5c442746f2ccc84ab80ad7e895f6632d1f65519d1b7c61f0697687d2368fc3761a6f7f534a010f74997484d76b5d01b29d50ee83be5f371536091914ecea77bacd2f0bf8c33469296ebd4f9784cf4fb824bde8681f778eaceac9ac97ad84a750517cd1eee27f2d76a9e5348896cf7df66b9eadc4b04afa17374b21d23a7d3a3b23b3c84f04f10a2a35d10bacb15baac912c212a01aaf1666b4d363b5765f4062dc3,z 0x3f6a979e687fc8e8c39509ba7f62eee058821d17795923723366ea94e728790725bf61065b6063f05abc1e5ff931d26164057a7c4163f8ab6632502f6c707563a44db7638363dddf00ca757ab6f6a3f2909c519c1f24c7e9b8d2d04f6e8e172bc22183e0cd857c425383ddfb6b4b400b3887ba882b25bd20fab9057f2315d88a4b399356c74e5ba922e5a98df193,z 0x20c14877457e0d95954166aed343b0366e185b52428587938525caef35b32583eb07a656ef710b28bd9f54a8f3caae7eef0ad0d7fd76264fdc0f86da36e40bd51994a87af5645832eb139013ef023e04f155ea7101f835b467e3ff116582ffbac0cd646d363b932bbeaf3350aab0a6be56f500c4433b84b1c90665763d58dc7483f39803817aae648b403bc19d3,z 0x3f31aabf49e48aea0ff1afc985d7f8ed8f367052f33d4937bef047f676596bde482a129ed12c7f3fe6e88d598ccb51215ec346f30225b24d4829f8f38c99c118d67b8e5702d1ffa1dc938707299830db38baa5a7105e8211a7aab43daf7be788d47b5ff1c428bdcd6d420d44410d5ff499e4600652021c4b4f863407222592bab065244cede1d5c54f59c9830207cbccc60181be3e5589076812d3dfeef39a3b786b4d8bbb3001cfdec6a5c143d01e3a17d6bcc04d7665b63010aa80f97b2f4d59bdbd59ab9140906479f3847392155d34aa59ef48e974f476abf70c366ebcfe756890439fe197c91f6dbe540b8173d89c7849082059fb59a64aea6e5962b91e7c9c77f8cf64f295df5c25822502ae161ec85b5badc14713664a55af6649c1dad5b8de77f92faf3d3c5c737c1106fa611e62ef9df86c0183ba210d8a5f315f787f0c864f7d21a5e5991fd1d21cfae57f6b9e4a7e7d2edeeed130353ec577fd275850e6b407829054314147ac623a7698578caf9db6b6ad998cf86081d4ac742ac1968c7e441b1730b1412b72cad8475cfcd9c71fa39d8a5eee7c8b,z 0x6f53cad8e88e7b54a24007b58049b11e1430ee4dff85508be6e1fa7518491b3c8f8b7a37b56ba317fe1c708fbfffb9e8203505bd8aeb24d6bf3a9ca2026d1c70884d9b10ab2057215e1f34e7aa5181fdab601c72b13a12df10e51bfd115ec56b91ede77fe8b2988eb4879701886b36f7b553484ae5dd0ade251fd8d9f2d323ed09c12928d8cb396bf27074d16231074acfd410f7fa613657e38e04d26e62dc2d937677d28f4b078c723e8beeeb2256f6077823a51e7b5565ffa97a8aadc0cf23df4aacc3a2ea38f51ca188d56cd5132425b9c79b91f8829df4ba45699259eb0d11ae6157a17f41d807c37f90525e3b30a89e4b56f33,z 0x6176e251985df20ae62496e8a3d527ce70539be1a25e03cd081140ab1a7126434e22a24e7ddaee6607d80fa11e148fcfbd2d23a2fd505089f1171c66ffea6ed6ded1d8ead6c630d0e5fa70c68d8fe3091ab91885ad705b1962acfd1f8bab4f7f38b7d19afe08552ff6a84b4de44fbe30efd26dad49e87d1db29e359d9747726897485453eab9e5dcf2483962c8a28b9a98b43988f3c34b26aced193e03bde620d4119493ad3a8290d440b62e8106a6b5d8c423ca1845364b366cbafedf136ea1d9300575a57ad0fc54d335cbd0907eb1b1f3d101ca45778550aadc5f425662cfbe15146bbf73ee9425d09428b992697a37955d39a0f3fc0a803b88e375cb824645fbc626d2ac1a91a6dade71e645f5a95790c09975930a8bf292a3e46d0facaac15dc5e8f8e84beb01ec96687742ce9f962162a0684c46072ee96e66aa9ecf7a9d963e6b01f359b,z 0x6d131b861d0a5e0474e07d911df0b94eb3319309cea64518b720dade8b6ed1fca1c84aef2148984490d33c9fc15bdf10c6355678c54ea1729bcceab82a18333fc782f6aa89076779684e3d4888b144e0562173f611ebc3348cc676fe55c5dc4ad0025b6e01cb2f36bfb62e26464456ea4ca9ccb6efb4ec6e2959374f7a1078baf5fa95cb32ff5fbf48a2f9c3ffbb2e797d17e992eee7267c4c27e40940757ba790304a989f393a785e102ba26a57767bbbb16620132952574009bc2709dd4d97b5ea29fe9d42c028b8ed6f9abf30f1ab808476b60b99e9a150d8a91f52938ce6cd2e6299aced03b156ab4e124871c46c46cf15f960fcd5c461aceb2bfee39ddd4bc7d979e5a44fb1d7b,z 0x985ba803ac9409428a779509b8df76a3f18ab26bf0236c80eda66892008a41894ddfe193c7e2cb1df1474b6277afa0cd9ea1a9776d10fa8b08385c365e4d367126887d227fae242500aa23770cdf6d5132ecd10dced83004b1b7c3d4686266c02f2e29e38284b8ede45830618f82e18d69bde39a2c5a999109003494f55f3d6f7335d1cad70a74b62a7829e9bdca509ef0f7ebaf2e9271502e4a4a3eaf1b8e702966c01c2602ef431c396701772c82273914d3d5c0aa5d2f4f9676ad00e706a30fb186d96504d002a003db73f4f35be2a7da646c1484e8035d66a6580fdc7e93dc2b,z 0x16f131020fc05f83e5c7edea4c4e4110bb14fcc179e11a2323366f8914c2d2aae784e1b33a4651f623b0ddad39a0eaf89e0d9682ac6836f2403bc46ad21e81b0148b7832edaf8e98dfc4c690b815dc2dfbdd56447bec16e338aa95045548c3c07d27b6e5797f5f5e8c14ad94b7714f565e2ef288ed554f470c03da3879f40aa5ffcfa44336bcc0209273eb08e1fa36fc994c5c2252333d65b680f50366e563a9ad199037140aafe428cbb5006e287c3dad40a2be0b6de813ca9b,z 0x275af2da7e28abcdc65f22c8b4a138338f2049f6d5e62de241e05691c7e85f95aabe6719975931e0dac31b36eeb8bf1f6b3f1fb077cb06651ce4fdccc23f2080dd334a10cdb3424e57a8d67df2e8fdc77f51ef3629994ac4789a32511189c23057d967fe13e441d93841c9751a53c94a0c2359d95f936a2f64110b9f6a5897f9b6058cc71939b0eb876448decccc29b9d44f2c210222374bfe776ff856459b6013ca13,z 0x1dfbe7c4974bb1896012b2c499dcf20dfb8f6eff0241b2e2fef30e670fcbb493431a17bbfb5877bd2def6859ee7d2205cf594dfc182b2717f6492a8103dc00b5afe369d128fb18cb302b8fcd5d35780da8958d5c67c9d14b281267f4b98c22ac5f9439aed7ca14b98b9a39a232e09453d517656b7e393aa200dbabacfc8e64fe4595597e1f78d8704198f261e80b8ee6bdc5ceed971c9b0db6692d9966db07492f4b314bde6d8ba0bc469950ea9f4002e5a2317c5596d537a519ab612dc18f6647524a4cb70b,z 0x8785fbf2b4ecce2b6e1671ca302a8f16e3678b534efe6b5a77d33abd4753298eccf24278e8663a5256777afba08262770bfa4e2508fe9a35a3e0e9feb5ae09d60220fe2fda7dabef7047a053c4abe326afa71211284469a78d97a886a8428033577715363f4dce1c7611328b23c0b496fe177123a2ee1938b83e82791437772519ba376a270f37fea2dca6a42d2c36ee0d6a8128937d93c290c48153f5c6953d5e76fcd8f94eae1767a27bf21949a3,z 0x9d7624fc131d0cd8a50284b206ecc20e39c89a02189a27ca5f400319fc9b741ccb49a7a47436901ec9360e9d6dc92a011d596b1b91e611b7eebd087d71cfbe8f92679be71a2f9c199792bc6862506a0c1b5ccc4da39bb0bec0bea7b1b6f400b7a27d40f40add8490843252982f873d0b9a119e379aa23c250c52cf4580fba31c0cd8c92f99cae48b8def32488fb95d8c0012f8ddb0a6af102a6502e4e06b58d80067887bd21d0d38ca9483a3167b24f8e1cdbc48fbdb1ee648f7bc0e4b97ed581d58bbea8d70b,z 0x1a0b7b27dcd0e0f5f5f99fd5b7350261f4f7364e568231f1d2edbfe51d02f92c53c72b1b0904eaabdd85aac402570b89635d69bd0cd89f649f6c98acfd27a94d034c1ddbd4ffea68f4cb0a6100c78abcc5253ed61f8a472b6376392bacf53c4a912ef8d02ce2ffeb53355f677002fbd83dfdb4a472da05e430beaf5434dc54d0e4eef3edb3ea8ae4ba5da0b1ca417e5a776d1eff564b32e34cbd957ec3614c4660f0a5510493e3f9e842b03a20760d96ca3fb1cbaa97d01bbb772065daaa61d0b091af79191410a3]

set_option maxHeartbeats 0 in lemma c0 : chkR 0 lev0 lev1 cert0 0 lev0.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c1 : chkR 1 lev1 lev2 cert1 0 lev1.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c2 : chkR 2 lev2 lev3 cert2 0 lev2.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c3 : chkR 3 lev3 lev4 cert3 0 lev3.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c4 : chkR 4 lev4 lev5 cert4 0 lev4.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c5 : chkR 5 lev5 lev6 cert5 0 lev5.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c6 : chkR 6 lev6 lev7 cert6 0 lev6.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c7 : chkR 7 lev7 lev8 cert7 0 lev7.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c8 : chkR 8 lev8 lev9 cert8 0 lev8.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c9 : chkR 9 lev9 lev10 cert9 0 lev9.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c10 : chkR 10 lev10 lev11 cert10 0 lev10.length=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c11 : chkR 11 lev11 lev12 cert11 0 lev11.length=true := by decide +kernel
abbrev r12 (a b : ℕ) := chkR 12 lev12 lev13 cert12 a b
set_option maxHeartbeats 0 in lemma c12_0 : r12 0 49=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c12_1 : r12 49 24=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c12_2 : r12 73 36=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c12_3 : r12 109 1=true := by decide +kernel
lemma c12 : r12 0 lev12.length=true := by rw [show lev12.length=110 by decide +kernel]; exact chkRa 110 (chkRa 109 (chkRa 73 (c12_0) c12_1) c12_2) c12_3
abbrev r13 (a b : ℕ) := chkR 13 lev13 lev14 cert13 a b
set_option maxHeartbeats 0 in lemma c13_0 : r13 0 34=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_1 : r13 34 28=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_2 : r13 62 21=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_3 : r13 83 31=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_4 : r13 114 12=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_5 : r13 126 12=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_6 : r13 138 23=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_7 : r13 161 16=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_8 : r13 177 21=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c13_9 : r13 198 3=true := by decide +kernel
lemma c13 : r13 0 lev13.length=true := by rw [show lev13.length=201 by decide +kernel]; exact chkRa 201 (chkRa 198 (chkRa 177 (chkRa 161 (chkRa 138 (chkRa 126 (chkRa 114 (chkRa 83 (chkRa 62 (c13_0) c13_1) c13_2) c13_3) c13_4) c13_5) c13_6) c13_7) c13_8) c13_9
abbrev r14 (a b : ℕ) := chkR 14 lev14 lev15 cert14 a b
set_option maxHeartbeats 0 in lemma c14_0 : r14 0 20=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_1 : r14 20 19=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_2 : r14 39 14=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_3 : r14 53 16=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_4 : r14 69 13=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_5 : r14 82 21=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_6 : r14 103 14=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_7 : r14 117 18=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_8 : r14 135 17=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_9 : r14 152 14=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_10 : r14 166 8=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_11 : r14 174 10=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_12 : r14 184 17=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_13 : r14 201 15=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_14 : r14 216 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_15 : r14 227 8=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_16 : r14 235 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_17 : r14 246 14=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_18 : r14 260 18=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_19 : r14 278 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_20 : r14 289 18=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c14_21 : r14 307 12=true := by decide +kernel
lemma c14 : r14 0 lev14.length=true := by rw [show lev14.length=319 by decide +kernel]; exact chkRa 319 (chkRa 307 (chkRa 289 (chkRa 278 (chkRa 260 (chkRa 246 (chkRa 235 (chkRa 227 (chkRa 216 (chkRa 201 (chkRa 184 (chkRa 174 (chkRa 166 (chkRa 152 (chkRa 135 (chkRa 117 (chkRa 103 (chkRa 82 (chkRa 69 (chkRa 53 (chkRa 39 (c14_0) c14_1) c14_2) c14_3) c14_4) c14_5) c14_6) c14_7) c14_8) c14_9) c14_10) c14_11) c14_12) c14_13) c14_14) c14_15) c14_16) c14_17) c14_18) c14_19) c14_20) c14_21
abbrev r15 (a b : ℕ) := chkR 15 lev15 lev16 cert15 a b
set_option maxHeartbeats 0 in lemma c15_0 : r15 0 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_1 : r15 11 14=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_2 : r15 25 13=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_3 : r15 38 13=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_4 : r15 51 12=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_5 : r15 63 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_6 : r15 74 8=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_7 : r15 82 9=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_8 : r15 91 10=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_9 : r15 101 14=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_10 : r15 115 12=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_11 : r15 127 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_12 : r15 138 12=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_13 : r15 150 8=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_14 : r15 158 5=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_15 : r15 163 9=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_16 : r15 172 8=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c15_17 : r15 180 5=true := by decide +kernel
lemma c15 : r15 0 lev15.length=true := by rw [show lev15.length=185 by decide +kernel]; exact chkRa 185 (chkRa 180 (chkRa 172 (chkRa 163 (chkRa 158 (chkRa 150 (chkRa 138 (chkRa 127 (chkRa 115 (chkRa 101 (chkRa 91 (chkRa 82 (chkRa 74 (chkRa 63 (chkRa 51 (chkRa 38 (chkRa 25 (c15_0) c15_1) c15_2) c15_3) c15_4) c15_5) c15_6) c15_7) c15_8) c15_9) c15_10) c15_11) c15_12) c15_13) c15_14) c15_15) c15_16) c15_17
abbrev r16 (a b : ℕ) := chkR 16 lev16 lev17 cert16 a b
set_option maxHeartbeats 0 in lemma c16_0 : r16 0 8=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c16_1 : r16 8 11=true := by decide +kernel
set_option maxHeartbeats 0 in lemma c16_2 : r16 19 1=true := by decide +kernel
lemma c16 : r16 0 lev16.length=true := by rw [show lev16.length=20 by decide +kernel]; exact chkRa 20 (chkRa 19 (c16_0) c16_1) c16_2

def levAt : ℕ → List ℕ
  | 0 => lev0 | 1 => lev1 | 2 => lev2 | 3 => lev3 | 4 => lev4 | 5 => lev5
  | 6 => lev6 | 7 => lev7 | 8 => lev8 | 9 => lev9 | 10 => lev10 | 11 => lev11
  | 12 => lev12 | 13 => lev13 | 14 => lev14 | 15 => lev15 | 16 => lev16 | _ => []

lemma s17 : ∀ M ∈ lev17, sOK 17 M = true := fun _ h => absurd h List.not_mem_nil

theorem t9_all : ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 → T9 ⊑ Cᶜ := by
  apply covers_mindeg levAt (by decide) rfl
  intro k hk; interval_cases k
  · exact lvGd (by omega) c0 (symCR c1) rfl rfl
  · exact lvGd (by omega) c1 (symCR c2) rfl rfl
  · exact lvGd (by omega) c2 (symCR c3) rfl rfl
  · exact lvGd (by omega) c3 (symCR c4) rfl rfl
  · exact lvGd (by omega) c4 (symCR c5) rfl rfl
  · exact lvGd (by omega) c5 (symCR c6) rfl rfl
  · exact lvGd (by omega) c6 (symCR c7) rfl rfl
  · exact lvGd (by omega) c7 (symCR c8) rfl rfl
  · exact lvGd (by omega) c8 (symCR c9) rfl rfl
  · exact lvGd (by omega) c9 (symCR c10) rfl rfl
  · exact lvGd (by omega) c10 (symCR c11) rfl rfl
  · exact lvGd (by omega) c11 (symCR c12) rfl rfl
  · exact lvGd (by omega) c12 (symCR c13) rfl rfl
  · exact lvGd (by omega) c13 (symCR c14) rfl rfl
  · exact lvGd (by omega) c14 (symCR c15) rfl rfl
  · exact lvGd (by omega) c15 (symCR c16) rfl rfl
  · exact lvGd (by omega) c16 s17 rfl rfl

end

end Erdos1182T9Cert

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1.H1 := by
  intro C hcf
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp (Erdos1182T9Cert.t9_all C hcf)
  refine ⟨f, fun i j hij hbit => ?_⟩
  have hadj : Erdos1182T9Cert.T9.Adj i j := by
    refine ⟨ne_of_lt hij, ?_⟩
    rw [min_eq_left hij.le, max_eq_right hij.le]
    exact hbit
  exact (hf hadj).2
