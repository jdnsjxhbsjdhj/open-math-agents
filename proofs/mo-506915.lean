import OMAStatements.S_mo_506915
open OMA.S_mo_506915 MvPolynomial
namespace BloomGreen
universe u v w
variable {k:Type u} [Field k] {A:Type v} [CommRing A] [HopfAlgebra k A]
lemma rep_sum {M N:MatrixModel A} (hM:IsRepresentation k M)
    (hN:IsRepresentation k N):IsRepresentation k (directSum M N):=by
  let e:Fin (M.1 + N.1) ≃ Fin M.1 ⊕ Fin N.1:=finSumFinEquiv.symm
  let B:=Matrix.fromBlocks M.2 0 0 N.2
  constructor
  · intro i j
    change Coalgebra.counit (R:=k) (B (e i) (e j)) = if i = j then 1 else 0
    have hb:∀ a b,Coalgebra.counit (R:=k) (B a b) = if a = b then 1 else 0:=by
      rintro (a | a) (b | b) <;> simp [B,hM.1,hN.1]
    simp only [hb]
    by_cases hij:i = j
    · have he:e i = e j:=e.injective.eq_iff.mpr hij
      simp [he,hij]
    · have he:e i ≠ e j:=fun h => hij (e.injective h)
      simp [he,hij]
  · intro i j
    change Coalgebra.comul (R:=k) (B (e i) (e j)) =
      ∑ l,TensorProduct.tmul k (B (e i) (e l)) (B (e l) (e j))
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply,Fintype.sum_sum_type]
    cases e i <;> cases e j <;> simp [B,hM.2,hN.2]
lemma iso_dim {M N:MatrixModel A} (h:IsIsomorphic k M N):M.1 = N.1:=by
  obtain ⟨e,_⟩:=h
  simpa only [Fintype.card_fin] using Fintype.card_congr e
lemma empty_sum {M:MatrixModel A} (h:M.1 = 0):directSum M M = M:=by
  obtain ⟨n,B⟩:=M
  change n = 0 at h
  subst n
  exact Sigma.ext rfl (heq_of_eq (by
    ext i
    exact Fin.elim0 i))
section Presentation
variable {R:Type w} [CommRing R]
def Respects (k:Type u) [Field k] {A:Type v} [CommRing A] [HopfAlgebra k A]
    (q:MvPolynomial (MatrixModel A) ℤ →+* R):Prop :=
  ∀ p ∈ relations (A:=A) k,q p = 0
variable {q:MvPolynomial (MatrixModel A) ℤ →+* R}
lemma rel_invalid (hq:Respects k q) {M:MatrixModel A} (h:¬ IsRepresentation k M) :
    q (X M) = 0 :=
  hq _ (Or.inl ⟨M,h,rfl⟩)
lemma rel_iso (hq:Respects k q) {M N:MatrixModel A} (hM:IsRepresentation k M)
    (hN:IsRepresentation k N) (e:IsIsomorphic k M N):q (X M) = q (X N):=by
  have h:=hq (X M - X N) (Or.inr (Or.inl ⟨M,N,hM,hN,e,rfl⟩))
  rwa [map_sub,sub_eq_zero] at h
lemma rel_sum (hq:Respects k q) {M N:MatrixModel A} (hM:IsRepresentation k M)
    (hN:IsRepresentation k N):q (X (directSum M N)) = q (X M) + q (X N):=by
  have h:=hq (X (directSum M N) - X M - X N)
    (Or.inr (Or.inr (Or.inl ⟨M,N,hM,hN,rfl⟩)))
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add] at h
  exact h.trans (add_comm _ _)
lemma rel_empty (hq:Respects k q) {M:MatrixModel A} (hM:IsRepresentation k M)
    (h:M.1 = 0):q (X M) = 0:=by
  have h':=rel_sum hq hM hM
  rw [empty_sum h] at h'
  exact add_left_cancel (h'.symm.trans (add_zero _).symm)
lemma induction_rep {P:MatrixModel A → Prop}
    (hzero:∀ M,IsRepresentation k M → M.1 = 0 → P M)
    (hind:∀ M,IsIndecomposable k M → P M)
    (hsum:∀ M U V,IsRepresentation k M → IsRepresentation k U → IsRepresentation k V →
      IsIsomorphic k M (directSum U V) → P U → P V → P M)
    (M:MatrixModel A) (hM:IsRepresentation k M):P M:=by
  suffices ∀ n:ℕ,∀ T:MatrixModel A,T.1 < n → IsRepresentation k T → P T from
    this (M.1 + 1) M (Nat.lt_succ_self _) hM
  intro n
  induction n with
  | zero => exact fun T ht => (Nat.not_lt_zero T.1 ht).elim
  | succ n ih =>
    intro T ht hr
    by_cases hz:T.1 = 0
    · exact hzero _ hr hz
    by_cases hi:IsIndecomposable k T
    · exact hind _ hi
    have hd:∃ U V:MatrixModel A,IsRepresentation k U ∧ IsRepresentation k V ∧
        0 < U.1 ∧ 0 < V.1 ∧ IsIsomorphic k T (directSum U V):=by
      by_contra h
      exact hi ⟨hr,Nat.pos_of_ne_zero hz,h⟩
    obtain ⟨U,V,hu,hv,hu',hv',he⟩:=hd
    have he':T.1 = U.1 + V.1:=iso_dim he
    exact hsum _ _ _ hr hu hv he (ih U (by omega) hu) (ih V (by omega) hv)
lemma generated_by_representatives (hq:Respects k q)
    (s:Finset (MatrixModel A)) (hs:∀ N ∈ s,IsIndecomposable k N)
    (hc:∀ M,IsIndecomposable k M → ∃ N ∈ s,IsIsomorphic k M N)
    (S:Submodule ℤ R) (hm:∀ M ∈ s,q (X M) ∈ S) (M:MatrixModel A) :
    q (X M) ∈ S:=by
  by_cases hM:IsRepresentation k M
  · refine induction_rep (P:=fun T => q (X T) ∈ S) ?_ ?_ ?_ M hM
    · intro T ht hz
      rw [rel_empty hq ht hz]
      exact S.zero_mem
    · intro T ht
      obtain ⟨N,hn,he⟩:=hc T ht
      rw [rel_iso hq ht.1 (hs N hn).1 he]
      exact hm N hn
    · intro T U V ht hu hv he hU hV
      rw [rel_iso hq ht (rep_sum hu hv) he,rel_sum hq hu hv]
      exact S.add_mem hU hV
  · rw [rel_invalid hq hM]
    exact S.zero_mem
lemma finite_of_list (hq:Respects k q) (surj:Function.Surjective q)
    (hf:HasFiniteRepresentationType k A):Algebra.FiniteType ℤ R:=by
  classical
  obtain ⟨s,hs,hc⟩:=hf
  let t:=s.image (fun M => q (X M))
  let S:=Algebra.adjoin ℤ (t:Set R)
  have hm:∀ M ∈ s,q (X M) ∈ S:=by
    intro M hM
    exact Algebra.subset_adjoin (show q (X M) ∈ t from Finset.mem_image.mpr ⟨M,hM,rfl⟩)
  refine ⟨⟨t,Algebra.eq_top_iff.mpr ?_⟩⟩
  intro x
  obtain ⟨p,rfl⟩:=surj x
  change q p ∈ S
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.hom_C]
    exact S.intCast_mem a
  | add p r hp hr =>
    rw [map_add]
    exact S.add_mem hp hr
  | mul_X p M hp =>
    rw [map_mul]
    exact S.mul_mem hp (generated_by_representatives hq s hs hc S.toSubmodule hm M)
lemma quotient_respects (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Respects k (Ideal.Quotient.mk (Ideal.span (relations (A:=A) k))):=by
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
theorem finite_type_of_rep_finite (h:HasFiniteRepresentationType k A) :
    Algebra.FiniteType ℤ (GreenRing k A) :=
  finite_of_list (quotient_respects k A) Ideal.Quotient.mk_surjective h
end Presentation
abbrev unitModel : MatrixModel A := ⟨1,1⟩
section Tensor
def pIdx (M N:MatrixModel A) :
    Fin M.1 × Fin N.1 ≃ Fin (tensor M N).1:=finProdFinEquiv
def sumIndex (M N:MatrixModel A) :
    Fin M.1 ⊕ Fin N.1 ≃ Fin (directSum M N).1:=finSumFinEquiv
lemma tensor_at (M N:MatrixModel A) (i j:Fin M.1) (a b:Fin N.1) :
    (tensor M N).2 (pIdx M N (i,a)) (pIdx M N (j,b)) =
      M.2 i j * N.2 a b:=by
  change Matrix.kronecker M.2 N.2 ((pIdx M N).symm (pIdx M N (i,a)))
    ((pIdx M N).symm (pIdx M N (j,b))) = _
  rewrite [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl
lemma sum_at (M N:MatrixModel A) (i j:Fin M.1 ⊕ Fin N.1) :
    (directSum M N).2 (sumIndex M N i) (sumIndex M N j) =
      Matrix.fromBlocks M.2 0 0 N.2 i j:=by
  change Matrix.fromBlocks M.2 0 0 N.2 ((sumIndex M N).symm (sumIndex M N i))
    ((sumIndex M N).symm (sumIndex M N j)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
lemma rep_unit:IsRepresentation k (unitModel (A:=A)):=by
  constructor
  · intro i j
    change Coalgebra.counit (R:=k) ((1:Matrix (Fin 1) (Fin 1) A) i j) = _
    have hij:i = j:=Subsingleton.elim (α:=Fin 1) i j
    subst j
    rw [Matrix.one_apply_eq,Bialgebra.counit_one,if_pos rfl]
  · intro i j
    change Coalgebra.comul (R:=k) ((1:Matrix (Fin 1) (Fin 1) A) i j) =
      ∑ l:Fin 1,TensorProduct.tmul k ((1:Matrix (Fin 1) (Fin 1) A) i l)
        ((1:Matrix (Fin 1) (Fin 1) A) l j)
    rw [Fintype.sum_unique,Subsingleton.elim (α:=Fin 1) i (default:Fin 1),
      Subsingleton.elim (α:=Fin 1) j (default:Fin 1),Matrix.one_apply_eq,Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
lemma rep_tensor {M N:MatrixModel A} (hM:IsRepresentation k M)
    (hN:IsRepresentation k N):IsRepresentation k (tensor M N):=by
  constructor
  · intro u v
    obtain ⟨⟨i,a⟩,rfl⟩:=(pIdx M N).surjective u
    obtain ⟨⟨j,b⟩,rfl⟩:=(pIdx M N).surjective v
    simp only [tensor_at,Bialgebra.counit_mul,hM.1,hN.1,(pIdx M N).injective.eq_iff,
      Prod.mk.injEq]
    by_cases hi:i = j <;> by_cases ha:a = b <;> simp [hi,ha]
  · intro u v
    obtain ⟨⟨i,a⟩,rfl⟩:=(pIdx M N).surjective u
    obtain ⟨⟨j,b⟩,rfl⟩:=(pIdx M N).surjective v
    rw [tensor_at,Bialgebra.comul_mul,hM.2,hN.2,← (pIdx M N).sum_comp,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,tensor_at]
lemma iso_reindexed {ι:Type*} {M N:MatrixModel A}
    (e:ι ≃ Fin M.1) (f:ι ≃ Fin N.1)
    (h:∀ i j,M.2 (e i) (e j) = N.2 (f i) (f j)):IsIsomorphic k M N:=by
  refine ⟨e.symm.trans f,1,?_⟩
  change (1:Matrix (Fin M.1) (Fin M.1) k).map (algebraMap k A) * M.2 =
    N.2.submatrix (e.symm.trans f) (e.symm.trans f) *
      (1:Matrix (Fin M.1) (Fin M.1) k).map (algebraMap k A)
  rw [Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
  ext i j
  simpa only [Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    using h (e.symm i) (e.symm j)
lemma iso_comm (M N:MatrixModel A):IsIsomorphic k (tensor M N) (tensor N M):=by
  refine iso_reindexed (pIdx M N)
    ((Equiv.prodComm _ _).trans (pIdx N M)) ?_
  rintro ⟨i,a⟩ ⟨j,b⟩
  change (tensor M N).2 (pIdx M N (i,a)) (pIdx M N (j,b)) =
    (tensor N M).2 (pIdx N M (a,i)) (pIdx N M (b,j))
  rw [tensor_at,tensor_at,mul_comm]
lemma iso_assoc (M N T:MatrixModel A) :
    IsIsomorphic k (tensor (tensor M N) T) (tensor M (tensor N T)):=by
  refine iso_reindexed
    ((Equiv.prodCongr (pIdx M N) (Equiv.refl _)).trans (pIdx (tensor M N) T))
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (pIdx N T)).trans (pIdx M (tensor N T)))) ?_
  rintro ⟨⟨i,a⟩,c⟩ ⟨⟨j,b⟩,d⟩
  change (tensor (tensor M N) T).2 (pIdx (tensor M N) T (pIdx M N (i,a),c))
      (pIdx (tensor M N) T (pIdx M N (j,b),d)) =
    (tensor M (tensor N T)).2 (pIdx M (tensor N T) (i,pIdx N T (a,c)))
      (pIdx M (tensor N T) (j,pIdx N T (b,d)))
  simp only [tensor_at,mul_assoc]
lemma iso_unit (M:MatrixModel A):IsIsomorphic k (tensor M unitModel) M:=by
  refine iso_reindexed (pIdx M unitModel) (Equiv.prodUnique _ (Fin 1)) ?_
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [tensor_at]
  change M.2 i j * (1:Matrix (Fin 1) (Fin 1) A) a b = M.2 i j
  have hab:a = b:=Subsingleton.elim (α:=Fin 1) a b
  subst b
  rw [Matrix.one_apply_eq,mul_one]
lemma iso_distrib (M N T:MatrixModel A) :
    IsIsomorphic k (tensor (directSum M N) T) (directSum (tensor M T) (tensor N T)):=by
  refine iso_reindexed
    ((Equiv.prodCongr (sumIndex M N) (Equiv.refl _)).trans (pIdx (directSum M N) T))
    ((Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumCongr (pIdx M T) (pIdx N T)).trans
        (sumIndex (tensor M T) (tensor N T)))) ?_
  rintro ⟨i | i,a⟩ ⟨j | j,b⟩ <;>
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
      Equiv.sumProdDistrib_apply_left,Equiv.sumProdDistrib_apply_right,Equiv.sumCongr_apply,
      Sum.map_inl,Sum.map_inr,tensor_at,sum_at,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,zero_mul]
open scoped Kronecker
set_option maxHeartbeats 1200000 in
lemma iso_tensor_left {M N:MatrixModel A} (h:IsIsomorphic k M N) (T:MatrixModel A) :
    IsIsomorphic k (tensor M T) (tensor N T):=by
  obtain ⟨e,P,he⟩:=h
  let s:=(pIdx M T).symm
  let g:=s.trans ((Equiv.prodCongr e (Equiv.refl _)).trans (pIdx N T))
  let Q:=Matrix.GeneralLinearGroup.kronecker P (1:Matrix.GeneralLinearGroup (Fin T.1) k)
  let U:Matrix.GeneralLinearGroup (Fin (tensor M T).1) k :=
    ⟨Q.val.submatrix s s,Q.inv.submatrix s s,
      by rw [Matrix.submatrix_mul_equiv,Q.val_inv,Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv,Q.inv_val,Matrix.submatrix_one_equiv]⟩
  refine ⟨g,U,?_⟩
  let D:=P.val.map (algebraMap k A)
  let I:Matrix (Fin T.1) (Fin T.1) A:=1
  have hQ:U.val.map (algebraMap k A) = (D ⊗ₖ I).submatrix s s:=by
    have h0:Q.val.map (algebraMap k A) = D ⊗ₖ I:=by
      apply Matrix.ext
      rintro ⟨i,a⟩ ⟨j,b⟩
      change algebraMap k A (P.val i j * (1:Matrix (Fin T.1) (Fin T.1) k) a b) =
        algebraMap k A (P.val i j) * (1:Matrix (Fin T.1) (Fin T.1) A) a b
      rw [map_mul,Matrix.one_apply,Matrix.one_apply]
      split_ifs <;> simp
    rewrite [← h0]
    rfl
  have hN:(tensor N T).2.submatrix g g = (N.2.submatrix e e ⊗ₖ T.2).submatrix s s:=by
    apply Matrix.ext
    intro i j
    change (tensor N T).2 (pIdx N T (e (s i).1,(s i).2))
        (pIdx N T (e (s j).1,(s j).2)) =
      N.2 (e (s i).1) (e (s j).1) * T.2 (s i).2 (s j).2
    rw [tensor_at]
  change D * M.2 = N.2.submatrix e e * D at he
  change U.val.map (algebraMap k A) * (M.2 ⊗ₖ T.2).submatrix s s =
    (tensor N T).2.submatrix g g * U.val.map (algebraMap k A)
  rw [hQ,hN,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,he]
  simp only [I,Matrix.one_mul,Matrix.mul_one]
end Tensor
section Tests
abbrev Valid (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :=
  {M:MatrixModel A // IsRepresentation k M}
abbrev plus (M N:Valid k A):Valid k A :=
  ⟨⟨M.val.1 + N.val.1,(Matrix.fromBlocks M.val.2 0 0 N.val.2).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm⟩,rep_sum M.property N.property⟩
abbrev times (M N:Valid k A):Valid k A :=
  ⟨⟨M.val.1 * N.val.1,(Matrix.kronecker M.val.2 N.val.2).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm⟩,rep_tensor M.property N.property⟩
abbrev tRep (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Valid k A :=
  ⟨⟨1,1⟩,rep_unit⟩
def tests (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Submodule ℤ (Valid k A → ℤ) where
  carrier:={f | (∀ M N:Valid k A,IsIsomorphic k M.val N.val → f M = f N) ∧
    ∀ M N,f (plus M N) = f M + f N}
  zero_mem':=by
    constructor
    · exact fun _ _ _ => rfl
    · intro M N
      exact (zero_add (0:ℤ)).symm
  add_mem':=by
    intro f g hf hg
    constructor
    · intro M N he
      exact congrArg₂ (· + ·) (hf.1 M N he) (hg.1 M N he)
    · intro M N
      change f (plus M N) + g (plus M N) = (f M + g M) + (f N + g N)
      rw [hf.2,hg.2,add_add_add_comm]
  smul_mem':=by
    intro a f hf
    constructor
    · intro M N he
      exact congrArg (fun x:ℤ => a • x) (hf.1 M N he)
    · intro M N
      change a • f (plus M N) = a • f M + a • f N
      rw [hf.2,smul_add]
lemma test_iso (f:tests k A) {M N:Valid k A} (h:IsIsomorphic k M.val N.val) :
    f.val M = f.val N:=f.property.1 M N h
lemma test_comm (f:tests k A) (M N:Valid k A) :
    f.val (times M N) = f.val (times N M) :=
  test_iso f (M:=times M N) (N:=times N M) (iso_comm M.val N.val)
lemma test_unit (f:tests k A) (M:Valid k A) :
    f.val (times M (tRep k A)) = f.val M :=
  test_iso f (M:=times M (tRep k A)) (N:=M) (iso_unit M.val)
def shift (M:Valid k A):Module.End ℤ (tests k A) where
  toFun f:=⟨fun T => f.val (times T M),by
    constructor
    · intro U V he
      exact test_iso f (M:=times U M) (N:=times V M) (iso_tensor_left he M.val)
    · intro U V
      exact (test_iso f (M:=times (plus U V) M) (N:=plus (times U M) (times V M))
        (iso_distrib U.val V.val M.val)).trans (f.property.2 _ _)⟩
  map_add':=by intro f g; rfl
  map_smul':=by intro a f; rfl
lemma shift_ext {F G:Module.End ℤ (tests k A)}
    (h:∀ (f:tests k A) (T:Valid k A),(F f).val T = (G f).val T):F = G:=by
  apply LinearMap.ext
  intro f
  exact Subtype.ext (funext (h f))
lemma shift_iso {M N:Valid k A} (h:IsIsomorphic k M.val N.val):shift M = shift N:=by
  apply shift_ext
  intro f T
  exact (test_comm f T M).trans ((test_iso f (M:=times M T) (N:=times N T)
    (iso_tensor_left h T.val)).trans (test_comm f N T))
lemma shift_sum (M N:Valid k A):shift (plus M N) = shift M + shift N:=by
  apply shift_ext
  intro f T
  change f.val (times T (plus M N)) = f.val (times T M) + f.val (times T N)
  rw [test_comm f T (plus M N),test_comm f T M,test_comm f T N]
  exact (test_iso f (M:=times (plus M N) T) (N:=plus (times M T) (times N T))
    (iso_distrib M.val N.val T.val)).trans (f.property.2 _ _)
lemma shift_mul (M N:Valid k A):shift (times M N) = shift M * shift N:=by
  apply shift_ext
  intro f T
  change f.val (times T (times M N)) = f.val (times (times T M) N)
  exact (test_iso f (M:=times (times T M) N) (N:=times T (times M N))
    (iso_assoc T.val M.val N.val)).symm
lemma shift_comm (M N:Valid k A):shift M * shift N = shift N * shift M:=by
  rw [← shift_mul,← shift_mul]
  exact shift_iso (M:=times M N) (N:=times N M) (iso_comm M.val N.val)
lemma shift_unit:shift (tRep k A) = 1:=by
  apply shift_ext
  intro f T
  exact test_unit f T
end Tests
section TestAction
open scoped IsMulCommutative
lemma commuting_eval {B:Type*} [Ring B] {ι:Type*} (g:ι → B)
    (h:∀ i j,g i * g j = g j * g i) :
    ∃ φ:MvPolynomial ι ℤ →+* B,∀ i,φ (X i) = g i:=by
  let S:=Algebra.adjoin ℤ (Set.range g)
  haveI:IsMulCommutative S:=by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h i j
  let g':ι → S:=fun i => ⟨g i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨S.val.toRingHom.comp (MvPolynomial.eval₂Hom (algebraMap ℤ S) g'),?_⟩
  intro i
  rewrite [RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
  rfl
set_option maxHeartbeats 800000 in
lemma shift_relations (φ:MvPolynomial (MatrixModel A) ℤ →+* Module.End ℤ (tests k A))
    (hv:∀ M:Valid k A,φ (X M.val) = shift M)
    (hz:∀ M,¬ IsRepresentation k M → φ (X M) = 0) :
    Ideal.span (relations (A:=A) k) ≤ RingHom.ker φ:=by
  apply Ideal.span_le.mpr
  intro p hp
  apply RingHom.mem_ker.mpr
  rcases hp with ⟨M,hm,rfl⟩ | ⟨M,N,hm,hn,he,rfl⟩ |
    ⟨M,N,hm,hn,rfl⟩ | ⟨M,N,hm,hn,rfl⟩ | rfl
  · exact hz M hm
  · rw [map_sub,sub_eq_zero,hv ⟨M,hm⟩,hv ⟨N,hn⟩]
    exact shift_iso (M:=⟨M,hm⟩) (N:=⟨N,hn⟩) he
  · rw [map_sub,map_sub,hv ⟨OMA.S_mo_506915.directSum M N,rep_sum hm hn⟩,
      hv ⟨M,hm⟩,hv ⟨N,hn⟩]
    change shift (plus ⟨M,hm⟩ ⟨N,hn⟩) - shift ⟨M,hm⟩ - shift ⟨N,hn⟩ = 0
    rw [shift_sum,add_sub_cancel_left,sub_self]
  · rw [map_sub,map_mul,sub_eq_zero,
      hv ⟨OMA.S_mo_506915.tensor M N,by
        simpa only [OMA.S_mo_506915.tensor,tensor] using rep_tensor hm hn⟩,
      hv ⟨M,hm⟩,hv ⟨N,hn⟩]
    exact shift_mul ⟨M,hm⟩ ⟨N,hn⟩
  · rw [map_sub,map_one,sub_eq_zero,
      hv ⟨OMA.S_mo_506915.unitModel,by
        simpa only [OMA.S_mo_506915.unitModel,unitModel] using rep_unit⟩]
    exact shift_unit
set_option maxHeartbeats 800000 in
lemma test_action (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    ∃ σ:GreenRing k A →+* Module.End ℤ (tests k A),∀ M:Valid k A,
      σ (Ideal.Quotient.mk (Ideal.span (relations (A:=A) k)) (X M.val)) = shift M:=by
  classical
  let g:MatrixModel A → Module.End ℤ (tests k A) :=
    fun M => if h:IsRepresentation k M then shift ⟨M,h⟩ else 0
  have hc:∀ M N,g M * g N = g N * g M:=by
    intro M N
    by_cases hm:IsRepresentation k M
    · by_cases hn:IsRepresentation k N
      · simpa only [g,dif_pos hm,dif_pos hn] using
          (shift_comm (k:=k) (A:=A) ⟨M,hm⟩ ⟨N,hn⟩)
      · simp [g,hn]
    · simp [g,hm]
  obtain ⟨φ,hφ⟩:=commuting_eval g hc
  have hv:∀ M:Valid k A,φ (X M.val) = shift M:=by
    rintro ⟨M,hm⟩
    rw [hφ]
    exact dif_pos hm
  have hz:∀ M,¬ IsRepresentation k M → φ (X M) = 0:=by
    intro M hm
    rw [hφ]
    exact dif_neg hm
  have hker:=shift_relations φ hv hz
  exact ⟨Ideal.Quotient.lift _ φ (fun _ hp => RingHom.mem_ker.mp (hker hp)),hv⟩
variable {R:Type w} [CommRing R]
lemma finite_span_list {ι:Type*} [IsNoetherianRing R] (x:ι → R) :
    ∃ t:Finset ι,∀ i,x i ∈ Ideal.span (x '' (t:Set ι)):=by
  classical
  obtain ⟨s,hs,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset
    (R:=R) (x '' Set.univ)).mp (IsNoetherian.noetherian _)
  obtain ⟨t,_,rfl⟩:=Finset.subset_set_image_iff.mp hs
  refine ⟨t,fun i => ?_⟩
  rw [Finset.coe_image] at he
  change x i ∈ Submodule.span R (x '' (t:Set ι))
  rw [← he]
  exact Submodule.subset_span ⟨i,Set.mem_univ i,rfl⟩
lemma annihilate_span {B:Type*} [AddCommGroup B] [Module ℤ B]
    (σ:R →+* Module.End ℤ B) (b:B) {s:Set R}
    (h:∀ a ∈ s,σ a b = 0) {x:R} (hx:x ∈ Ideal.span s):σ x b = 0:=by
  refine Submodule.span_induction (p:=fun y _ => σ y b = 0) h ?_ ?_ ?_ hx
  · simp
  · intro y z _ _ hy hz
    simp only [map_add,LinearMap.add_apply,hy,hz,add_zero]
  · intro a y _ hy
    rw [smul_eq_mul,map_mul,Module.End.mul_apply,hy,map_zero]
set_option maxHeartbeats 800000 in
theorem finite_test_list {ι:Type*} [IsNoetherianRing (GreenRing k A)]
    (x:ι → Valid k A) :
    ∃ t:Finset ι,∀ f:tests k A,
      (∀ i ∈ t,∀ Y,f.val (times (x i) Y) = 0) → ∀ i,f.val (x i) = 0:=by
  let c:ι → GreenRing k A :=
    fun i => Ideal.Quotient.mk (Ideal.span (relations (A:=A) k)) (X (x i).val)
  obtain ⟨σ,hσ⟩:=test_action k A
  obtain ⟨t,ht⟩:=finite_span_list c
  refine ⟨t,?_⟩
  intro f hf i
  have hv:∀ a ∈ c '' (t:Set ι),σ a f = 0:=by
    rintro _ ⟨j,hj,rfl⟩
    rw [show σ (c j) = shift (x j) from hσ (x j)]
    apply Subtype.ext
    funext Y
    exact (test_comm f Y (x j)).trans (hf j hj Y)
  have hi:=annihilate_span σ f hv (ht i)
  rw [show σ (c i) = shift (x i) from hσ (x i)] at hi
  have he:f.val (times (tRep k A) (x i)) = 0 :=
    congrArg (fun v:tests k A => v.val (tRep k A)) hi
  rw [test_comm,test_unit] at he
  exact he
end TestAction
section Intertwiners
abbrev Ix (M:Valid k A):=Fin M.val.1
abbrev Rect (M N:Valid k A):=Matrix (Ix N) (Ix M) k
abbrev tIdx (M N:Valid k A):Ix M × Ix N ≃ Ix (times M N):=finProdFinEquiv
abbrev sIdx (M N:Valid k A):Ix M ⊕ Ix N ≃ Ix (plus M N):=finSumFinEquiv
lemma times_at (M N:Valid k A) (i j:Ix M) (a b:Ix N) :
    (Matrix.kronecker M.val.2 N.val.2).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
      (tIdx M N (i,a)) (tIdx M N (j,b)) = M.val.2 i j * N.val.2 a b:=by
  change Matrix.kronecker M.val.2 N.val.2 ((tIdx M N).symm (tIdx M N (i,a)))
    ((tIdx M N).symm (tIdx M N (j,b))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl
set_option maxHeartbeats 800000 in
def arrows (M N:Valid k A):Submodule k (Rect M N) where
  carrier:={P | P.map (algebraMap k A) * M.val.2 = N.val.2 * P.map (algebraMap k A)}
  zero_mem':=by
    change (0:Rect M N).map (algebraMap k A) * M.val.2 =
      N.val.2 * (0:Rect M N).map (algebraMap k A)
    rw [Matrix.map_zero (algebraMap k A) (map_zero _),Matrix.zero_mul,Matrix.mul_zero]
  add_mem':=by
    intro P Q hp hq
    change P.map (algebraMap k A) * M.val.2 = N.val.2 * P.map (algebraMap k A) at hp
    change Q.map (algebraMap k A) * M.val.2 = N.val.2 * Q.map (algebraMap k A) at hq
    change (P + Q).map (algebraMap k A) * M.val.2 =
      N.val.2 * (P + Q).map (algebraMap k A)
    rw [Matrix.map_add (algebraMap k A) (map_add _),Matrix.add_mul,Matrix.mul_add,hp,hq]
  smul_mem':=by
    intro c P hp
    change P.map (algebraMap k A) * M.val.2 = N.val.2 * P.map (algebraMap k A) at hp
    change (c • P).map (algebraMap k A) * M.val.2 =
      N.val.2 * (c • P).map (algebraMap k A)
    have hs:∀ x:k,algebraMap k A (c • x) = c • algebraMap k A x:=by
      intro x
      rw [smul_eq_mul,map_mul,Algebra.smul_def]
    rw [Matrix.map_smul (algebraMap k A) c hs,Matrix.smul_mul,Matrix.mul_smul,hp]
lemma arrow_iff {M N:Valid k A} {P:Rect M N} :
    P ∈ arrows M N ↔ P.map (algebraMap k A) * M.val.2 = N.val.2 * P.map (algebraMap k A) :=
  Iff.rfl
lemma arrow_id (M:Valid k A):(1:Rect M M) ∈ arrows M M:=by
  rw [arrow_iff,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),
    Matrix.one_mul,Matrix.mul_one]
lemma aComp {M N T:Valid k A} {P:Rect M N} {Q:Rect N T}
    (hq:Q ∈ arrows N T) (hp:P ∈ arrows M N):Q * P ∈ arrows M T:=by
  rw [arrow_iff] at hq hp ⊢
  rw [Matrix.map_mul,Matrix.mul_assoc,hp,← Matrix.mul_assoc,hq,Matrix.mul_assoc]
lemma aReidx {ι κ:Type*} [Fintype ι] [Fintype κ] {M N:Valid k A}
    (e:Ix M ≃ ι) (f:Ix N ≃ κ) (B:Matrix ι ι A) (C:Matrix κ κ A)
    (P:Matrix κ ι k) (hm:M.val.2 = B.submatrix e e) (hn:N.val.2 = C.submatrix f f)
    (hp:P.map (algebraMap k A) * B = C * P.map (algebraMap k A)) :
    P.submatrix f e ∈ arrows M N:=by
  rw [arrow_iff,hm,hn]
  change (P.map (algebraMap k A)).submatrix f e * B.submatrix e e =
    C.submatrix f f * (P.map (algebraMap k A)).submatrix f e
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,hp]
set_option maxHeartbeats 800000 in
lemma iso_arrows {M N:Valid k A} (h:IsIsomorphic k M.val N.val) :
    ∃ (P:Rect M N) (Q:Rect N M),
      P ∈ arrows M N ∧ Q ∈ arrows N M ∧ Q * P = 1 ∧ P * Q = 1:=by
  obtain ⟨e,U,hu⟩:=h
  let i:=Equiv.refl (Ix M)
  let B:=N.val.2.submatrix e e
  have hm:M.val.2 = M.val.2.submatrix i i:=rfl
  have hn:N.val.2 = B.submatrix e.symm e.symm:=by
    ext a b
    simp only [B,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  let P:=U.val.map (algebraMap k A)
  let Q:=U.inv.map (algebraMap k A)
  have hqp:Q * P = 1:=by
    dsimp only [Q,P]
    rw [← Matrix.map_mul,U.inv_val,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _)]
  have hpq:P * Q = 1:=by
    dsimp only [P,Q]
    rw [← Matrix.map_mul,U.val_inv,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _)]
  change P * M.val.2 = B * P at hu
  have hv:Q * B = M.val.2 * Q:=by
    calc
      Q * B = Q * (B * P) * Q:=by rw [Matrix.mul_assoc,Matrix.mul_assoc,hpq,Matrix.mul_one]
      _ = M.val.2 * Q:=by rw [← hu,← Matrix.mul_assoc,hqp,Matrix.one_mul]
  refine ⟨U.val.submatrix e.symm i,U.inv.submatrix i e.symm,
    aReidx i e.symm M.val.2 B U.val hm hn hu,
    aReidx e.symm i B M.val.2 U.inv hn hm hv,?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,U.inv_val,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,U.val_inv,Matrix.submatrix_one_equiv]
set_option maxHeartbeats 10000000 in
lemma sum_arrows (M N:Valid k A) :
    ∃ (a:Rect M (plus M N)) (b:Rect N (plus M N))
      (c:Rect (plus M N) M) (d:Rect (plus M N) N),
      a ∈ arrows M (plus M N) ∧ b ∈ arrows N (plus M N) ∧
      c ∈ arrows (plus M N) M ∧ d ∈ arrows (plus M N) N ∧
      c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 ∧ a * c + b * d = 1:=by
  let m:=Equiv.refl (Ix M)
  let n:=Equiv.refl (Ix N)
  let e:=(sIdx M N).symm
  let B:=Matrix.fromBlocks M.val.2 0 0 N.val.2
  let i:Matrix (Ix M ⊕ Ix N) (Ix M) k:=Matrix.fromRows 1 0
  let j:Matrix (Ix M ⊕ Ix N) (Ix N) k:=Matrix.fromRows 0 1
  let r:Matrix (Ix M) (Ix M ⊕ Ix N) k:=Matrix.fromCols 1 0
  let s:Matrix (Ix N) (Ix M ⊕ Ix N) k:=Matrix.fromCols 0 1
  refine ⟨i.submatrix e m,j.submatrix e n,r.submatrix m e,s.submatrix n e,
    aReidx m e M.val.2 B i rfl rfl ?_,aReidx n e N.val.2 B j rfl rfl ?_,
    aReidx e m B M.val.2 r rfl rfl ?_,aReidx e n B N.val.2 s rfl rfl ?_,
    ?_,?_,?_,?_,?_⟩
  · dsimp only [i,B]
    rw [Matrix.fromRows_map,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),
      Matrix.map_zero (algebraMap k A) (map_zero _),Matrix.fromRows_mul,
      Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add]
  · dsimp only [j,B]
    rw [Matrix.fromRows_map,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),
      Matrix.map_zero (algebraMap k A) (map_zero _),Matrix.fromRows_mul,
      Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add]
  · dsimp only [r,B]
    rw [Matrix.fromCols_map,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),
      Matrix.map_zero (algebraMap k A) (map_zero _),Matrix.mul_fromCols,
      Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add]
  · dsimp only [s,B]
    rw [Matrix.fromCols_map,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),
      Matrix.map_zero (algebraMap k A) (map_zero _),Matrix.mul_fromCols,
      Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add]
  · rw [Matrix.submatrix_mul_equiv]
    have h:r * i = 1:=by
      dsimp only [r,i]
      rw [Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
        add_zero,zero_add]
    rw [h,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv]
    have h:r * j = 0:=by
      dsimp only [r,j]
      rw [Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
        add_zero,zero_add]
    rw [h]
    rfl
  · rw [Matrix.submatrix_mul_equiv]
    have h:s * i = 0:=by
      dsimp only [s,i]
      rw [Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
        add_zero,zero_add]
    rw [h]
    rfl
  · rw [Matrix.submatrix_mul_equiv]
    have h:s * j = 1:=by
      dsimp only [s,j]
      rw [Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
        add_zero,zero_add]
    rw [h,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    change (i * r + j * s).submatrix e e = 1
    have h:i * r + j * s = 1:=by
      dsimp only [i,r,j,s]
      rw [Matrix.fromRows_mul_fromCols,Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_add]
      simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
        Matrix.fromBlocks_one,add_zero,zero_add]
    rw [h,Matrix.submatrix_one_equiv]
end Intertwiners
section Factorization
open Module
def PostStable (D:Valid k A) (F:∀ M:Valid k A,Submodule k (Rect D M)):Prop :=
  ∀ (M N:Valid k A) (P:Rect M N),P ∈ arrows M N →
    ∀ Q ∈ F M,P * Q ∈ F N
variable {D:Valid k A} {F:∀ M:Valid k A,Submodule k (Rect D M)}
lemma post_iso (hf:PostStable D F) {M N:Valid k A} (he:IsIsomorphic k M.val N.val) :
    finrank k (F M) = finrank k (F N):=by
  obtain ⟨P,Q,hp,hq,hqp,hpq⟩:=iso_arrows (M:=M) (N:=N) he
  let e:F M ≃ₗ[k] F N :=
    { toFun:=fun u => ⟨P * u.val,hf M N P hp u.val u.property⟩
      invFun:=fun v => ⟨Q * v.val,hf N M Q hq v.val v.property⟩
      left_inv:=by
        intro u
        apply Subtype.ext
        change Q * (P * u.val) = u.val
        rw [← Matrix.mul_assoc,hqp,Matrix.one_mul]
      right_inv:=by
        intro v
        apply Subtype.ext
        change P * (Q * v.val) = v.val
        rw [← Matrix.mul_assoc,hpq,Matrix.one_mul]
      map_add':=fun u v => Subtype.ext (Matrix.mul_add P u.val v.val)
      map_smul':=fun c u => Subtype.ext (Matrix.mul_smul P c u.val) }
  exact e.finrank_eq
set_option maxHeartbeats 800000 in
lemma post_sum (hf:PostStable D F) (M N:Valid k A) :
    finrank k (F (plus M N)) = finrank k (F M) + finrank k (F N):=by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hca,hcb,hda,hdb,hab⟩:=sum_arrows M N
  let e:F (plus M N) ≃ₗ[k] (F M × F N) :=
    { toFun:=fun u => (⟨c * u.val,hf _ _ _ hc _ u.property⟩,
        ⟨d * u.val,hf _ _ _ hd _ u.property⟩)
      invFun:=fun v => ⟨a * v.1.val + b * v.2.val,
        (F (plus M N)).add_mem (hf _ _ _ ha _ v.1.property) (hf _ _ _ hb _ v.2.property)⟩
      left_inv:=by
        intro u
        apply Subtype.ext
        change a * (c * u.val) + b * (d * u.val) = u.val
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,hab,Matrix.one_mul]
      right_inv:=by
        intro v
        apply Prod.ext
        · apply Subtype.ext
          change c * (a * v.1.val + b * v.2.val) = v.1.val
          rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hca,hcb,
            Matrix.one_mul,Matrix.zero_mul,add_zero]
        · apply Subtype.ext
          change d * (a * v.1.val + b * v.2.val) = v.2.val
          rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hda,hdb,
            Matrix.zero_mul,Matrix.one_mul,zero_add]
      map_add':=fun u v => Prod.ext (Subtype.ext (Matrix.mul_add c u.val v.val))
        (Subtype.ext (Matrix.mul_add d u.val v.val))
      map_smul':=fun r u => Prod.ext (Subtype.ext (Matrix.mul_smul c r u.val))
        (Subtype.ext (Matrix.mul_smul d r u.val)) }
  rw [e.finrank_eq,Module.finrank_prod]
lemma post_test (hf:PostStable D F) :
    (fun M => (finrank k (F M):ℤ)) ∈ tests k A:=by
  constructor
  · intro M N he
    exact congrArg (fun n:ℕ => (n:ℤ)) (post_iso hf (M:=M) (N:=N) he)
  · intro M N
    change (finrank k (F (plus M N)):ℤ) = (finrank k (F M):ℤ) + (finrank k (F N):ℤ)
    rw [post_sum hf,Nat.cast_add]
def thru (S:Set (Valid k A)) (D M:Valid k A):Submodule k (Rect D M) :=
  Submodule.span k {P | ∃ T ∈ S,∃ (U:Rect D T) (V:Rect T M),
    U ∈ arrows D T ∧ V ∈ arrows T M ∧ V * U = P}
lemma thruLe (S:Set (Valid k A)) (D M:Valid k A) :
    thru S D M ≤ arrows D M:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,_,U,V,hu,hv,rfl⟩
  exact aComp hv hu
lemma through_eq {S:Set (Valid k A)} {M:Valid k A} (D:Valid k A) (hm:M ∈ S) :
    thru S D M = arrows D M:=by
  apply le_antisymm (thruLe _ _ _)
  intro P hp
  exact Submodule.subset_span ⟨M,hm,P,1,hp,arrow_id M,Matrix.one_mul _⟩
lemma arrows_stable (D:Valid k A):PostStable D (arrows D):=by
  intro M N P hp Q hq
  exact aComp hp hq
lemma through_stable (S:Set (Valid k A)) (D:Valid k A):PostStable D (thru S D):=by
  intro M N P hp Q hq
  unfold thru at hq
  refine Submodule.span_induction (p:=fun v _ => P * v ∈ thru S D N) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨T,ht,U,V,hu,hv,rfl⟩
    exact Submodule.subset_span ⟨T,ht,U,P * V,hu,aComp hp hv,Matrix.mul_assoc _ _ _⟩
  · rw [Matrix.mul_zero]
    exact (thru S D N).zero_mem
  · intro U V _ _ hu hv
    rw [Matrix.mul_add]
    exact (thru S D N).add_mem hu hv
  · intro c U _ hu
    rw [Matrix.mul_smul]
    exact (thru S D N).smul_mem c hu
lemma detects_factorization (S:Set (Valid k A)) (D:Valid k A) :
    ∃ f:tests k A,(∀ M ∈ S,f.val M = 0) ∧
      (f.val D = 0 → (1:Rect D D) ∈ thru S D D):=by
  let f:tests k A:=⟨_,post_test (arrows_stable D)⟩
  let g:tests k A:=⟨_,post_test (through_stable S D)⟩
  refine ⟨f - g,?_,?_⟩
  · intro M hm
    change (finrank k (arrows D M):ℤ) - (finrank k (thru S D M):ℤ) = 0
    rw [through_eq D hm,sub_self]
  · intro h
    change (finrank k (arrows D D):ℤ) - (finrank k (thru S D D):ℤ) = 0 at h
    have he:finrank k (thru S D D) = finrank k (arrows D D):=by
      exact_mod_cast (sub_eq_zero.mp h).symm
    rw [Submodule.eq_of_le_of_finrank_eq (thruLe S D D) he]
    exact arrow_id D
def mults {ι:Type*} (x:ι → Valid k A) (t:Finset ι):Set (Valid k A) :=
  {T | ∃ i ∈ t,∃ Y,times (x i) Y = T}
theorem finite_tensor_retracts {ι:Type*} [IsNoetherianRing (GreenRing k A)]
    (x:ι → Valid k A) :
    ∃ t:Finset ι,∀ i,(1:Rect (x i) (x i)) ∈ thru (mults x t) (x i) (x i):=by
  obtain ⟨t,ht⟩:=finite_test_list x
  refine ⟨t,fun i => ?_⟩
  obtain ⟨f,hf,hd⟩:=detects_factorization (mults x t) (x i)
  exact hd (ht f (fun j hj Y => hf _ ⟨j,hj,Y,rfl⟩) i)
lemma thruMono {S T:Set (Valid k A)} (h:S ⊆ T) (D M:Valid k A) :
    thru S D M ≤ thru T D M:=by
  unfold thru
  apply Submodule.span_mono
  rintro p ⟨X,hx,hX⟩
  exact ⟨X,h hx,hX⟩
def TensorFinite (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]:Prop :=
  ∀ s:Set (Valid k A),∃ t:Finset s,∀ i:s,
    (1:Rect i.val i.val) ∈ thru (mults (fun x:s => x.val) t) i.val i.val
lemma tensor_finite [IsNoetherianRing (GreenRing k A)]:TensorFinite k A :=
  fun s => finite_tensor_retracts (fun x:s => x.val)
lemma TensorFinite.retracts {ι:Type*} (ht:TensorFinite k A) (x:ι → Valid k A) :
    ∃ t:Finset ι,∀ i,(1:Rect (x i) (x i)) ∈ thru (mults x t) (x i) (x i):=by
  classical
  obtain ⟨t,h⟩:=ht (Set.range x)
  choose g hg using fun i:Set.range x => i.property
  refine ⟨t.image g,fun i => thruMono ?_ _ _ (h ⟨x i,Set.mem_range_self i⟩)⟩
  rintro _ ⟨j,hj,Y,rfl⟩
  exact ⟨g j,Finset.mem_image_of_mem g hj,Y,by rw [hg]⟩
end Factorization
section Splittings
open scoped TensorProduct
lemma rep_matrix (M:MatrixModel A) :
    IsRepresentation k M ↔
    M.2.map (Bialgebra.counitAlgHom k A) = 1 ∧
    M.2.map (Bialgebra.comulAlgHom k A) =
      M.2.map (Algebra.TensorProduct.includeLeft:A →ₐ[k] A ⊗[k] A) *
      M.2.map (Algebra.TensorProduct.includeRight:A →ₐ[k] A ⊗[k] A):=by
  rw [← Matrix.ext_iff,← Matrix.ext_iff]
  simp only [Matrix.map_apply,Matrix.one_apply,Matrix.mul_apply,
    Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one] <;> rfl
lemma map_scalars {ι κ:Type*} {C:Type*} [CommRing C] [Algebra k C]
    (f:A →ₐ[k] C) (P:Matrix ι κ k) :
    (P.map (algebraMap k A)).map f = P.map (algebraMap k C):=by
  ext i j
  exact f.commutes (P i j)
lemma counit_scalars {ι κ:Type*} (P:Matrix ι κ k) :
    (P.map (algebraMap k A)).map (Bialgebra.counitAlgHom k A) = P:=by
  ext i j
  exact Bialgebra.counit_algebraMap _
set_option maxHeartbeats 800000 in
lemma rep_of_projection {M N:MatrixModel A} (hm:IsRepresentation k M)
    (P:Matrix (Fin N.1) (Fin M.1) k) (Q:Matrix (Fin M.1) (Fin N.1) k)
    (hp:P.map (algebraMap k A) * M.2 = N.2 * P.map (algebraMap k A)) (hq:P * Q = 1) :
    IsRepresentation k N:=by
  obtain ⟨hm₁,hm₂⟩:=(rep_matrix M).mp hm
  rw [rep_matrix]
  constructor
  · have h:=congrArg (fun U:Matrix (Fin N.1) (Fin M.1) A =>
      U.map (Bialgebra.counitAlgHom k A)) hp
    rw [Matrix.map_mul,Matrix.map_mul,counit_scalars,hm₁,Matrix.mul_one] at h
    have g:=congrArg (fun U => U * Q) h.symm
    rwa [Matrix.mul_assoc,hq,Matrix.mul_one] at g
  · let l:A →ₐ[k] A ⊗[k] A:=Algebra.TensorProduct.includeLeft
    let r:A →ₐ[k] A ⊗[k] A:=Algebra.TensorProduct.includeRight
    have ht (f:A →ₐ[k] A ⊗[k] A) :
        P.map (algebraMap k (A ⊗[k] A)) * M.2.map f =
        N.2.map f * P.map (algebraMap k (A ⊗[k] A)):=by
      have h:=congrArg (fun U:Matrix (Fin N.1) (Fin M.1) A => U.map f) hp
      rwa [Matrix.map_mul,Matrix.map_mul,map_scalars] at h
    have h:=(ht (Bialgebra.comulAlgHom k A)).symm
    change M.2.map (Bialgebra.comulAlgHom k A) = M.2.map l * M.2.map r at hm₂
    rw [hm₂,← Matrix.mul_assoc,ht l,Matrix.mul_assoc,ht r,← Matrix.mul_assoc] at h
    have g:=congrArg (fun U => U * Q.map (algebraMap k (A ⊗[k] A))) h
    rw [Matrix.mul_assoc,Matrix.mul_assoc (N.2.map l * N.2.map r),
      ← Matrix.map_mul,hq,Matrix.map_one (algebraMap k (A ⊗[k] A)) (map_zero _) (map_one _),
      Matrix.mul_one,Matrix.mul_one] at g
    exact g
set_option maxHeartbeats 800000 in
lemma split_matrix {n:ℕ} (P:Matrix (Fin n) (Fin n) k) (hp:P * P = P) :
    ∃ (m:ℕ) (I:Matrix (Fin n) (Fin m) k) (R:Matrix (Fin m) (Fin n) k),
      R * I = 1 ∧ I * R = P:=by
  let f:=Matrix.toLin' P
  let W:=LinearMap.range f
  let m:=Module.finrank k W
  let e:W ≃ₗ[k] (Fin m → k):=(Module.finBasis k W).equivFun
  let i:=W.subtype.comp e.symm.toLinearMap
  let r:=e.toLinearMap.comp f.rangeRestrict
  have h1:r.comp i = LinearMap.id:=by
    apply LinearMap.ext
    intro x
    change e (f.rangeRestrict (e.symm x).val) = x
    have ha:∀ w:W,f.rangeRestrict w.val = w:=by
      rintro ⟨_,y,rfl⟩
      apply Subtype.ext
      change Matrix.toLin' P (Matrix.toLin' P y) = Matrix.toLin' P y
      rw [← Matrix.toLin'_mul_apply,hp]
    rw [ha,LinearEquiv.apply_symm_apply]
  have h2:i.comp r = Matrix.toLin' P:=by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rewrite [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨m,LinearMap.toMatrix' i,LinearMap.toMatrix' r,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,h1,LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp,h2,LinearMap.toMatrix'_toLin']
set_option maxHeartbeats 800000 in
lemma split_arrow {M:Valid k A} {P:Rect M M} (hp:P ∈ arrows M M)
    (he:P * P = P) :
    ∃ (N:Valid k A) (I:Rect N M) (R:Rect M N),
      I ∈ arrows N M ∧ R ∈ arrows M N ∧ R * I = 1 ∧ I * R = P:=by
  obtain ⟨n,I,R,hr,hi⟩:=split_matrix P he
  let B:=I.map (algebraMap k A)
  let C:=R.map (algebraMap k A)
  have hcb:C * B = 1:=by
    dsimp only [C,B]
    rw [← Matrix.map_mul,hr,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _)]
  have hbc:B * C * M.val.2 = M.val.2 * (B * C):=by
    dsimp only [B,C]
    rw [← Matrix.map_mul,hi]
    exact arrow_iff.mp hp
  let N:MatrixModel A:=⟨n,C * M.val.2 * B⟩
  have hi':B * N.2 = M.val.2 * B:=by
    change B * (C * M.val.2 * B) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hbc,Matrix.mul_assoc,
      Matrix.mul_assoc B C B,hcb,Matrix.mul_one]
  have hr':C * M.val.2 = N.2 * C:=by
    change _ = C * M.val.2 * B * C
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← hbc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hcb,Matrix.one_mul]
  have hn:IsRepresentation k N:=rep_of_projection M.property R I hr' hr
  exact ⟨⟨N,hn⟩,I,R,hi',hr',hr,hi⟩
set_option maxHeartbeats 800000 in
lemma arrows_iso {M N:Valid k A} {P:Rect M N} {Q:Rect N M}
    (hp:P ∈ arrows M N) (hqp:Q * P = 1) (hpq:P * Q = 1) :
    IsIsomorphic k M.val N.val:=by
  have hmn:Fintype.card (Ix M) ≤ Fintype.card (Ix N):=by
    have h:=(Matrix.rank_mul_le_left Q P).trans (Matrix.rank_le_card_width Q)
    rwa [hqp,Matrix.rank_one] at h
  have hnm:Fintype.card (Ix N) ≤ Fintype.card (Ix M):=by
    have h:=(Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
    rwa [hpq,Matrix.rank_one] at h
  let e:=Fintype.equivOfCardEq (le_antisymm hmn hnm)
  let d:=Equiv.refl (Ix M)
  let U:Matrix.GeneralLinearGroup (Ix M) k :=
    ⟨P.submatrix e d,Q.submatrix d e,
      by rw [Matrix.submatrix_mul_equiv,hpq,Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv,hqp,Matrix.submatrix_one_equiv]⟩
  refine ⟨e,U,?_⟩
  change (P.map (algebraMap k A)).submatrix e d * M.val.2.submatrix d d =
    N.val.2.submatrix e e * (P.map (algebraMap k A)).submatrix e d
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,arrow_iff.mp hp]
lemma cross_term {M U V:Valid k A} {I:Rect U M} {J:Rect V M}
    {R:Rect M U} {S:Rect M V} (hi:R * I = 1) (hj:S * J = 1)
    (hs:I * R + J * S = 1):R * J = 0:=by
  have h:=congrArg (fun P:Rect M M => R * P * J) hs
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc R I R,hi,
    Matrix.one_mul,← Matrix.mul_assoc R J S,Matrix.mul_assoc (R * J) S J,
    hj,Matrix.mul_one,Matrix.mul_one] at h
  exact add_left_cancel (h.trans (add_zero _).symm)
set_option maxHeartbeats 800000 in
lemma sum_iso {M U V:Valid k A} {I:Rect U M} {J:Rect V M}
    {R:Rect M U} {S:Rect M V} (hr:R ∈ arrows M U) (hs:S ∈ arrows M V)
    (hi:R * I = 1) (hj:S * J = 1) (ht:I * R + J * S = 1) :
    IsIsomorphic k M.val (directSum U.val V.val):=by
  obtain ⟨a,b,c,d,ha,hb,_,_,hca,hcb,hda,hdb,hab⟩:=sum_arrows U V
  have hrj:=cross_term (M:=M) (U:=U) (V:=V) hi hj ht
  have hsi:=cross_term (M:=M) (U:=V) (V:=U) hj hi ((add_comm _ _).trans ht)
  refine arrows_iso (M:=M) (N:=plus U V) (P:=a * R + b * S) (Q:=I * c + J * d)
    ((arrows M (plus U V)).add_mem (aComp ha hr) (aComp hb hs)) ?_ ?_
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_assoc I c,Matrix.mul_assoc I c,Matrix.mul_assoc J d,Matrix.mul_assoc J d,
      ← Matrix.mul_assoc c a,← Matrix.mul_assoc c b,← Matrix.mul_assoc d a,
      ← Matrix.mul_assoc d b,hca,hcb,hda,hdb]
    simpa only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] using ht
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_assoc a R,Matrix.mul_assoc a R,Matrix.mul_assoc b S,Matrix.mul_assoc b S,
      ← Matrix.mul_assoc R I,← Matrix.mul_assoc R J,← Matrix.mul_assoc S I,
      ← Matrix.mul_assoc S J,hi,hrj,hsi,hj]
    simpa only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] using hab
lemma pos_middle {M N:Valid k A} {I:Rect N M} {R:Rect M N}
    (h:I * R ≠ 0):0 < N.val.1:=by
  by_contra hn
  have hz:=Nat.eq_zero_of_not_pos hn
  haveI:IsEmpty (Ix N):=by
    unfold Ix
    rw [hz]
    infer_instance
  apply h
  ext a b
  simp [Matrix.mul_apply]
lemma indecomp_idem {M:Valid k A} (hm:IsIndecomposable k M.val)
    {P:Rect M M} (hp:P ∈ arrows M M) (he:P * P = P) :
    P = 0 ∨ P = 1:=by
  by_cases h0:P = 0
  · exact Or.inl h0
  right
  by_contra h1
  have hf:(1 - P) * (1 - P) = 1 - P:=by
    rw [mul_sub,mul_one,sub_mul,one_mul,he,sub_self,sub_zero]
  obtain ⟨U,I,R,_,hr,hi,hi'⟩:=split_arrow hp he
  obtain ⟨V,J,S,_,hs,hj,hj'⟩ :=
    split_arrow ((arrows M M).sub_mem (arrow_id M) hp) hf
  have hu:0 < U.val.1:=pos_middle (M:=M) (N:=U) (I:=I) (R:=R) (by
    rwa [hi'])
  have hv:0 < V.val.1:=pos_middle (M:=M) (N:=V) (I:=J) (R:=S) (by
    rw [hj',sub_ne_zero]
    exact Ne.symm h1)
  have ht:I * R + J * S = 1:=by rw [hi',hj',add_comm,sub_add_cancel]
  exact hm.2.2 ⟨U.val,V.val,U.property,V.property,hu,hv,sum_iso hr hs hi hj ht⟩
end Splittings
section LocalEndomorphisms
open scoped IsMulCommutative
lemma artinian_dichotomy {S:Type*} [CommRing S] [IsArtinianRing S]
    (h:∀ u:S,u * u = u → u = 0 ∨ u = 1) (x:S):IsUnit x ∨ IsNilpotent x:=by
  obtain ⟨n,y,hy⟩:=IsArtinian.exists_pow_succ_smul_dvd x (1:S)
  rw [smul_eq_mul,smul_eq_mul,pow_succ,mul_assoc,mul_one] at hy
  have hx:∀ m:ℕ,x ^ n * (x * y) ^ m = x ^ n:=by
    intro m
    induction m with
    | zero => rw [pow_zero,mul_one]
    | succ m ih => rw [pow_succ,← mul_assoc,ih,hy]
  have hi:(x * y) ^ (n + 1) * (x * y) ^ (n + 1) = (x * y) ^ (n + 1):=by
    have hf:(x * y) ^ (n + 1) = x ^ n * (y ^ n * (x * y)):=by
      rw [pow_succ,mul_pow,mul_assoc]
    calc
      _ = x ^ n * (x * y) ^ (n + 1) * (y ^ n * (x * y)):=by
        rw [mul_right_comm,← hf]
      _ = _:=by rw [hx,← hf]
  rcases h _ hi with h0 | h1
  · right
    exact ⟨n,by simpa only [h0,mul_zero] using (hx (n + 1)).symm⟩
  · left
    have hu:IsUnit ((x * y) ^ (n + 1)):=by rw [h1]; exact isUnit_one
    exact isUnit_of_mul_isUnit_left (isUnit_pow_succ_iff.mp hu)
lemma adjoin_arrow {M:Valid k A} {P:Rect M M} (hp:P ∈ arrows M M)
    {Q:Rect M M} (hq:Q ∈ Algebra.adjoin k ({P}:Set (Rect M M))) :
    Q ∈ arrows M M:=by
  refine Algebra.adjoin_induction (p:=fun T _ => T ∈ arrows M M) ?_ ?_ ?_ ?_ hq
  · rintro _ rfl
    exact hp
  · intro a
    rw [Algebra.algebraMap_eq_smul_one]
    exact (arrows M M).smul_mem a (arrow_id M)
  · exact fun _ _ _ _ => (arrows M M).add_mem
  · exact fun _ _ _ _ => aComp
lemma indecomp_endo {M:Valid k A} (hm:IsIndecomposable k M.val) {P:Rect M M}
    (hp:P ∈ arrows M M):IsUnit P ∨ IsNilpotent P:=by
  let S:=Algebra.adjoin k ({P}:Set (Rect M M))
  letI:IsArtinianRing S:=IsArtinianRing.of_finite k S
  let x:S:=⟨P,Algebra.subset_adjoin (Set.mem_singleton P)⟩
  have h:∀ u:S,u * u = u → u = 0 ∨ u = 1:=by
    intro u hu
    have hq:u.val ∈ arrows M M:=adjoin_arrow hp u.property
    have hi:u.val * u.val = u.val:=congrArg Subtype.val hu
    exact (indecomp_idem hm hq hi).imp Subtype.ext Subtype.ext
  rcases artinian_dichotomy h x with hu | hn
  · exact Or.inl (hu.map S.val)
  · exact Or.inr (hn.map S.val)
lemma arrow_inverse {M:Valid k A} (U:(Rect M M)ˣ) (hu:U.val ∈ arrows M M) :
    U.inv ∈ arrows M M:=by
  let P:=U.val.map (algebraMap k A)
  let Q:=U.inv.map (algebraMap k A)
  have hqp:Q * P = 1:=by
    dsimp only [Q,P]
    rw [← Matrix.map_mul,U.inv_val,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _)]
  have hpq:P * Q = 1:=by
    dsimp only [Q,P]
    rw [← Matrix.map_mul,U.val_inv,Matrix.map_one (algebraMap k A) (map_zero _) (map_one _)]
  change P * M.val.2 = M.val.2 * P at hu
  change Q * M.val.2 = M.val.2 * Q
  calc
    Q * M.val.2 = Q * (M.val.2 * P) * Q:=by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,hpq,Matrix.mul_one]
    _ = M.val.2 * Q:=by rw [← hu,← Matrix.mul_assoc,hqp,Matrix.one_mul]
lemma indecomp_add_unit {M:Valid k A} (hm:IsIndecomposable k M.val)
    {P Q:Rect M M} (hp:P ∈ arrows M M) (hq:Q ∈ arrows M M)
    (hu:IsUnit (P + Q)):IsUnit P ∨ IsUnit Q:=by
  obtain ⟨U,he⟩:=hu
  have hv:U.inv ∈ arrows M M:=arrow_inverse U (by
    rw [show U.val = P + Q from he]
    exact (arrows M M).add_mem hp hq)
  have hh:U.inv * P + U.inv * Q = 1:=by
    rw [← mul_add,← he]
    exact U.inv_val
  rcases indecomp_endo hm (aComp hv hp) with h | h
  · exact Or.inl (isUnit_of_mul_isUnit_right h)
  · have heq:1 - U.inv * P = U.inv * Q:=by
      rw [← hh,add_sub_cancel_left]
    have h':=h.isUnit_one_sub
    rw [heq] at h'
    exact Or.inr (isUnit_of_mul_isUnit_right h')
end LocalEndomorphisms
section Summands
def Rts (M N:Valid k A):Prop :=
  ∃ (U:Rect M N) (V:Rect N M),U ∈ arrows M N ∧ V ∈ arrows N M ∧ V * U = 1
set_option maxHeartbeats 800000 in
lemma thRet {D:Valid k A} (hd:IsIndecomposable k D.val) {S:Set (Valid k A)}
    (h:(1:Rect D D) ∈ thru S D D):∃ T ∈ S,Rts D T:=by
  haveI:Nonempty (Ix D):=⟨⟨0,hd.2.1⟩⟩
  have aux:∀ P ∈ thru S D D,IsUnit P → ∃ T ∈ S,Rts D T:=by
    intro P hp
    unfold thru at hp
    refine Submodule.span_induction
      (p:=fun X _ => IsUnit X → ∃ T ∈ S,Rts D T) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨T,ht,U,V,hu,hv,rfl⟩ ⟨L,hl⟩
      have ha:L.val ∈ arrows D D:=by
        rw [show L.val = V * U from hl]
        exact aComp hv hu
      refine ⟨T,ht,U,L.inv * V,hu,aComp (arrow_inverse L ha) hv,?_⟩
      rw [Matrix.mul_assoc,← hl]
      exact L.inv_val
    · intro hz
      exact (hz.ne_zero rfl).elim
    · intro X Y hx hy h1 h2 hu
      exact (indecomp_add_unit hd (thruLe S D D hx) (thruLe S D D hy) hu).elim h1 h2
    · intro c X _ ih hu
      rw [Algebra.smul_def] at hu
      exact ih (isUnit_of_mul_isUnit_right hu)
  exact aux 1 h isUnit_one
lemma retract_iso {M N:Valid k A} (hm:0 < M.val.1) (hn:IsIndecomposable k N.val)
    (h:Rts M N):IsIsomorphic k M.val N.val:=by
  obtain ⟨U,V,hu,hv,h⟩:=h
  have he:U * V * (U * V) = U * V:=by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V U,h,Matrix.one_mul]
  haveI:Nonempty (Ix M):=⟨⟨0,hm⟩⟩
  rcases indecomp_idem hn (aComp hu hv) he with hz | ho
  · have h0:(1:Rect M M) = 0:=by
      calc
        (1:Rect M M) = V * (U * V) * U:=by
          rw [← Matrix.mul_assoc,h,Matrix.one_mul,h]
        _ = 0:=by rw [hz,Matrix.mul_zero,Matrix.zero_mul]
    exact (one_ne_zero h0).elim
  · exact arrows_iso hu h ho
end Summands
section OperatorTests
variable {K:Type w} [Field K] [Algebra k K]
abbrev Column (K:Type w) (M:Valid k A):=Matrix (Ix M) (Fin 1) K
def op (f:A →ₗ[k] K) (M:Valid k A):Matrix (Ix M) (Ix M) K :=
  M.val.2.map f
lemma op_arrow {M N:Valid k A} {P:Rect M N} (hp:P ∈ arrows M N) (f:A →ₗ[k] K) :
    P.map (algebraMap k K) * op f M = op f N * P.map (algebraMap k K):=by
  have hl (c:k) (x:A) :
      f (algebraMap k A c * x) = algebraMap k K c * f x:=by
    rw [← Algebra.smul_def,map_smul,Algebra.smul_def]
  have hr (c:k) (x:A) :
      f (x * algebraMap k A c) = f x * algebraMap k K c:=by
    rw [mul_comm,hl,mul_comm]
  ext i j
  have h:=congrArg f (Matrix.ext_iff.mpr (arrow_iff.mp hp) i j)
  simpa only [op,Matrix.mul_apply,Matrix.map_apply,map_sum,hl,hr] using h
lemma op_arrow_pow {M N:Valid k A} {P:Rect M N} (hp:P ∈ arrows M N)
    (f:A →ₗ[k] K) (n:ℕ) :
    P.map (algebraMap k K) * (op f M) ^ n = (op f N) ^ n * P.map (algebraMap k K):=by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.mul_one,Matrix.one_mul]
  | succ n ih =>
    rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,
      op_arrow hp f,← Matrix.mul_assoc]
def Preserved (H:∀ M:Valid k A,Submodule K (Column K M)):Prop :=
  ∀ (M N:Valid k A) (P:Rect M N),P ∈ arrows M N →
    ∀ x ∈ H M,P.map (algebraMap k K) * x ∈ H N
variable {H J:∀ M:Valid k A,Submodule K (Column K M)}
set_option maxHeartbeats 800000 in
lemma through_transfer (hh:Preserved H) (hj:Preserved J) {M:Valid k A}
    {S:Set (Valid k A)} (h:(1:Rect M M) ∈ thru S M M)
    (hs:∀ T ∈ S,H T ≤ J T):H M ≤ J M:=by
  intro x hx
  have aux:∀ P ∈ thru S M M,P.map (algebraMap k K) * x ∈ J M:=by
    intro P hp
    unfold thru at hp
    refine Submodule.span_induction
      (p:=fun U _ => U.map (algebraMap k K) * x ∈ J M) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨T,ht,U,V,hu,hv,rfl⟩
      rw [Matrix.map_mul,Matrix.mul_assoc]
      exact hj T M V hv _ (hs T ht (hh M T U hu x hx))
    · rw [Matrix.map_zero (algebraMap k K) (map_zero _),Matrix.zero_mul]
      exact (J M).zero_mem
    · intro U V _ _ hu hv
      rw [Matrix.map_add (algebraMap k K) (map_add _),Matrix.add_mul]
      exact (J M).add_mem hu hv
    · intro c U _ hu
      have he:∀ a:k,algebraMap k K (c • a) = c • algebraMap k K a:=by
        intro a
        rw [smul_eq_mul,map_mul,Algebra.smul_def]
      rw [Matrix.map_smul (algebraMap k K) c he,Matrix.smul_mul,
        ← IsScalarTower.algebraMap_smul K c]
      exact (J M).smul_mem _ hu
  have h1:=aux 1 h
  rwa [Matrix.map_one (algebraMap k K) (map_zero _) (map_one _),Matrix.one_mul] at h1
def killed (T:Set (A →ₗ[k] K)) (M:Valid k A):Submodule K (Column K M) where
  carrier:={x | ∀ f ∈ T,op f M * x = 0}
  zero_mem':=fun f _ => Matrix.mul_zero _
  add_mem':=by
    intro x y hx hy f hf
    rw [Matrix.mul_add,hx f hf,hy f hf,add_zero]
  smul_mem':=by
    intro c x hx f hf
    rw [Matrix.mul_smul,hx f hf,smul_zero]
lemma killed_preserved (T:Set (A →ₗ[k] K)):Preserved (killed T):=by
  intro M N P hp x hx f hf
  rw [← Matrix.mul_assoc,← op_arrow hp f,Matrix.mul_assoc,hx f hf,Matrix.mul_zero]
def powerImage (T:Set (A →ₗ[k] K)) (f:A →ₗ[k] K) (n:ℕ) (M:Valid k A) :
    Submodule K (Column K M) where
  carrier:={x | ∃ y ∈ killed T M,(op f M) ^ n * y = x}
  zero_mem':=⟨0,(killed T M).zero_mem,Matrix.mul_zero _⟩
  add_mem':=by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x + y,(killed T M).add_mem hx hy,Matrix.mul_add _ _ _⟩
  smul_mem':=by
    rintro c _ ⟨x,hx,rfl⟩
    exact ⟨c • x,(killed T M).smul_mem c hx,Matrix.mul_smul _ _ _⟩
lemma image_preserved (T:Set (A →ₗ[k] K)) (f:A →ₗ[k] K) (n:ℕ) :
    Preserved (powerImage T f n):=by
  rintro M N P hp _ ⟨x,hx,rfl⟩
  refine ⟨_,killed_preserved T M N P hp x hx,?_⟩
  rw [← Matrix.mul_assoc,← op_arrow_pow hp f n,Matrix.mul_assoc]
def Passes (T:Set (A →ₗ[k] K)) (f:A →ₗ[k] K) (n:ℕ) (M:Valid k A):Prop :=
  killed (insert f T) M ≤ powerImage T f n M
def HasSlice (f:A →ₗ[k] K) (M:Valid k A):Prop :=
  ∃ H:Matrix (Ix M) (Ix M) K,op f M * H = H * op f M + 1
lemma slice_passes {f:A →ₗ[k] K} {M:Valid k A} (hm:HasSlice f M) :
    Passes ∅ f 1 M:=by
  obtain ⟨H,hh⟩:=hm
  intro x hx
  have hfx:op f M * x = 0:=hx f (Set.mem_insert _ _)
  refine ⟨H * x,fun g hg => (Set.notMem_empty g hg).elim,?_⟩
  rw [pow_one,← Matrix.mul_assoc,hh,Matrix.add_mul,Matrix.mul_assoc,
    hfx,Matrix.mul_zero,Matrix.one_mul,zero_add]
lemma fails_of_vector {f:A →ₗ[k] K} {M:Valid k A} (x:Column K M)
    (hx:op f M * x = 0) (hy:∀ y:Column K M,op f M * y ≠ x):¬ Passes ∅ f 1 M:=by
  intro h
  have h':x ∈ killed (insert f (∅:Set (A →ₗ[k] K))) M:=by
    intro g hg
    have he:g = f:=by simpa using hg
    rwa [he]
  obtain ⟨y,_,hxy⟩:=h h'
  rw [pow_one] at hxy
  exact hy y hxy
end OperatorTests
section Distributions
open scoped TensorProduct
open WithConv
abbrev Dist (k:Type u) [Field k] (A:Type v) [CommRing A] [Algebra k A] :=
  WithConv (A →ₗ[k] k)
noncomputable instance (priority := 2000) distAddCommGroup (k:Type u) [Field k]
    (A:Type v) [CommRing A] [Algebra k A] : AddCommGroup (Dist k A):=
  { (WithConv.equiv (A →ₗ[k] k)).addCommGroup with
      toAddCommMonoid := (WithConv.equiv (A →ₗ[k] k)).addCommMonoid }
lemma dist_ext {x y:A} (h:∀ f:Dist k A,f x = f y):x = y:=by
  apply Module.eval_apply_injective k
  exact LinearMap.ext (fun f => h (toConv f))
def distProduct (f g:Dist k A):Dist k A :=
  toConv ((LinearMap.mul' k k).comp
    ((TensorProduct.map f.ofConv g.ofConv).comp (Coalgebra.comul (R:=k))))
lemma dist_one (a:A):(1:Dist k A) a = Coalgebra.counit (R:=k) a:=rfl
lemma dist_mul (f g:Dist k A) (a:A) :
    (f * g) a = TensorProduct.dualDistrib k A A (f.ofConv ⊗ₜ[k] g.ofConv)
      (Coalgebra.comul (R:=k) a):=by
  let d:=Coalgebra.Repr.arbitrary k a
  rewrite [d.convMul_apply,← d.eq,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => rfl)
lemma eval_mul (M:Valid k A) (f g:Dist k A) :
    op (f * g).ofConv M = op f.ofConv M * op g.ofConv M:=by
  ext i j
  change (f * g) (M.val.2 i j) = _
  rewrite [dist_mul,M.property.2,map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)
lemma eval_one (M:Valid k A):op (1:Dist k A).ofConv M = 1:=by
  ext i j
  rw [Matrix.one_apply]
  exact M.property.1 i j
lemma dist_arrow {M N:Valid k A} {P:Rect M N} :
    P ∈ arrows M N ↔ ∀ f:Dist k A,P * op f.ofConv M = op f.ofConv N * P:=by
  constructor
  · intro hp f
    have h:=op_arrow hp f.ofConv
    have he:P.map (algebraMap k k) = P:=rfl
    rwa [he] at h
  · intro hp
    rw [arrow_iff]
    ext i j
    apply dist_ext (k:=k)
    intro f
    have hl (c:k) (a:A):f (algebraMap k A c * a) = c * f a:=by
      change f.ofConv (algebraMap k A c * a) = c * f.ofConv a
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
    have hr (c:k) (a:A):f (a * algebraMap k A c) = f a * c:=by
      rw [mul_comm,hl,mul_comm]
    change f.ofConv _ = f.ofConv _
    simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,hl,hr,op] using
      Matrix.ext_iff.mpr (hp f) i j
variable [Module.Finite k A]
lemma dist_tensor_ext {x y:A ⊗[k] A}
    (h:∀ f g:Dist k A,TensorProduct.dualDistrib k A A (f.ofConv ⊗ₜ[k] g.ofConv) x =
      TensorProduct.dualDistrib k A A (f.ofConv ⊗ₜ[k] g.ofConv) y):x = y:=by
  apply Module.eval_apply_injective k
  apply LinearMap.ext
  intro φ
  obtain ⟨z,rfl⟩:=(TensorProduct.dualDistribEquiv k A A).surjective φ
  change TensorProduct.dualDistrib k A A z x = TensorProduct.dualDistrib k A A z y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  | tmul f g => exact h (toConv f) (toConv g)
  | add t u ht hu => rw [map_add,LinearMap.add_apply,LinearMap.add_apply,ht,hu]
lemma dist_coefficient (φ:Dist k A →ₗ[k] k):∃ a:A,∀ f:Dist k A,f a = φ f:=by
  let ψ:=φ.comp (WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap
  refine ⟨(Module.evalEquiv k A).symm ψ,?_⟩
  intro f
  exact Module.apply_evalEquiv_symm_apply k A f.ofConv ψ
set_option maxHeartbeats 800000 in
lemma dist_matrix {n:ℕ} (ρ:Dist k A →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ∃ B:Matrix (Fin n) (Fin n) A,IsRepresentation k ⟨n,B⟩ ∧
      ∀ f:Dist k A,B.map f.ofConv = ρ f:=by
  have hall (i j:Fin n):∃ a:A,∀ f:Dist k A,f a = ρ f i j:=by
    let φ:Dist k A →ₗ[k] k :=
      { toFun:=fun f => ρ f i j
        map_add':=by intro f g; rw [map_add,Matrix.add_apply]
        map_smul':=by intro c f; rewrite [map_smul,Matrix.smul_apply]; rfl }
    exact dist_coefficient φ
  choose b hb using hall
  let B:=Matrix.of b
  refine ⟨B,⟨?_,?_⟩,fun f => Matrix.ext (fun i j => hb i j f)⟩
  · intro i j
    change (1:Dist k A) (b i j) = _
    rw [hb,map_one,Matrix.one_apply]
  · intro i j
    apply dist_tensor_ext (k:=k)
    intro f g
    rw [← dist_mul,map_sum]
    change (f * g) (b i j) = ∑ l:Fin n,f (b i l) * g (b l j)
    simp only [hb,map_mul,Matrix.mul_apply]
variable {V:Type w} [AddCommGroup V] [Module k V]
lemma dist_model [Module.Finite k V] (ρ:Dist k A →ₐ[k] Module.End k V) :
    ∃ (M:Valid k A) (e:V ≃ₗ[k] (Ix M → k)),∀ (f:Dist k A) (v:V),
      Matrix.toLin' (op f.ofConv M) (e v) = e (ρ f v):=by
  let n:=Module.finrank k V
  let e:V ≃ₗ[k] (Fin n → k):=(Module.finBasis k V).equivFun
  let σ:Dist k A →ₐ[k] Matrix (Fin n) (Fin n) k :=
    LinearMap.toMatrixAlgEquiv'.toAlgHom.comp ((e.conjAlgEquiv k).toAlgHom.comp ρ)
  obtain ⟨B,hb,he⟩:=dist_matrix σ
  refine ⟨⟨⟨n,B⟩,hb⟩,e,?_⟩
  intro f v
  change Matrix.toLin' (B.map f.ofConv) (e v) = _
  rw [he]
  change Matrix.toLin' (LinearMap.toMatrix' (e.conjAlgEquiv k (ρ f))) (e v) = _
  rw [Matrix.toLin'_toMatrix',LinearEquiv.conjAlgEquiv_apply]
  change e (ρ f (e.symm (e v))) = _
  rw [LinearEquiv.symm_apply_apply]
end Distributions
section Translations
open WithConv
def Regular (ρ:Dist k A →ₐ[k] Module.End k A):Prop :=
  ∀ (f g:Dist k A) (a:A),g (ρ f a) = (g * f) a
def OppositeAction (f:Dist k A) (E:Module.End k A):Prop :=
  ∀ (g:Dist k A) (a:A),g (E a) = (f * g) a
lemma regular_counit {ρ:Dist k A →ₐ[k] Module.End k A} (h:Regular ρ)
    (f:Dist k A) (a:A):Coalgebra.counit (R:=k) (ρ f a) = f a:=by
  rw [← dist_one,h f 1 a,one_mul]
lemma opposite_counit {f:Dist k A} {E:Module.End k A} (h:OppositeAction f E)
    (a:A):Coalgebra.counit (R:=k) (E a) = f a:=by
  rw [← dist_one,h 1 a,mul_one]
lemma translation_commute {ρ:Dist k A →ₐ[k] Module.End k A} (h:Regular ρ)
    {f:Dist k A} {E:Module.End k A} (he:OppositeAction f E) (g:Dist k A) :
    Commute E (ρ g):=by
  apply LinearMap.ext
  intro a
  apply dist_ext (k:=k)
  intro x
  change x (E (ρ g a)) = x (ρ g (E a))
  rw [he x _,h g (f * x) _,h g x _,he (x * g) _,mul_assoc]
lemma regular_sum {ρ:Dist k A →ₐ[k] Module.End k A} (h:Regular ρ)
    (f:Dist k A) {a:A} {ι:Type*} (d:Coalgebra.Repr k a ι) :
    ρ f a = ∑ i ∈ d.index,f (d.right i) • d.left i:=by
  apply dist_ext (k:=k)
  intro g
  rw [h f g a,d.convMul_apply]
  change _ = g.ofConv _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rewrite [map_smul,smul_eq_mul,mul_comm]
  rfl
lemma opposite_sum {f:Dist k A} {E:Module.End k A} (h:OppositeAction f E)
    {a:A} {ι:Type*} (d:Coalgebra.Repr k a ι) :
    E a = ∑ i ∈ d.index,f (d.left i) • d.right i:=by
  apply dist_ext (k:=k)
  intro g
  rw [h g a,d.convMul_apply]
  change _ = g.ofConv _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_smul g.ofConv _ _).symm
open scoped TensorProduct
variable [Module.Finite k A]
lemma transpose_dist (L:Dist k A →ₗ[k] Dist k A) :
    ∃ E:Module.End k A,∀ (g:Dist k A) (a:A),g (E a) = L g a:=by
  have ht (a:A):∃ b:A,∀ g:Dist k A,g b = L g a:=by
    let φ:=(Module.Dual.eval k A a).comp ((WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap.comp L)
    exact dist_coefficient φ
  choose b hb using ht
  refine ⟨{ toFun:=b,map_add':=?_,map_smul':=?_ },fun g a => hb a g⟩
  · intro x y
    apply dist_ext (k:=k)
    intro g
    change g.ofConv _ = g.ofConv _
    rw [map_add,hb,hb,hb,map_add]
  · intro c x
    apply dist_ext (k:=k)
    intro g
    change g.ofConv (b (c • x)) = g.ofConv (c • b x)
    rw [map_smul,hb,hb,map_smul]
lemma opposite_exists (f:Dist k A):∃ E:Module.End k A,OppositeAction f E :=
  transpose_dist (LinearMap.mulLeft k f)
set_option maxHeartbeats 800000 in
lemma regular_exists (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]
    [Module.Finite k A] :
    ∃ ρ:Dist k A →ₐ[k] Module.End k A,Regular ρ:=by
  have ht (f:Dist k A) :
      ∃ E:Module.End k A,∀ (g:Dist k A) (a:A),g (E a) = (g * f) a :=
    transpose_dist (LinearMap.mulRight k f)
  choose D hd using ht
  let L:Dist k A →ₗ[k] Module.End k A :=
    { toFun:=D
      map_add':=by
        intro f g
        apply LinearMap.ext
        intro a
        apply dist_ext (k:=k)
        intro x
        change x (D (f + g) a) = x.ofConv (D f a + D g a)
        rw [hd,mul_add,ofConv_add,LinearMap.add_apply,map_add,hd,hd]
      map_smul':=by
        intro c f
        apply LinearMap.ext
        intro a
        apply dist_ext (k:=k)
        intro x
        change x (D (c • f) a) = x.ofConv (c • D f a)
        rw [hd,mul_smul_comm,ofConv_smul,LinearMap.smul_apply,map_smul,hd] }
  refine ⟨AlgHom.ofLinearMap L ?_ ?_,hd⟩
  · apply LinearMap.ext
    intro a
    apply dist_ext (k:=k)
    intro g
    change g (D 1 a) = g a
    rw [hd,mul_one]
  · intro f g
    apply LinearMap.ext
    intro a
    apply dist_ext (k:=k)
    intro x
    change x (D (f * g) a) = x (D f (D g a))
    rw [hd,hd,hd,mul_assoc]
end Translations
section DerivativeSlices
variable {B:Type v} [CommRing B] [Algebra k B]
def PR (D:Module.End k B):Prop :=
  ∀ a b,D (a * b) = D a * b + a * D b
variable {D E:Module.End k B}
lemma PR.at_one (h:PR D):D 1 = 0:=by
  have h':=h 1 1
  rw [mul_one,mul_one,one_mul] at h'
  exact add_left_cancel (h'.symm.trans (add_zero _).symm)
lemma PR.at_scalar (h:PR D) (c:k):D (algebraMap k B c) = 0:=by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h.at_one,smul_zero]
lemma PR.power (h:PR D) (a:B) (n:ℕ) :
    D (a ^ (n + 1)) = (n + 1:ℕ) * a ^ n * D a:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a (n + 1),h _ a,ih,pow_succ]
    push_cast
    ring
lemma PR.next (h:PR D) (a b:B) (n:ℕ) :
    D (a ^ (n + 1) * b) = a ^ n * ((n + 1:ℕ) * D a * b + a * D b):=by
  rw [h _ b,h.power,pow_succ]
  ring
lemma PR.leading (h:PR E) (q:B →ₐ[k] k)
    {a:B} (ha:q a = 0) (b:B) (n:ℕ) :
    q ((E ^ n) (a ^ n * b)) = (n.factorial:k) * q (E a) ^ n * q b:=by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ E,Module.End.mul_apply,h.next,ih,map_add,map_mul,map_mul,
      map_natCast,map_mul,ha,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
lemma PR.mixed (he:PR E) (hd:PR D) (q:B →ₐ[k] k)
    {a:B} (ha:q a = 0) {b:B} (hb:q b = 0) (heb:q (E b) = 0) (n:ℕ) :
    q (D ((E ^ n) (a ^ n * b))) = (n.factorial:k) * q (E a) ^ n * q (D b):=by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    let c:B:=(n + 1:ℕ) * E a * b + a * E b
    have hc:q c = 0:=by simp [c,hb,ha]
    have hec:q (E c) = 0:=by
      dsimp only [c]
      rw [map_add,he _ b,he a (E b)]
      simp [hb,heb,ha]
    have hdc:q (D c) = (n + 1:ℕ) * q (E a) * q (D b):=by
      dsimp only [c]
      rw [map_add,hd _ b,hd a (E b)]
      simp [hb,ha,heb]
    rw [pow_succ E,Module.End.mul_apply,he.next,ih (b:=c) hc hec,hdc,
      Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
lemma PR.inverse_killed (h:PR D) (u:Bˣ) (hu:D u.val = 0) :
    D u.inv = 0:=by
  have he:=h u.inv u.val
  rw [u.inv_val,h.at_one,hu,mul_zero,add_zero] at he
  calc
    D u.inv = D u.inv * u.val * u.inv:=by rw [mul_assoc,u.val_inv,mul_one]
    _ = 0:=by rw [← he,zero_mul]
lemma slice_from_unit (hd:PR D) (he:PR E) (hc:Commute E D)
    {m:ℕ} (hm:0 < m) (hn:D ^ (m + 1) = 0) {b:B} (hb:E b = 0)
    (hu:IsUnit ((D ^ m) b)):∃ t:B,E t = 0 ∧ D t = 1:=by
  have hE (n:ℕ):E ((D ^ n) b) = 0:=by
    rw [← Module.End.mul_apply,(hc.pow_right n).eq,Module.End.mul_apply,hb,map_zero]
  obtain ⟨u,hu⟩:=hu
  have hv:u.val = (D ^ m) b:=hu
  have hdu:D u.val = 0:=by
    rw [hv,← Module.End.mul_apply,← pow_succ',hn,LinearMap.zero_apply]
  have heu:E u.val = 0:=by rw [hv,hE]
  refine ⟨(D ^ (m - 1)) b * u.inv,?_,?_⟩
  · rw [he _ u.inv,hE,he.inverse_killed u heu,zero_mul,mul_zero,add_zero]
  · rw [hd _ u.inv,hd.inverse_killed u hdu,mul_zero,add_zero,← Module.End.mul_apply,
      ← pow_succ',Nat.sub_add_cancel hm,← hv,u.val_inv]
end DerivativeSlices
section KernelTests
variable {V:Type w} [AddCommGroup V] [Module k V]
set_option maxHeartbeats 800000 in
lemma restrict_action (ρ:Dist k A →ₐ[k] Module.End k V) (W:Submodule k V)
    (h:∀ f:Dist k A,∀ x ∈ W,ρ f x ∈ W) :
    ∃ σ:Dist k A →ₐ[k] Module.End k W,∀ f:Dist k A,∀ x:W,
      (σ f x).val = ρ f x.val:=by
  let L:Dist k A →ₗ[k] Module.End k W :=
    { toFun:=fun f => (ρ f).restrict (h f)
      map_add':=by
        intro f g
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ (f + g) x.val = ρ f x.val + ρ g x.val
        rw [map_add,LinearMap.add_apply]
      map_smul':=by
        intro c f
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ (c • f) x.val = c • ρ f x.val
        rw [map_smul,LinearMap.smul_apply] }
  refine ⟨AlgHom.ofLinearMap L ?_ ?_,fun _ _ => rfl⟩
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rewrite [map_one]
    rfl
  · intro f g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (f * g) x.val = ρ f (ρ g x.val)
    rw [map_mul,Module.End.mul_apply]
section ExtendedTests
variable {K W:Type*} [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
lemma fails_of_linear {M:Valid k A} {f:A →ₗ[k] K} (D:Module.End K W)
    (e:W ≃ₗ[K] (Ix M → K)) (he:∀ v,Matrix.toLin' (op f M) (e v) = e (D v))
    (x:W) (hx:D x = 0) (hy:∀ y,D y ≠ x):¬ Passes ∅ f 1 M:=by
  refine fails_of_vector (Matrix.replicateCol (Fin 1) (e x)) ?_ ?_
  · have h:=he x
    rw [hx,map_zero] at h
    exact Matrix.ext fun i _ => congrFun h i
  · intro y h
    obtain ⟨v,hv⟩:=e.surjective (fun i => y i 0)
    apply hy v
    apply e.injective
    rw [← he,hv]
    exact funext fun i => Matrix.ext_iff.mpr h i 0
lemma slice_of_linear {M:Valid k A} {f:A →ₗ[k] K} (D:Module.End K W)
    (e:W ≃ₗ[K] (Ix M → K)) (he:∀ v,Matrix.toLin' (op f M) (e v) = e (D v))
    (H:Module.End K W) (hh:∀ v,D (H v) = H (D v) + v):HasSlice f M:=by
  let J:=e.conjAlgEquiv K H
  have hj (v:W):J (e v) = e (H v):=by
    change e (H (e.symm (e v))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨LinearMap.toMatrix' J,?_⟩
  apply Matrix.toLin'.injective
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_one,
    Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩:=e.surjective w
  rw [LinearMap.comp_apply,hj,he,hh,map_add,LinearMap.add_apply,LinearMap.comp_apply,
    he,hj,LinearMap.id_apply]
end ExtendedTests
end KernelTests
section TranslationTrace
open scoped TensorProduct
set_option maxHeartbeats 1200000 in
lemma translation_equiv (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]
    [Module.Finite k A] :
    ∃ e:(A ⊗[k] A) ≃ₐ[A] (A ⊗[k] A),∀ x:A,
      e (1 ⊗ₜ[k] x) = Coalgebra.comul (R:=k) x:=by
  let δ:=Coalgebra.comul (R:=k) (A:=A)
  let S:=HopfAlgebra.antipode k (A:=A)
  let T:(A ⊗[k] A) →ₐ[A] (A ⊗[k] A) :=
    AlgHom.liftEquiv k A A (A ⊗[k] A) (Bialgebra.comulAlgHom k A)
  let F:=(LinearMap.mul' k A).comp (S.rTensor A)
  let e:=(TensorProduct.assoc k A A A).symm
  have ht (x y:A):T (x ⊗ₜ[k] y) = x • δ y:=rfl
  have hF (x:A) (z:A ⊗[k] A):F.rTensor A (e (x ⊗ₜ[k] z)) = S x • z:=by
    induction z using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero,map_zero,map_zero,smul_zero]
    | tmul a b =>
      change (S x * a) ⊗ₜ[k] b = S x • (a ⊗ₜ[k] b)
      rfl
    | add z w hz hw => rw [TensorProduct.tmul_add,map_add,map_add,hz,hw,smul_add]
  have hT (z:A ⊗[k] A) :
      T (S.rTensor A z) = F.rTensor A (e (δ.lTensor A z)):=by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => rw [LinearMap.rTensor_tmul,ht,LinearMap.lTensor_tmul,hF]
    | add z w hz hw => rw [map_add,map_add,map_add,map_add,map_add,hz,hw]
  have hg (x:A):T (S.rTensor A (δ x)) = 1 ⊗ₜ[k] x:=by
    have hc:e (δ.lTensor A (δ x)) = δ.rTensor A (δ x) :=
      Coalgebra.coassoc_symm_apply x
    have hs:F.comp δ = (Algebra.linearMap k A).comp (Coalgebra.counit (R:=k)) :=
      HopfAlgebra.mul_antipode_rTensor_comul
    rw [hT,hc,← LinearMap.rTensor_comp_apply,hs,LinearMap.rTensor_comp_apply]
    change (Algebra.linearMap k A).rTensor A ((Coalgebra.counit (R:=k)).rTensor A
      (Coalgebra.comul x)) = _
    rw [Coalgebra.rTensor_counit_comul,LinearMap.rTensor_tmul]
    change (algebraMap k A 1) ⊗ₜ[k] x = _
    rw [map_one]
  have hs:Function.Surjective T:=by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero T⟩
    | tmul a b =>
      refine ⟨a • S.rTensor A (δ b),?_⟩
      rw [map_smul,hg,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    | add z w hz hw =>
      obtain ⟨u,rfl⟩:=hz
      obtain ⟨v,rfl⟩:=hw
      exact ⟨u + v,map_add T u v⟩
  have hi:Function.Injective T :=
    (LinearMap.injective_iff_surjective (f:=T.toLinearMap.restrictScalars k)).mpr hs
  have hbij:Function.Bijective ⇑T:=show Function.Injective ⇑T ∧ Function.Surjective ⇑T from ⟨hi,hs⟩
  refine ⟨AlgEquiv.ofBijective T hbij,fun x => ?_⟩
  rewrite [AlgEquiv.ofBijective_apply,ht,one_smul]
  rfl
def InvariantAverage (τ:A →ₗ[k] k) (L:A ⊗[k] A →ₗ[A] A):Prop :=
  (∀ a,L (1 ⊗ₜ[k] a) = algebraMap k A (τ a)) ∧
    ∀ a,L (Coalgebra.comul (R:=k) a) = algebraMap k A (τ a)
lemma invariant_trace (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]
    [Module.Finite k A] :
    InvariantAverage (Algebra.trace k A) (Algebra.trace A (A ⊗[k] A)):=by
  have ht (a:A) :
      Algebra.trace A (A ⊗[k] A) (1 ⊗ₜ[k] a) = algebraMap k A (Algebra.trace k A a):=by
    rw [Algebra.trace_apply,← Algebra.baseChange_lmul,LinearMap.trace_baseChange,
      Algebra.trace_apply]
  obtain ⟨e,he⟩:=translation_equiv k A
  refine ⟨ht,fun a => ?_⟩
  rw [← he,Algebra.trace_eq_of_algEquiv,ht]
end TranslationTrace
section Averaging
open scoped TensorProduct
lemma right_inverse (M:Valid k A) :
    M.val.2 * M.val.2.map (HopfAlgebra.antipode k) = 1:=by
  ext i j
  let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
    ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
  have hd:=HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit d
  rw [M.property.1] at hd
  rw [Matrix.one_apply,← show algebraMap k A (if i = j then 1 else 0) =
    (if i = j then 1 else 0:A) by split <;> simp]
  exact hd
lemma left_inverse (M:Valid k A) :
    M.val.2.map (HopfAlgebra.antipode k) * M.val.2 = 1:=by
  ext i j
  let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
    ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
  have hd:=HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit d
  rw [M.property.1] at hd
  rw [Matrix.one_apply,← show algebraMap k A (if i = j then 1 else 0) =
    (if i = j then 1 else 0:A) by split <;> simp]
  exact hd
variable {ι κ ν:Type*} [Fintype κ] {S:Type*} [CommRing S] [Algebra A S]
lemma linear_mul_left (L:S →ₗ[A] A) (P:Matrix ι κ A) (Q:Matrix κ ν S) :
    (P.map (algebraMap A S) * Q).map L = P * Q.map L:=by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
lemma linear_mul_right (L:S →ₗ[A] A) (P:Matrix ι κ S) (Q:Matrix κ ν A) :
    (P * Q.map (algebraMap A S)).map L = P.map L * Q:=by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
lemma cancel_right {R':Type*} [CommRing R'] [DecidableEq κ]
    {P Q:Matrix ι κ R'} {T U:Matrix κ κ R'} (ht:T * U = 1)
    (he:P * T = Q * T):P = Q:=by
  have h:=congrArg (fun X:Matrix ι κ R' => X * U) he
  rwa [Matrix.mul_assoc,Matrix.mul_assoc,ht,Matrix.mul_one,Matrix.mul_one] at h
variable {M N:Valid k A}
set_option maxHeartbeats 1200000 in
lemma conjugation_comul (P:Rect M N) (B:Matrix (Ix N) (Ix M) A)
    (hB:B * M.val.2 = N.val.2 * P.map (algebraMap k A)) :
    B.map (Bialgebra.comulAlgHom k A) * M.val.2.map (algebraMap A (A ⊗[k] A)) =
      N.val.2.map (algebraMap A (A ⊗[k] A)) *
        B.map (Algebra.TensorProduct.includeRight:A →ₐ[k] A ⊗[k] A):=by
  let δ:=Bialgebra.comulAlgHom k A
  let l:A →ₐ[k] A ⊗[k] A:=Algebra.TensorProduct.includeLeft
  let r:A →ₐ[k] A ⊗[k] A:=Algebra.TensorProduct.includeRight
  have hm:M.val.2.map δ = M.val.2.map l * M.val.2.map r :=
    ((rep_matrix M.val).mp M.property).2
  have hn:N.val.2.map δ = N.val.2.map l * N.val.2.map r :=
    ((rep_matrix N.val).mp N.property).2
  have hb (f:A →ₐ[k] A ⊗[k] A) :
      B.map f * M.val.2.map f = N.val.2.map f * P.map (algebraMap k (A ⊗[k] A)):=by
    rw [← Matrix.map_mul,hB,Matrix.map_mul,map_scalars]
  have hi:M.val.2.map r * (M.val.2.map (HopfAlgebra.antipode k)).map r = 1:=by
    rw [← Matrix.map_mul,right_inverse,Matrix.map_one r (map_zero _) (map_one _)]
  change B.map δ * M.val.2.map l = N.val.2.map l * B.map r
  apply cancel_right hi
  rw [Matrix.mul_assoc,← hm,hb δ,hn,Matrix.mul_assoc,Matrix.mul_assoc,hb r]
lemma average_arrow {τ:A →ₗ[k] k} {L:A ⊗[k] A →ₗ[A] A} (ht:InvariantAverage τ L)
    (P:Rect M N) (B:Matrix (Ix N) (Ix M) A)
    (hB:B * M.val.2 = N.val.2 * P.map (algebraMap k A)) :
    B.map τ ∈ arrows M N:=by
  let r:A →ₐ[k] A ⊗[k] A:=Algebra.TensorProduct.includeRight
  have hd:(B.map (Bialgebra.comulAlgHom k A)).map L = (B.map τ).map (algebraMap k A) :=
    Matrix.ext (fun i j => ht.2 (B i j))
  have hr:(B.map r).map L = (B.map τ).map (algebraMap k A) :=
    Matrix.ext (fun i j => ht.1 (B i j))
  have h:=congrArg (fun X:Matrix (Ix N) (Ix M) (A ⊗[k] A) => X.map L)
    (conjugation_comul (M:=M) (N:=N) P B hB)
  rw [linear_mul_right,linear_mul_left,hd,hr] at h
  exact arrow_iff.mpr h
lemma averaged {τ:A →ₗ[k] k} {L:A ⊗[k] A →ₗ[A] A} (ht:InvariantAverage τ L)
    (P:Rect M N) :
    (N.val.2 * P.map (algebraMap k A) * M.val.2.map (HopfAlgebra.antipode k)).map τ ∈
      arrows M N:=by
  apply average_arrow ht P
  rw [Matrix.mul_assoc,left_inverse,Matrix.mul_one]
end Averaging
section RegularGenerator
open scoped TensorProduct
variable {M N:Valid k A}
lemma inverse_intertwines {U:Rect M N} (hu:U ∈ arrows M N) :
    N.val.2.map (HopfAlgebra.antipode k) * U.map (algebraMap k A) =
      U.map (algebraMap k A) * M.val.2.map (HopfAlgebra.antipode k):=by
  apply cancel_right (right_inverse M)
  rw [Matrix.mul_assoc,arrow_iff.mp hu,← Matrix.mul_assoc,left_inverse N,Matrix.one_mul,
    Matrix.mul_assoc,left_inverse M,Matrix.mul_one]
lemma map_matrix_sum {R' S' ι ι' ι'':Type*} [AddCommMonoid R'] [AddCommMonoid S']
    [Fintype ι] {F:Type*} [FunLike F R' S'] [AddMonoidHomClass F R' S'] (f:F)
    (B:ι → Matrix ι' ι'' R') :
    (∑ i,B i).map f = ∑ i,(B i).map f:=by
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]
set_option maxHeartbeats 1000000 in
lemma factor_by_average {τ:A →ₗ[k] k} {L:A ⊗[k] A →ₗ[A] A} (ht:InvariantAverage τ L)
    (hn:τ 1 ≠ 0) {ι:Type*} [Fintype ι] (U:ι → Rect M N) (P:ι → Rect N M)
    (hu:∀ i,U i ∈ arrows M N) (hp:∑ i,P i * U i = 1) :
    (1:Rect M M) ∈ thru {N} M M:=by
  let B:=fun i => M.val.2 * (P i).map (algebraMap k A) *
    N.val.2.map (HopfAlgebra.antipode k)
  have hb (i:ι):(B i).map τ ∈ arrows N M:=averaged ht (P i)
  have he (i:ι) :
      (B i).map τ * U i =
        (M.val.2 * (P i * U i).map (algebraMap k A) *
          M.val.2.map (HopfAlgebra.antipode k)).map τ:=by
    dsimp only [B]
    rw [← linear_mul_right,Matrix.mul_assoc,inverse_intertwines (hu i),
      ← Matrix.mul_assoc,Matrix.map_mul (f:=algebraMap k A),Matrix.mul_assoc M.val.2]
  have h:(∑ i,(B i).map τ * U i) ∈ thru {N} M M:=by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span ⟨N,Set.mem_singleton N,U i,(B i).map τ,hu i,hb i,rfl⟩
  simp only [he] at h
  rw [← map_matrix_sum,← Matrix.sum_mul,← Matrix.mul_sum,← map_matrix_sum,hp,
    Matrix.map_one (algebraMap k A) (map_zero _) (map_one _),Matrix.mul_one,right_inverse] at h
  have h1:(1:Matrix (Ix M) (Ix M) A).map τ = τ 1 • (1:Rect M M):=by
    ext i j
    simp only [Matrix.map_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  rw [h1] at h
  have h':=(thru {N} M M).smul_mem (τ 1)⁻¹ h
  rwa [inv_smul_smul₀ hn] at h'
set_option maxHeartbeats 1000000 in
lemma coefficient_arrows {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    (e:A ≃ₗ[k] (Ix N → k)) (he:∀ (f:Dist k A) (a:A),
      Matrix.toLin' (op f.ofConv N) (e a) = e (ρ f a)) (M:Valid k A) :
    ∃ (U:Ix M → Rect M N) (P:Ix M → Rect N M),
      (∀ i,U i ∈ arrows M N) ∧ ∑ i,P i * U i = 1:=by
  let U:Ix M → Rect M N:=fun i => Matrix.of fun l j => e (M.val.2 i j) l
  let F:Ix M → ((Ix N → k) →ₗ[k] (Ix M → k)):=fun i =>
    (LinearMap.toSpanSingleton k (Ix M → k) (Pi.single i 1)).comp
      ((Coalgebra.counit (R:=k)).comp e.symm.toLinearMap)
  let P:Ix M → Rect N M:=fun i => LinearMap.toMatrix' (F i)
  refine ⟨U,P,?_,?_⟩
  · intro i
    rw [dist_arrow]
    intro f
    ext l j
    let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
      ⟨Finset.univ,fun t => M.val.2 i t,fun t => M.val.2 t j,(M.property.2 i j).symm⟩
    change (U i * op f.ofConv M) l j = Matrix.toLin' (op f.ofConv N) (e (M.val.2 i j)) l
    rw [he,regular_sum hr f d,map_sum,Finset.sum_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro t _
    rewrite [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  · have hv (i l j:Ix M):(P i * U i) l j =
        (if l = i then (if i = j then 1 else 0) else 0):=by
      change Matrix.toLin' (LinearMap.toMatrix' (F i)) (e (M.val.2 i j)) l = _
      rw [Matrix.toLin'_toMatrix']
      change (Coalgebra.counit (R:=k) (e.symm (e (M.val.2 i j))) •
        (Pi.single i 1:Ix M → k)) l = _
      rw [LinearEquiv.symm_apply_apply,M.property.1,Pi.smul_apply,Pi.single_apply,
        smul_eq_mul]
      split_ifs <;> simp
    ext i j
    rw [Matrix.sum_apply,Matrix.one_apply]
    simp only [hv,Finset.sum_ite_eq,Finset.mem_univ,if_true]
theorem one_generator_of_average [Module.Finite k A] {τ:A →ₗ[k] k}
    {L:A ⊗[k] A →ₗ[A] A} (ht:InvariantAverage τ L) (hn:τ 1 ≠ 0) :
    ∃ N:Valid k A,∀ M:Valid k A,(1:Rect M M) ∈ thru {N} M M:=by
  obtain ⟨ρ,hr⟩:=regular_exists k A
  obtain ⟨N,e,he⟩:=dist_model ρ
  refine ⟨N,fun M => ?_⟩
  obtain ⟨U,P,hu,hp⟩:=coefficient_arrows (N:=N) hr e he M
  exact factor_by_average ht hn U P hu hp
end RegularGenerator
section SummandList
lemma retract_trans {D M N:Valid k A} (hm:Rts D M) (hn:Rts M N) :
    Rts D N:=by
  obtain ⟨U,V,hu,hv,h⟩:=hm
  obtain ⟨P,Q,hp,hq,he⟩:=hn
  refine ⟨P * U,V * Q,aComp hp hu,aComp hv hq,?_⟩
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Q P U,he,Matrix.one_mul,h]
lemma retract_of_iso {M N:Valid k A} (h:IsIsomorphic k M.val N.val):Rts M N:=by
  obtain ⟨P,Q,hp,hq,hqp,_⟩:=iso_arrows (M:=M) (N:=N) h
  exact ⟨P,Q,hp,hq,hqp⟩
set_option maxHeartbeats 800000 in
lemma retract_plus {D M N:Valid k A} (hd:IsIndecomposable k D.val)
    (h:Rts D (plus M N)):Rts D M ∨ Rts D N:=by
  obtain ⟨U,V,hu,hv,he⟩:=h
  obtain ⟨a,b,c,d,ha,hb,hc,hd',_,_,_,_,hab⟩:=sum_arrows M N
  have ht:(1:Rect D D) ∈ thru {M,N} D D:=by
    have h1:V * a * (c * U) + V * b * (d * U) = 1:=by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc (V * b) d U,← Matrix.add_mul,
        Matrix.mul_assoc V a c,Matrix.mul_assoc V b d,← Matrix.mul_add,hab,
        Matrix.mul_one,he]
    rw [← h1]
    exact (thru {M,N} D D).add_mem
      (Submodule.subset_span ⟨M,Set.mem_insert _ _,c * U,V * a,
        aComp hc hu,aComp hv ha,rfl⟩)
      (Submodule.subset_span ⟨N,Set.mem_insert_of_mem _ (Set.mem_singleton N),d * U,
        V * b,aComp hd' hu,aComp hv hb,rfl⟩)
  obtain ⟨T,ht',hh⟩:=thRet hd ht
  have hs:T = M ∨ T = N:=by simpa using ht'
  rcases hs with rfl | rfl
  · exact Or.inl hh
  · exact Or.inr hh
set_option maxHeartbeats 1000000 in
lemma summand_list (M:Valid k A) :
    ∃ s:Finset (MatrixModel A),(∀ X ∈ s,IsIndecomposable k X) ∧
      ∀ D:Valid k A,IsIndecomposable k D.val → Rts D M →
        ∃ X ∈ s,IsIsomorphic k D.val X:=by
  classical
  let P:MatrixModel A → Prop:=fun B => ∀ h:IsRepresentation k B,
    ∃ s:Finset (MatrixModel A),(∀ X ∈ s,IsIndecomposable k X) ∧
      ∀ D:Valid k A,IsIndecomposable k D.val → Rts D ⟨B,h⟩ →
        ∃ X ∈ s,IsIsomorphic k D.val X
  refine induction_rep (P:=P) ?_ ?_ ?_ M.val M.property M.property
  · intro B _ hz h
    refine ⟨∅,by simp,?_⟩
    rintro D hd ⟨U,V,_,_,he⟩
    haveI:Nonempty (Ix D):=⟨⟨0,hd.2.1⟩⟩
    have hpos:0 < B.1 :=
      pos_middle (M:=D) (N:=⟨B,h⟩) (I:=V) (R:=U) (by rw [he]; exact one_ne_zero)
    exact (Nat.ne_of_gt hpos hz).elim
  · intro B hb h
    refine ⟨{B},?_,fun D hd hu => ⟨B,Finset.mem_singleton_self _,?_⟩⟩
    · simpa using hb
    · exact retract_iso hd.2.1 hb hu
  · intro B U V _ hu hv he hU hV h
    obtain ⟨s,hs,hs'⟩:=hU hu
    obtain ⟨t,ht,ht'⟩:=hV hv
    refine ⟨s ∪ t,?_,?_⟩
    · intro X hx
      exact (Finset.mem_union.mp hx).elim (hs X) (ht X)
    · intro D hd hr
      have h':Rts (⟨B,h⟩:Valid k A) (plus ⟨U,hu⟩ ⟨V,hv⟩):=retract_of_iso he
      rcases retract_plus hd (retract_trans hr h') with hy | hy
      · obtain ⟨X,hx,hi⟩:=hs' D hd hy
        exact ⟨X,Finset.mem_union_left _ hx,hi⟩
      · obtain ⟨X,hx,hi⟩:=ht' D hd hy
        exact ⟨X,Finset.mem_union_right _ hx,hi⟩
theorem finite_of_generator (M:Valid k A)
    (h:∀ D:Valid k A,(1:Rect D D) ∈ thru {M} D D) :
    HasFiniteRepresentationType k A:=by
  obtain ⟨s,hs,hc⟩:=summand_list M
  refine ⟨s,hs,fun X hx => ?_⟩
  let D:Valid k A:=⟨X,hx.1⟩
  obtain ⟨T,ht,hu⟩:=thRet (D:=D) hx (h D)
  have he:T = M:=Set.mem_singleton_iff.mp ht
  exact hc D hx (he ▸ hu)
open scoped TensorProduct
theorem finite_of_average [Module.Finite k A] {τ:A →ₗ[k] k}
    {L:A ⊗[k] A →ₗ[A] A} (ht:InvariantAverage τ L) (hn:τ 1 ≠ 0) :
    HasFiniteRepresentationType k A:=by
  obtain ⟨M,h⟩:=one_generator_of_average ht hn
  exact finite_of_generator M h
theorem finite_of_dimension [Module.Finite k A] (hn:(Module.finrank k A:k) ≠ 0) :
    HasFiniteRepresentationType k A:=by
  apply finite_of_average (invariant_trace k A)
  have h:=Algebra.trace_algebraMap (R:=k) (S:=A) 1
  rw [map_one,nsmul_eq_mul,mul_one] at h
  rwa [h]
theorem finite_char_zero [Module.Finite k A] [CharZero k] :
    HasFiniteRepresentationType k A:=by
  have h:0 < Module.finrank k A:=(Module.finrank_pos_iff_of_free k A).mpr
    (Bialgebra.nontrivial k)
  exact finite_of_dimension (Nat.cast_ne_zero.mpr h.ne')
end SummandList
section ActionMatrices
abbrev Vec (M:Valid k A):=Ix M → k
def distOp (M:Valid k A) (f:Dist k A):Module.End k (Vec M) where
  toFun:=Matrix.mulVec (op f.ofConv M)
  map_add':=Matrix.mulVec_add _
  map_smul':=Matrix.mulVec_smul _
lemma distOp_eq (M:Valid k A) (f:Dist k A) :
    distOp M f = Matrix.toLin' (op f.ofConv M):=rfl
lemma distOp_add (M:Valid k A) (f g:Dist k A) :
    distOp M (f + g) = distOp M f + distOp M g:=by
  have h:op (f + g).ofConv M = op f.ofConv M + op g.ofConv M:=Matrix.ext fun _ _ => rfl
  rw [distOp_eq,h,map_add,distOp_eq,distOp_eq]
lemma distOp_smul (M:Valid k A) (c:k) (f:Dist k A) :
    distOp M (c • f) = c • distOp M f:=by
  have h:op (c • f).ofConv M = c • op f.ofConv M:=Matrix.ext fun _ _ => rfl
  rw [distOp_eq,h,map_smul,distOp_eq]
lemma distOp_one (M:Valid k A):distOp M 1 = 1:=by
  rewrite [distOp_eq,eval_one,Matrix.toLin'_one]
  rfl
lemma distOp_mul (M:Valid k A) (f g:Dist k A) :
    distOp M (f * g) = distOp M f * distOp M g:=by
  rw [distOp_eq,eval_mul,Matrix.toLin'_mul,distOp_eq,distOp_eq,Module.End.mul_eq_comp]
def dAct (M:Valid k A):Dist k A →ₐ[k] Module.End k (Vec M) where
  toFun:=distOp M
  map_zero':=by
    have h:=distOp_add M 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_one':=distOp_one M
  map_add':=distOp_add M
  map_mul':=distOp_mul M
  commutes':=by
    intro c
    rw [Algebra.algebraMap_eq_smul_one,distOp_smul,distOp_one,Algebra.algebraMap_eq_smul_one]
lemma action_matrix (M:Valid k A) (f:Dist k A) :
    dAct M f = Matrix.toLin' (op f.ofConv M):=rfl
lemma action_arrow {M N:Valid k A} {P:Rect M N} :
    P ∈ arrows M N ↔ ∀ (f:Dist k A) (x:Vec M),
      Matrix.toLin' P (dAct M f x) = dAct N f (Matrix.toLin' P x):=by
  rw [dist_arrow]
  constructor
  · intro h f x
    rw [action_matrix,action_matrix,← Matrix.toLin'_mul_apply,h,Matrix.toLin'_mul_apply]
  · intro h f
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply]
    exact h f x
lemma matrix_of_morphism {M N:Valid k A} (P:Vec M →ₗ[k] Vec N)
    (h:∀ (f:Dist k A) (x:Vec M),P (dAct M f x) = dAct N f (P x)) :
    LinearMap.toMatrix' P ∈ arrows M N:=by
  rw [action_arrow,Matrix.toLin'_toMatrix']
  exact h
variable [Module.Finite k A]
set_option maxHeartbeats 800000 in
lemma coinduced_map {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    (M:Valid k A) (φ:Vec M →ₗ[k] k) :
    ∃ U:Vec M →ₗ[k] A,(∀ (f:Dist k A) x,f (U x) = φ (dAct M f x)) ∧
      ∀ (f:Dist k A) x,U (dAct M f x) = ρ f (U x):=by
  have hx (x:Vec M):∃ y:A,∀ f:Dist k A,f y = φ (dAct M f x):=by
    let ψ:Dist k A →ₗ[k] k :=
      { toFun:=fun f => φ (dAct M f x)
        map_add':=by intro f g; rw [map_add,LinearMap.add_apply,map_add]
        map_smul':=by
          intro c f
          change φ (dAct M (c • f) x) = c • φ (dAct M f x)
          rw [map_smul,LinearMap.smul_apply,map_smul] }
    exact dist_coefficient ψ
  choose u hu using hx
  let U:Vec M →ₗ[k] A :=
    { toFun:=u
      map_add':=by
        intro x y
        apply dist_ext (k:=k)
        intro f
        change f (u (x + y)) = f.ofConv (u x + u y)
        rw [map_add,hu,hu,hu,map_add,map_add]
      map_smul':=by
        intro c x
        apply dist_ext (k:=k)
        intro f
        change f (u (c • x)) = f.ofConv (c • u x)
        rw [map_smul,hu,hu,map_smul,map_smul] }
  refine ⟨U,fun f x => hu x f,?_⟩
  intro f x
  apply dist_ext (k:=k)
  intro g
  change g (u (dAct M f x)) = g (ρ f (u x))
  rw [hr f g _,hu,hu,map_mul,Module.End.mul_apply]
end ActionMatrices
theorem finite_of_generator_list (s:Finset (Valid k A))
    (h:∀ D:Valid k A,(1:Rect D D) ∈ thru (s:Set (Valid k A)) D D) :
    HasFiniteRepresentationType k A:=by
  classical
  choose b hb hc using (summand_list (k:=k) (A:=A))
  refine ⟨s.biUnion b,?_,?_⟩
  · intro X hx
    obtain ⟨M,_,hm⟩:=Finset.mem_biUnion.mp hx
    exact hb M X hm
  · intro X hx
    let D:Valid k A:=⟨X,hx.1⟩
    obtain ⟨M,hm,hu⟩:=thRet (D:=D) hx (h D)
    obtain ⟨N,hn,hi⟩:=hc M D hx hu
    exact ⟨N,Finset.mem_biUnion.mpr ⟨M,hm,hn⟩,hi⟩
section Augmentation
open scoped TensorProduct
open WithConv
def augmentation (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Dist k A →+* k where
  toFun:=fun f => f 1
  map_one':=Bialgebra.counit_one
  map_zero':=rfl
  map_add':=fun _ _ => rfl
  map_mul':=by
    intro f g
    rewrite [dist_mul,Bialgebra.comul_one,Algebra.TensorProduct.one_def]
    rfl
lemma augmentation_sub (f:Dist k A) :
    f - f 1 • (1:Dist k A) ∈ RingHom.ker (augmentation k A):=by
  rw [RingHom.mem_ker,map_sub]
  change f 1 - f 1 • Coalgebra.counit (R:=k) (1:A) = 0
  rw [Bialgebra.counit_one,smul_eq_mul,mul_one,sub_self]
end Augmentation
section PrimitiveCoordinates
open scoped TensorProduct
open WithConv
def trIn (a:A) (f:Dist k A):Dist k A where
  ofConv :=
    { toFun:=fun b => f (a * b)
      map_add':=by
        intro x y
        rw [mul_add,map_add]
      map_smul':=by
        intro c x
        change f.ofConv (a * (c • x)) = c • f.ofConv (a * x)
        rw [mul_smul_comm,map_smul] }
lemma trAp (a:A) (f:Dist k A) (b:A):trIn a f b = f (a * b) :=
  rfl
end PrimitiveCoordinates
section CoordinateActions
lemma dist_add_at (f g:Dist k A) (a:A):(f + g) a = f a + g a:=rfl
lemma dist_sub_at (f g:Dist k A) (a:A):(f - g) a = f a - g a:=rfl
lemma dist_scale_at (f:Dist k A) (c:k) (a:A):(c • f) a = c * f a:=rfl
end CoordinateActions
section CoordinateSlices
namespace Axes
variable {V:Type w} [AddCommGroup V] [Module k V]
lemma combo {R:Type*} [Ring R] {F X Y U V' T K L:R}
    (hu:Commute F U) (hv:Commute F V') (ht:Commute F T)
    (hx:F * X = X * F + K) (hy:F * Y = Y * F + L) :
    F * ((X * U - Y * V') * T) =
      (X * U - Y * V') * T * F + (K * U - L * V') * T:=by
  have h1:F * (X * U) = X * U * F + K * U:=by
    rw [← mul_assoc,hx,add_mul,mul_assoc X,hu.eq,← mul_assoc]
  have h2:F * (Y * V') = Y * V' * F + L * V':=by
    rw [← mul_assoc,hy,add_mul,mul_assoc Y,hv.eq,← mul_assoc]
  rw [← mul_assoc,mul_sub,h1,h2,add_sub_add_comm,← sub_mul,add_mul,
    mul_assoc (X * U - Y * V'),ht.eq,← mul_assoc]
end Axes
end CoordinateSlices
section SpectralParameters
abbrev Parameter (k:Type u) [Field k]:={q:Polynomial k // 0 < q.natDegree}
lemma parameter_ne (q:Parameter k):q.val ≠ 0:=by
  intro h
  have hq:=q.property
  rw [h,Polynomial.natDegree_zero] at hq
  exact lt_irrefl 0 hq
lemma fresh_parameter (s:Finset (Parameter k)) :
    ∃ q:Parameter k,∀ r ∈ s,IsCoprime q.val r.val:=by
  let b:=∏ r ∈ s,r.val
  have hb:b ≠ 0:=Finset.prod_ne_zero_iff.mpr fun r _ => parameter_ne r
  let q:=Polynomial.X * b + Polynomial.C (1:k)
  have hq:0 < q.natDegree:=by
    dsimp only [q]
    rw [Polynomial.natDegree_add_C,Polynomial.natDegree_X_mul hb]
    exact Nat.succ_pos _
  refine ⟨⟨q,hq⟩,?_⟩
  intro r hr
  have h:IsCoprime q b:=by
    refine ⟨1,-Polynomial.X,?_⟩
    simp [q]
  exact h.of_isCoprime_of_dvd_right (Finset.dvd_prod_of_mem (fun t:Parameter k => t.val) hr)
lemma parameter_action (q:Parameter k) :
    ∃ S:Module.End k (AdjoinRoot q.val),Polynomial.aeval S q.val = 0:=by
  refine ⟨Algebra.lmul k (AdjoinRoot q.val) (AdjoinRoot.root q.val),?_⟩
  rw [Polynomial.aeval_algHom_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]
variable {U V W:Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
lemma polynomial_move {S:Module.End k U} {Z:Module.End k V}
    {L:U →ₗ[k] V} (h:∀ u,L (S u) = Z (L u)) (q:Polynomial k) (u:U) :
    L (Polynomial.aeval S q u) = Polynomial.aeval Z q (L u):=by
  have ha (n:ℕ) (x:U):L ((S ^ n) x) = (Z ^ n) (L x):=by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' Z,Module.End.mul_apply,h,ih,Module.End.mul_apply]
  refine Polynomial.induction_on' q ?_ ?_
  · intro a b ha' hb
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,ha',hb]
  · intro n c
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
      Polynomial.aeval_X,Module.End.mul_apply,Module.algebraMap_end_apply,map_smul,ha]
lemma polynomial_move_pair {S:Module.End k U} {Z:Module.End k V}
    {L:V →ₗ[k] U →ₗ[k] W} (h:∀ v u,L (Z v) u = L v (S u))
    (q:Polynomial k) (v:V) (u:U) :
    L (Polynomial.aeval Z q v) u = L v (Polynomial.aeval S q u):=by
  have ha (n:ℕ) (x:U):L ((Z ^ n) v) x = L v ((S ^ n) x):=by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' Z,pow_succ S,Module.End.mul_apply,h,ih,Module.End.mul_apply]
  refine Polynomial.induction_on' q ?_ ?_
  · intro a b ha' hb
    simp only [map_add,LinearMap.add_apply,ha',hb]
  · intro n c
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
      Polynomial.aeval_X,Module.End.mul_apply,Module.algebraMap_end_apply,map_smul,
      LinearMap.smul_apply,ha]
lemma polynomial_pre {S:Module.End k U} {Z:Module.End k V}
    {L:V →ₗ[k] U →ₗ[k] W} (hl:Function.Injective L)
    (h:∀ v u,L (Z v) u = L v (S u)) {q:Polynomial k}
    (hs:Polynomial.aeval S q = 0):Polynomial.aeval Z q = 0:=by
  apply LinearMap.ext
  intro v
  apply hl
  apply LinearMap.ext
  intro u
  rw [polynomial_move_pair h,hs,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,
    map_zero,LinearMap.zero_apply]
lemma coprime_zero {S:Module.End k U} {Z:Module.End k V} {L:U →ₗ[k] V}
    (h:∀ u,L (S u) = Z (L u)) {q r:Polynomial k}
    (hs:Polynomial.aeval S q = 0) (hz:Polynomial.aeval Z r = 0)
    (hqr:IsCoprime q r):L = 0:=by
  obtain ⟨a,b,hab⟩:=hqr
  apply LinearMap.ext
  intro u
  have he:Polynomial.aeval Z q (L u) = 0:=by
    rw [← polynomial_move h,hs,
      LinearMap.zero_apply,map_zero]
  have hi:=congrArg (fun t => Polynomial.aeval Z t (L u)) hab
  simp only [map_add,map_mul,map_one,hz,mul_zero,add_zero,Module.End.mul_apply,
    he,map_zero,Module.End.one_apply] at hi
  exact hi.symm
end SpectralParameters
section Pencils
variable {I U V:Type*} [AddCommGroup I] [Module k I]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
def sylvester (F:Module.End k V) (T:Module.End k I):Module.End k (I →ₗ[k] V) :=
  LinearMap.compRight k F - LinearMap.lcomp k V T
lemma sylvester_not_surjective [Module.Finite k I] [Nontrivial I] (T:Module.End k I) :
    ¬ Function.Surjective (sylvester T T):=by
  intro h
  have hz:sylvester T T 1 = 0:=by
    apply LinearMap.ext
    intro x
    exact sub_self _
  exact one_ne_zero (LinearMap.injective_iff_surjective.mpr h (hz.trans (map_zero _).symm))
def pencil (F G:Module.End k V) (T:Module.End k I):Module.End k (I →ₗ[k] V) :=
  LinearMap.compRight k F -
    (LinearMap.compRight k G).comp (LinearMap.lcomp k V T)
lemma pencil_apply (F G:Module.End k V) (T:Module.End k I) (w:I →ₗ[k] V) (x:I) :
    pencil F G T w x = F (w x) - G (w (T x)):=rfl
lemma pencil_ker {F G:Module.End k V} {T:Module.End k I} {w:I →ₗ[k] V} :
    pencil F G T w = 0 ↔ ∀ x,F (w x) = G (w (T x)):=by
  simp only [LinearMap.ext_iff,pencil_apply,LinearMap.zero_apply,sub_eq_zero]
set_option maxHeartbeats 800000 in
lemma post_action (U:Type*) [AddCommGroup U] [Module k U]
    (σ:Dist k A →ₐ[k] Module.End k V) :
    ∃ τ:Dist k A →ₐ[k] Module.End k (U →ₗ[k] V),∀ f w u,τ f w u = σ f (w u):=by
  let L:Dist k A →ₗ[k] Module.End k (U →ₗ[k] V) :=
    { toFun:=fun f => LinearMap.compRight k (σ f)
      map_add':=by
        intro f g
        apply LinearMap.ext
        intro w
        apply LinearMap.ext
        intro u
        change σ (f + g) (w u) = σ f (w u) + σ g (w u)
        rw [map_add,LinearMap.add_apply]
      map_smul':=by
        intro c f
        apply LinearMap.ext
        intro w
        apply LinearMap.ext
        intro u
        change σ (c • f) (w u) = c • σ f (w u)
        rw [map_smul,LinearMap.smul_apply] }
  refine ⟨AlgHom.ofLinearMap L ?_ ?_,fun _ _ _ => rfl⟩
  · apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro u
    change σ 1 (w u) = w u
    rw [map_one,Module.End.one_apply]
  · intro f g
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro u
    change σ (f * g) (w u) = σ f (σ g (w u))
    rw [map_mul,Module.End.mul_apply]
end Pencils
section PencilTests
variable {I U V W:Type*} [AddCommGroup I] [Module k I]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
lemma slice_range {D H:Module.End k V} (hh:∀ x,D (H x) = H (D x) + x)
    {n:ℕ} (hn:(n.factorial:k) ≠ 0) (x:V) (hx:D x = 0) :
    ∃ y,(D ^ n) y = x:=by
  have hstep (m:ℕ):D ((H ^ (m + 1)) x) = (↑(m + 1:ℕ):k) • (H ^ m) x:=by
    induction m with
    | zero => simp [hh,hx]
    | succ m ih =>
      rw [pow_succ' H (m + 1),Module.End.mul_apply,hh,ih,map_smul,pow_succ' H m,
        Module.End.mul_apply,Nat.cast_succ (m + 1),add_smul,one_smul]
  have hu (m:ℕ):(D ^ m) ((H ^ m) x) = (m.factorial:k) • x:=by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ D m,Module.End.mul_apply,hstep,map_smul,ih,
        Nat.factorial_succ,Nat.cast_mul,mul_smul]
  exact ⟨(n.factorial:k)⁻¹ • (H ^ n) x,by rw [map_smul,hu,inv_smul_smul₀ hn]⟩
lemma slice_range_bijective {D H K:Module.End k V}
    (hh:∀ x,D (H x) = H (D x) + K x) (hc:∀ x,D (K x) = K (D x))
    (hk:Function.Bijective K) {n:ℕ} (hn:(n.factorial:k) ≠ 0) (x:V) (hx:D x = 0) :
    ∃ y,(D ^ n) y = x:=by
  let e:=LinearEquiv.ofBijective K hk
  have he (v:V):K (e.symm v) = v:=e.apply_symm_apply v
  have ha (v:V):D (e.symm v) = e.symm (D v):=by
    apply hk.1
    rw [← hc,he,he]
  refine slice_range (H:=H.comp e.symm.toLinearMap) ?_ hn x hx
  intro v
  change D (H (e.symm v)) = H (e.symm (D v)) + v
  rw [hh,ha,he]
lemma pencil_power_move {F G:Module.End k V} {F' G':Module.End k W}
    (T:Module.End k I) (L:V →ₗ[k] W)
    (hf:∀ x,L (F x) = F' (L x)) (hg:∀ x,L (G x) = G' (L x))
    (n:ℕ) (w:I →ₗ[k] V) :
    L.comp ((pencil F G T ^ n) w) = (pencil F' G' T ^ n) (L.comp w):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (pencil F' G' T),Module.End.mul_apply,
      Module.End.mul_apply,← ih]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,pencil_apply,map_sub,hf,hg]
set_option maxHeartbeats 800000 in
lemma pencil_nil {F G:Module.End k V} (hc:Commute F G)
    {p:ℕ} [CharP k p] (hp:p.Prime) (hf:F ^ p = 0) (hg:G ^ p = 0)
    (T:Module.End k I):pencil F G T ^ p = 0:=by
  let X:Module.End k (I →ₗ[k] V):=LinearMap.compRight k F
  let Y:Module.End k (I →ₗ[k] V) :=
    (LinearMap.compRight k G).comp (LinearMap.lcomp k V T)
  have hx (n:ℕ) (w:I →ₗ[k] V) (x:I):(X ^ n) w x = (F ^ n) (w x):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' F]
      exact congrArg F ih
  have hy (n:ℕ) (w:I →ₗ[k] V) (x:I):(Y ^ n) w x = (G ^ n) (w ((T ^ n) x)):=by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' G,pow_succ T]
      exact congrArg G (ih (T x))
  have hxy:Commute X Y:=by
    change X * Y = Y * X
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun hc.eq (w (T x))
  change (X - Y) ^ p = 0
  rcases subsingleton_or_nontrivial (Module.End k (I →ₗ[k] V)) with h | h
  · exact Subsingleton.elim _ _
  haveI:Fact p.Prime:=⟨hp⟩
  haveI:CharP (Module.End k (I →ₗ[k] V)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k _) p hp.ne_zero
  rw [sub_pow_char_of_commute p hxy]
  apply LinearMap.ext
  intro w
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply,hx,hy,hf,hg,LinearMap.zero_apply,sub_zero]
end PencilTests
section CoordinateProbes
structure Probe (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] where
  coords:Subalgebra k A
  allowed:Dist k A → Prop
  f:Dist k A
  g:Dist k A
  af:allowed f
  ag:allowed g
  f1:f 1 = 0
  g1:g 1 = 0
  shift:∀ (a:A) (b:Dist k A),allowed b → allowed (trIn a b)
  aug:∀ b:Dist k A,allowed b → allowed (b - b 1 • (1:Dist k A))
  antipode_mem:∀ {a:A},a ∈ coords → HopfAlgebra.antipode k a ∈ coords
  vanish:∀ {b:Dist k A},(∀ a ∈ coords,b a = 0) →
    ∀ (c:Dist k A) {a:A},a ∈ coords → (b * c) a = 0
  symmetric:∀ {b c:Dist k A},allowed b → allowed c →
    ∀ {a:A},a ∈ coords → (b * c) a = (c * b) a
  nil:∀ {p:ℕ} [CharP k p],p.Prime → ∀ {b:Dist k A},allowed b → b 1 = 0 →
    ∀ {a:A},a ∈ coords → (b ^ p) a = 0
namespace Probe
variable {V:Type*} [AddCommGroup V] [Module k V] {I:Type*} [AddCommGroup I] [Module k I]
def Supported (d:Probe k A) (σ:Dist k A →ₐ[k] Module.End k V):Prop :=
  ∀ f:Dist k A,(∀ a ∈ d.coords,f a = 0) → σ f = 0
noncomputable abbrev test (d:Probe k A) (τ:Dist k A →ₐ[k] Module.End k V) (R:Module.End k I) :=
  pencil (τ d.f) (τ d.g) R
lemma supported_commute {d:Probe k A} {σ:Dist k A →ₐ[k] Module.End k V}
    (hs:d.Supported σ) {f g:Dist k A} (hf:d.allowed f) (hg:d.allowed g) :
    Commute (σ f) (σ g):=by
  change σ f * σ g = σ g * σ f
  rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub]
  exact hs _ fun a ha => (dist_sub_at _ _ _).trans (sub_eq_zero.mpr (d.symmetric hf hg ha))
lemma supported_nil {d:Probe k A} {σ:Dist k A →ₐ[k] Module.End k V}
    (hs:d.Supported σ) {p:ℕ} [CharP k p] (hp:p.Prime)
    {f:Dist k A} (ha:d.allowed f) (hf:f 1 = 0):σ f ^ p = 0:=by
  rw [← map_pow]
  exact hs _ fun _ hx => d.nil hp ha hf hx
end Probe
end CoordinateProbes
section TensorSlices
def rowSlice (M N:Valid k A) (i:Ix M):Vec (times M N) →ₗ[k] Vec N where
  toFun v a:=v (tIdx M N (i,a))
  map_add':=by intros; rfl
  map_smul':=by intros; rfl
lemma rowSlice_apply (M N:Valid k A) (i:Ix M) (v:Vec (times M N)) (a:Ix N) :
    rowSlice M N i v a = v (tIdx M N (i,a)):=rfl
lemma slice_zero {M N:Valid k A} {v:Vec (times M N)}
    (h:∀ i,rowSlice M N i v = 0):v = 0:=by
  funext l
  obtain ⟨⟨i,a⟩,rfl⟩:=(tIdx M N).surjective l
  exact congrFun (h i) a
def coefficient (M:Valid k A) (v:Vec M) (i:Ix M):A :=
  ∑ j,v j • M.val.2 i j
lemma action_apply (M:Valid k A) (f:Dist k A) (v:Vec M) (i:Ix M) :
    dAct M f v i = ∑ j,f (M.val.2 i j) * v j:=rfl
lemma action_coefficient (M:Valid k A) (f:Dist k A) (v:Vec M) (i:Ix M) :
    dAct M f v i = f (coefficient M v i):=by
  rw [action_apply]
  simp only [coefficient,map_sum,map_smul,smul_eq_mul,mul_comm]
lemma coefficient_tensor (M N:Valid k A) (v:Vec (times M N)) (i:Ix M) (a:Ix N) :
    coefficient (times M N) v (tIdx M N (i,a)) =
      ∑ j,M.val.2 i j * coefficient N (rowSlice M N j v) a:=by
  unfold coefficient
  rw [← (tIdx M N).sum_comp,Fintype.sum_prod_type]
  simp only [rowSlice_apply,times_at,Finset.mul_sum,mul_smul_comm]
lemma action_slice (M N:Valid k A) (f:Dist k A) (v:Vec (times M N)) (i:Ix M) :
    rowSlice M N i (dAct (times M N) f v) =
      ∑ j,dAct N (trIn (M.val.2 i j) f) (rowSlice M N j v):=by
  funext a
  rw [rowSlice_apply,action_coefficient,coefficient_tensor,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [action_coefficient,trAp]
namespace Probe
variable {d:Probe k A} {M N:Valid k A}
def part (d:Probe k A) (M:Valid k A):Submodule k (Vec M) where
  carrier:={v | ∀ f:Dist k A,(∀ a ∈ d.coords,f a = 0) → dAct M f v = 0}
  zero_mem':=fun _ _ => map_zero _
  add_mem':=by
    intro x y hx hy f hf
    rw [map_add,hx f hf,hy f hf,zero_add]
  smul_mem':=by
    intro a x hx f hf
    rw [map_smul,hx f hf,smul_zero]
lemma whole (hs:d.Supported (dAct M)) (v:Vec M):v ∈ d.part M:=by
  intro f hf
  rw [hs f hf,LinearMap.zero_apply]
lemma part_arrow {P:Rect M N} (hp:P ∈ arrows M N) {v:Vec M}
    (hv:v ∈ d.part M):Matrix.toLin' P v ∈ d.part N:=by
  intro f hf
  rw [← action_arrow.mp hp,hv f hf,map_zero]
lemma part_stable (f:Dist k A) {v:Vec M} (hv:v ∈ d.part M) :
    dAct M f v ∈ d.part M:=by
  intro g hg
  rw [← Module.End.mul_apply,← map_mul]
  exact hv (g * f) fun _ ha => d.vanish hg f ha
lemma coords_of_zero {a:A}
    (h:∀ f:Dist k A,(∀ b ∈ d.coords,f b = 0) → f a = 0):a ∈ d.coords:=by
  by_contra ha
  obtain ⟨φ,hφ,he⟩:=Submodule.exists_dual_map_eq_bot_of_notMem
    (p:=d.coords.toSubmodule) (x:=a) ha inferInstance
  apply hφ
  apply h (WithConv.toConv φ)
  intro b hb
  have hh:φ b ∈ d.coords.toSubmodule.map φ:=⟨b,hb,rfl⟩
  rw [he] at hh
  exact hh
lemma supported_entries (hs:d.Supported (dAct M)) (i j:Ix M) :
    M.val.2 i j ∈ d.coords:=by
  apply coords_of_zero
  intro f hf
  have he:op f.ofConv M = 0:=by
    apply Matrix.toLin'.injective
    rw [← action_matrix,hs f hf,map_zero]
  exact Matrix.ext_iff.mpr he i j
lemma part_iff {v:Vec M}:v ∈ d.part M ↔ ∀ i,coefficient M v i ∈ d.coords:=by
  constructor
  · intro h i
    apply coords_of_zero
    intro f hf
    rewrite [← action_coefficient,h f hf]
    rfl
  · intro h f hf
    funext i
    exact (action_coefficient M f v i).trans (hf _ (h i))
set_option maxHeartbeats 800000 in
lemma part_tensor (hs:d.Supported (dAct M)) {v:Vec (times M N)} :
    v ∈ d.part (times M N) ↔ ∀ i,rowSlice M N i v ∈ d.part N:=by
  constructor
  · intro h i
    apply part_iff.mpr
    intro a
    let w:=fun j => coefficient N (rowSlice M N j v) a
    have hw (j:Ix M):M.val.2.mulVec w j ∈ d.coords:=by
      have hc:=part_iff.mp h (tIdx M N (j,a))
      rw [coefficient_tensor] at hc
      exact hc
    let L:=M.val.2.map (HopfAlgebra.antipode k)
    have hi:L.mulVec (M.val.2.mulVec w) = w:=by
      rw [Matrix.mulVec_mulVec,show L * M.val.2 = 1 from left_inverse M,Matrix.one_mulVec]
    change w i ∈ d.coords
    rw [← hi]
    change (∑ x,(HopfAlgebra.antipode k) (M.val.2 i x) * Matrix.mulVec (M.val.2) w x) ∈ d.coords
    exact d.coords.sum_mem fun j _ =>
      d.coords.mul_mem (d.antipode_mem (supported_entries hs i j)) (hw j)
  · intro h
    apply part_iff.mpr
    intro l
    obtain ⟨⟨i,a⟩,rfl⟩:=(tIdx M N).surjective l
    rw [coefficient_tensor]
    exact d.coords.sum_mem fun j _ =>
      d.coords.mul_mem (supported_entries hs i j) (part_iff.mp (h j) a)
end Probe
end TensorSlices
section TrivialFactors
namespace Probe
variable {d:Probe k A} {M:Valid k A}
def Stable (d:Probe k A) (M:Valid k A) (W:Submodule k (Vec M)):Prop :=
  ∀ (f:Dist k A),d.allowed f → ∀ v,v ∈ W → dAct M f v ∈ W
lemma part_nil {p:ℕ} [CharP k p] (hp:p.Prime) {f:Dist k A} (ha:d.allowed f)
    (hf:f 1 = 0) {v:Vec M} (hv:v ∈ d.part M):(dAct M f ^ p) v = 0:=by
  rw [← map_pow]
  exact hv _ fun _ hx => d.nil hp ha hf hx
lemma part_commute {f g:Dist k A} (hf:d.allowed f) (hg:d.allowed g)
    {v:Vec M} (hv:v ∈ d.part M) :
    dAct M f (dAct M g v) = dAct M g (dAct M f v):=by
  have hh:dAct M (f * g - g * f) v = 0 :=
    hv _ fun a ha => (dist_sub_at _ _ a).trans (sub_eq_zero.mpr (d.symmetric hf hg ha))
  rwa [map_sub,LinearMap.sub_apply,map_mul,map_mul,Module.End.mul_apply,
    Module.End.mul_apply,sub_eq_zero] at hh
set_option maxHeartbeats 1200000 in
lemma simple_factor {p:ℕ} [CharP k p] (hp:p.Prime) {W:Submodule k (Vec M)}
    (hw:d.Stable M W) (hle:W ≤ d.part M) (hn:W ≠ ⊥) :
    ∃ (φ:Vec M →ₗ[k] k) (v:Vec M),v ∈ W ∧ φ v = 1 ∧
      ∀ (f:Dist k A),d.allowed f → ∀ x,x ∈ W → φ (dAct M f x) = f 1 * φ x:=by
  let s:Set (Submodule k (Vec M)):={L | L < W ∧ d.Stable M L}
  have hs:s.Nonempty:=by
    refine ⟨⊥,bot_lt_iff_ne_bot.mpr hn,?_⟩
    intro f _ x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  obtain ⟨L,⟨hl,hsl⟩,hmax⟩:=wellFounded_gt.has_min s hs
  obtain ⟨v,hv,hv'⟩:=SetLike.exists_of_lt hl
  have haug (f:Dist k A) (hal:d.allowed f) (hf:f 1 = 0) (x:Vec M) (hx:x ∈ W) :
      dAct M f x ∈ L:=by
    by_contra hg
    let U:=W ⊓ L.comap (dAct M f)
    have hu:U ∈ s:=by
      refine ⟨lt_of_le_not_ge inf_le_left (fun h => hg (h hx).2),?_⟩
      intro g hag y hy
      refine ⟨hw g hag y hy.1,?_⟩
      change dAct M f (dAct M g y) ∈ L
      rw [part_commute hal hag (hle hy.1)]
      exact hsl _ hag _ hy.2
    have hlu:L ≤ U:=fun y hy => ⟨hl.le hy,hsl _ hal _ hy⟩
    have hul:U ≤ L:=by
      by_contra hh
      exact hmax U hu (lt_of_le_not_ge hlu hh)
    have hi (n:ℕ) (y:Vec M) (hy:y ∈ W) (hz:(dAct M f ^ n) y ∈ L) :
        y ∈ L:=by
      induction n generalizing y with
      | zero => simpa using hz
      | succ n ih =>
        rw [pow_succ,Module.End.mul_apply] at hz
        exact hul (show y ∈ U from ⟨hy,ih _ (hw f hal y hy) hz⟩)
    exact hv' (hi p v hv (by rw [part_nil hp hal hf (hle hv)]; exact L.zero_mem))
  obtain ⟨φ,hφ,he⟩:=LinearMap.exists_extend_of_notMem (0:L →ₗ[k] k) hv' 1
  refine ⟨φ,v,hv,he,?_⟩
  intro f hal x hx
  have hmem:=haug (f - f 1 • (1:Dist k A)) (d.aug f hal) (augmentation_sub f) x hx
  have hzero:φ (dAct M (f - f 1 • (1:Dist k A)) x) = 0 :=
    DFunLike.congr_fun hφ (⟨_,hmem⟩:L)
  rwa [map_sub,map_smul,map_one (dAct M),LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hzero
variable {I:Type*} [AddCommGroup I] [Module k I]
lemma test_nil {p:ℕ} [CharP k p] (hp:p.Prime) (T:Module.End k I)
    (v:I →ₗ[k] Vec M) (hv:∀ x,v x ∈ d.part M):(d.test (dAct M) T ^ p) v = 0:=by
  let W:=d.part M
  obtain ⟨σ,he⟩:=restrict_action (dAct M) W (fun f _ hy => part_stable f hy)
  have hs:d.Supported σ:=by
    intro f hf
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (σ f x).val = 0
    rw [he]
    exact x.property f hf
  let w:=v.codRestrict W hv
  have hn:=pencil_nil (supported_commute hs d.af d.ag) hp
    (supported_nil hs hp d.af d.f1) (supported_nil hs hp d.ag d.g1) T
  have ha:=pencil_power_move T W.subtype (he d.f) (he d.g) p w
  rw [hn,LinearMap.zero_apply,LinearMap.comp_zero] at ha
  exact ha.symm
end Probe
end TrivialFactors
section TensorFiltration
namespace Probe
variable {d:Probe k A} {M N:Valid k A}
  {I:Type*} [AddCommGroup I] [Module k I]
def liftVec (M N:Valid k A) (y:Vec N):Vec M →ₗ[k] Vec (times M N) where
  toFun x l:=(x ((tIdx M N).symm l).1) * y ((tIdx M N).symm l).2
  map_add':=by
    intro x z
    funext i
    exact add_mul _ _ _
  map_smul':=by
    intro a x
    funext i
    exact mul_assoc _ _ _
lemma liftVec_slice (y:Vec N) (x:Vec M) (i:Ix M) :
    rowSlice M N i (liftVec M N y x) = x i • y:=by
  funext a
  rw [rowSlice_apply]
  simp only [liftVec,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply,
    Pi.smul_apply,smul_eq_mul]
def contract (M N:Valid k A) (φ:Vec N →ₗ[k] k):Vec (times M N) →ₗ[k] Vec M where
  toFun v i:=φ (rowSlice M N i v)
  map_add':=by
    intro x y
    funext i
    change φ (rowSlice M N i (x + y)) = φ (rowSlice M N i x) + φ (rowSlice M N i y)
    rw [map_add,map_add]
  map_smul':=by
    intro a x
    funext i
    change φ (rowSlice M N i (a • x)) = a • φ (rowSlice M N i x)
    rw [map_smul,map_smul]
lemma contract_apply (φ:Vec N →ₗ[k] k) (v:Vec (times M N)) (i:Ix M) :
    contract M N φ v i = φ (rowSlice M N i v):=rfl
lemma contract_lift {φ:Vec N →ₗ[k] k} {y:Vec N} (hy:φ y = 1) (x:Vec M) :
    contract M N φ (liftVec M N y x) = x:=by
  funext i
  rw [contract_apply,liftVec_slice,map_smul,hy,smul_eq_mul,mul_one]
def Rows (M N:Valid k A) (W:Submodule k (Vec N)) (w:I →ₗ[k] Vec (times M N)):Prop :=
  ∀ x i,rowSlice M N i (w x) ∈ W
variable {W:Submodule k (Vec N)} {w:I →ₗ[k] Vec (times M N)}
lemma rows_action (hs:d.Stable N W) (hw:Rows M N W w) (f:Dist k A)
    (hf:d.allowed f) (x:I) (i:Ix M) :
    rowSlice M N i (dAct (times M N) f (w x)) ∈ W:=by
  rw [action_slice]
  exact W.sum_mem fun _ _ => hs _ (d.shift _ _ hf) _ (hw _ _)
lemma rows_pow (d:Probe k A) (hs:d.Stable N W) (hw:Rows M N W w)
    (T:Module.End k I) (n:ℕ) :
    Rows M N W ((d.test (dAct (times M N)) T ^ n) w):=by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    intro x i
    rw [test,pencil_apply,map_sub]
    exact W.sub_mem (rows_action hs ih _ d.af _ _) (rows_action hs ih _ d.ag _ _)
variable {φ:Vec N →ₗ[k] k}
lemma contract_action
    (hφ:∀ (f:Dist k A),d.allowed f → ∀ x ∈ W,φ (dAct N f x) = f 1 * φ x)
    (hw:Rows M N W w) (f:Dist k A) (hf:d.allowed f) (x:I) :
    contract M N φ (dAct (times M N) f (w x)) =
      dAct M f (contract M N φ (w x)):=by
  funext i
  rw [contract_apply,action_slice,map_sum,action_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hφ _ (d.shift _ _ hf) _ (hw _ _),trAp,mul_one,contract_apply]
lemma contract_test (d:Probe k A)
    (hφ:∀ (f:Dist k A),d.allowed f → ∀ x,x ∈ W → φ (dAct N f x) = f 1 * φ x)
    (hw:Rows M N W w) (T:Module.End k I) :
    (contract M N φ).comp (d.test (dAct (times M N)) T w) =
      d.test (dAct M) T ((contract M N φ).comp w):=by
  apply LinearMap.ext
  intro x
  simp only [test,LinearMap.comp_apply,pencil_apply,map_sub,
    contract_action hφ hw d.f d.af,contract_action hφ hw d.g d.ag]
lemma contract_pow (d:Probe k A) (hs:d.Stable N W)
    (hφ:∀ (f:Dist k A),d.allowed f → ∀ x,x ∈ W → φ (dAct N f x) = f 1 * φ x)
    (hw:Rows M N W w) (T:Module.End k I) (n:ℕ) :
    (contract M N φ).comp ((d.test (dAct (times M N)) T ^ n) w) =
      (d.test (dAct M) T ^ n) ((contract M N φ).comp w):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (d.test (dAct M) T),Module.End.mul_apply,
      Module.End.mul_apply,contract_test d hφ (d.rows_pow hs hw T n),ih]
def Exact (d:Probe k A) (T:Module.End k I) (n:ℕ) (M:Valid k A):Prop :=
  ∀ w:I →ₗ[k] Vec M,(∀ x,w x ∈ d.part M) → d.test (dAct M) T w = 0 →
    ∃ z,(d.test (dAct M) T ^ n) z = w
set_option maxHeartbeats 800000 in
lemma rows_exact {p:ℕ} [CharP k p] (hp:p.Prime) (hm:d.Supported (dAct M))
    {T:Module.End k I} (he:d.Exact T (p - 1) M)
    (m:ℕ) (hs:d.Stable N W) (hle:W ≤ d.part N) (hr:Module.finrank k W ≤ m)
    (hw:Rows M N W w) (hz:d.test (dAct (times M N)) T w = 0) :
    ∃ z,(d.test (dAct (times M N)) T ^ (p - 1)) z = w:=by
  induction m generalizing W w with
  | zero =>
    have hb:W = ⊥:=by
      by_contra h
      have ht:=Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
      exact (Nat.not_lt_zero _) (lt_of_lt_of_le ht hr)
    have hw0:w = 0:=by
      apply LinearMap.ext
      intro x
      apply slice_zero
      intro i
      exact (Submodule.mem_bot k).mp (hb ▸ hw x i)
    exact ⟨0,(map_zero _).trans hw0.symm⟩
  | succ m ih =>
    by_cases hb:W = ⊥
    · exact ih (W:=W) (w:=w) hs hle (by rw [hb]; simp) hw hz
    obtain ⟨φ,y,hy,hy',hφ⟩:=simple_factor hp hs hle hb
    let C:=contract M N φ
    have hz':d.test (dAct M) T (C.comp w) = 0:=by
      rw [show C = contract M N φ from rfl,← contract_test d hφ hw,hz,LinearMap.comp_zero]
    obtain ⟨z,hz''⟩:=he (C.comp w) (fun _ => whole hm _) hz'
    let b:=(liftVec M N y).comp z
    have hb':Rows M N W b:=by
      intro x i
      change rowSlice M N i (liftVec M N y (z x)) ∈ W
      rw [liftVec_slice]
      exact W.smul_mem _ hy
    have hbC:C.comp b = z:=LinearMap.ext fun x => contract_lift hy' (z x)
    let D:=d.test (dAct (times M N)) T
    have hc:C.comp ((D ^ (p - 1)) b) = C.comp w:=by
      exact (contract_pow d hs hφ hb' T _).trans
        ((congrArg (fun v => (d.test (dAct M) T ^ (p - 1)) v) hbC).trans hz'')
    have hn:(D ^ p) b = 0:=test_nil hp T b
      (fun x => (part_tensor hm).mpr fun i => hle (hb' x i))
    let U:=W ⊓ LinearMap.ker φ
    have hu:U < W:=by
      apply lt_of_le_not_ge inf_le_left
      intro h
      exact one_ne_zero (hy'.symm.trans (h hy).2)
    have hus:d.Stable N U:=by
      intro f hf v hv
      refine ⟨hs f hf v hv.1,?_⟩
      change φ ((dAct N f) v) = 0
      rw [hφ f hf v hv.1,show φ v = 0 from hv.2,mul_zero]
    let a:=w - (D ^ (p - 1)) b
    have hau:Rows M N U a:=by
      intro x i
      change rowSlice M N i (w x - ((D ^ (p - 1)) b) x) ∈ U
      rw [map_sub]
      refine ⟨W.sub_mem (hw _ _) (d.rows_pow hs hb' T (p - 1) x i),?_⟩
      change φ ((rowSlice M N i) (w x) - (rowSlice M N i) (((D ^ (p - 1)) b) x)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun (DFunLike.congr_fun hc.symm x) i)
    have haz:D a = 0:=by
      change D (w - (D ^ (p - 1)) b) = 0
      rw [map_sub,← Module.End.mul_apply,← pow_succ',Nat.sub_add_cancel hp.pos,
        hn,sub_zero]
      exact hz
    have hur:Module.finrank k U ≤ m :=
      Nat.le_of_lt_succ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hu) hr)
    obtain ⟨c,hcz⟩:=ih (W:=U) (w:=a) hus (hu.le.trans hle) hur hau haz
    refine ⟨c + b,?_⟩
    rw [map_add,hcz]
    exact sub_add_cancel _ _
lemma exact_tensor {p:ℕ} [CharP k p] (hp:p.Prime) (hm:d.Supported (dAct M))
    {T:Module.End k I} (he:d.Exact T (p - 1) M) (N:Valid k A) :
    d.Exact T (p - 1) (times M N):=by
  intro w hw hz
  exact rows_exact hp hm he _ (fun f _ _ hy => part_stable f hy) le_rfl le_rfl
    (fun x => (part_tensor hm).mp (hw x)) hz
end Probe
end TensorFiltration
section AxesObstruction
namespace Probe
variable {d:Probe k A} {I:Type*} [AddCommGroup I] [Module k I]
  {T:Module.End k I} {M:Valid k A}
set_option maxHeartbeats 1000000 in
lemma exact_through {n:ℕ} {S:Set (Valid k A)}
    (h:(1:Rect M M) ∈ thru S M M) (he:∀ N ∈ S,d.Exact T n N) :
    d.Exact T n M:=by
  intro w hw hz
  let J:=LinearMap.range (d.test (dAct M) T ^ n)
  have ha:∀ P ∈ thru S M M,(Matrix.toLin' P).comp w ∈ J:=by
    intro P hp
    unfold thru at hp
    refine Submodule.span_induction
      (p:=fun U _ => (Matrix.toLin' U).comp w ∈ J) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨N,hn,U,V',hu,hv,rfl⟩
      let L:=Matrix.toLin' U
      let R:=Matrix.toLin' V'
      have hh:d.test (dAct N) T (L.comp w) = 0:=by
        have hm:=pencil_power_move T L (action_arrow.mp hu d.f) (action_arrow.mp hu d.g) 1 w
        rw [pow_one,pow_one,show pencil _ _ T w = 0 from hz,LinearMap.comp_zero] at hm
        exact hm.symm
      obtain ⟨z,hZ⟩:=he _ hn (L.comp w) (fun x => part_arrow hu (hw x)) hh
      have hm:=pencil_power_move T R (action_arrow.mp hv d.f) (action_arrow.mp hv d.g) n z
      refine ⟨R.comp z,?_⟩
      rw [Matrix.toLin'_mul,LinearMap.comp_assoc]
      exact hm.symm.trans (congrArg (fun t => R.comp t) hZ)
    · rw [map_zero,LinearMap.zero_comp]
      exact J.zero_mem
    · intro U V' _ _ hU hV
      rw [map_add,LinearMap.add_comp]
      exact J.add_mem hU hV
    · intro c U _ hU
      rw [map_smul,LinearMap.smul_comp]
      exact J.smul_mem c hU
  have hi:=ha 1 h
  rw [Matrix.toLin'_one,LinearMap.id_comp] at hi
  exact hi
end Probe
end AxesObstruction
section CommonKernels
variable {V W:Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
def NilFamily (R:Set (Module.End k V)):Prop :=
  (∀ L ∈ R,IsNilpotent L) ∧ ∀ L ∈ R,∀ M ∈ R,Commute L M
variable {R:Set (Module.End k V)}
set_option maxHeartbeats 800000 in
lemma common_kernel_on [Module.Finite k V] (U:Submodule k V) (hu:U ≠ ⊥)
    (hnil:∀ L ∈ R,∀ x ∈ U,∃ n:ℕ,(L ^ n) x = 0)
    (hc:∀ L ∈ R,∀ M ∈ R,Commute L M)
    (hs:∀ L ∈ R,∀ x ∈ U,L x ∈ U) :
    ∃ x ∈ U,x ≠ 0 ∧ ∀ L ∈ R,L x = 0:=by
  let s:Set (Submodule k V):={D | D ≤ U ∧ D ≠ ⊥ ∧ ∀ L ∈ R,∀ x ∈ D,L x ∈ D}
  obtain ⟨D,⟨hd,hne,hD⟩,hmin⟩:=wellFounded_lt.has_min s ⟨U,le_rfl,hu,hs⟩
  obtain ⟨x,hx,hx'⟩:=(Submodule.ne_bot_iff D).mp hne
  refine ⟨x,hd hx,hx',?_⟩
  intro L hl
  by_contra hg
  let E:=D ⊓ LinearMap.ker L
  have he:E ≠ ⊥:=by
    intro hb
    have h (n:ℕ) (hn:(L ^ n) x = 0):x = 0:=by
      induction n with
      | zero => simpa using hn
      | succ n ih =>
        have hd' (m:ℕ):(L ^ m) x ∈ D:=by
          induction m with
          | zero => simpa using hx
          | succ m ihm =>
            rw [pow_succ',Module.End.mul_apply]
            exact hD L hl _ ihm
        rw [pow_succ',Module.End.mul_apply] at hn
        have hm:(L ^ n) x ∈ E:=⟨hd' n,hn⟩
        rw [hb,Submodule.mem_bot] at hm
        exact ih hm
    obtain ⟨n,hn⟩:=hnil L hl x (hd hx)
    exact hx' (h n hn)
  have he':E ∈ s:=by
    refine ⟨inf_le_left.trans hd,he,?_⟩
    intro M hm y hy
    refine ⟨hD M hm y hy.1,?_⟩
    change L (M y) = 0
    rw [← Module.End.mul_apply,(hc L hl M hm).eq,Module.End.mul_apply,
      show L y = 0 from hy.2,map_zero]
  exact hmin E he' (lt_of_le_not_ge inf_le_left fun h => hg (h hx).2)
lemma common_kernel [Module.Finite k V] (hr:NilFamily R) (U:Submodule k V) (hu:U ≠ ⊥)
    (hs:∀ L ∈ R,∀ x ∈ U,L x ∈ U) :
    ∃ x ∈ U,x ≠ 0 ∧ ∀ L ∈ R,L x = 0:=by
  apply common_kernel_on U hu _ hr.2 hs
  intro L hl x _
  obtain ⟨n,hn⟩:=hr.1 L hl
  exact ⟨n,by rw [hn,LinearMap.zero_apply]⟩
set_option maxHeartbeats 1200000 in
lemma kernel_of_proper_range [Module.Finite k V] (T:Submodule k V) (ht:T ≠ ⊤)
    (hc:∀ L ∈ R,∀ M ∈ R,Commute L M) (hi:∀ L ∈ R,∀ x,L x ∈ T) :
    ∃ x:V,x ≠ 0 ∧ ∀ L ∈ R,L x = 0:=by
  let s:Set (Submodule k V):={U | ¬ U ≤ T ∧ ∀ L ∈ R,∀ x ∈ U,L x ∈ U}
  have hne:s.Nonempty:=⟨⊤,fun h => ht (top_unique h),fun _ _ _ _ => Submodule.mem_top⟩
  obtain ⟨U,⟨hn,hu⟩,hmin⟩:=wellFounded_lt.has_min s hne
  have hnu:U ≠ ⊥:=fun he => hn (by rw [he]; exact bot_le)
  have hnil (L:Module.End k V) (hl:L ∈ R) (x:V) (hx:x ∈ U) :
      ∃ n:ℕ,(L ^ n) x = 0:=by
    let F:Module.End k U:=L.restrict (hu L hl)
    have hf (n:ℕ) (y:U):((F ^ n) y).val = (L ^ n) y.val:=by
      induction n with
      | zero => simp
      | succ n ih =>
        rewrite [pow_succ',pow_succ' L,Module.End.mul_apply,Module.End.mul_apply,← ih]
        rfl
    obtain ⟨n,h,hp⟩:=(F.eventually_isCompl_ker_pow_range_pow.and
      (Filter.eventually_gt_atTop 0)).exists
    let W:=U ⊓ LinearMap.ker (L ^ n)
    have hw:W ∈ s:=by
      constructor
      · intro hw
        apply hn
        intro y hy
        have hm:(⟨y,hy⟩:U) ∈ LinearMap.ker (F ^ n) ⊔ LinearMap.range (F ^ n):=by
          rw [h.sup_eq_top]
          exact Submodule.mem_top
        obtain ⟨a,ha,_,⟨b,rfl⟩,he⟩:=Submodule.mem_sup.mp hm
        have hya:a.val ∈ W:=⟨a.property,by
          change (L ^ n) a.val = 0
          rw [← hf n a]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp ha)⟩
        have hyb:((F ^ n) b).val ∈ T:=by
          rw [hf,← Nat.sub_add_cancel hp,pow_succ',Module.End.mul_apply]
          exact hi _ hl _
        have heq:a.val + ((F ^ n) b).val = y:=congrArg Subtype.val he
        rw [← heq]
        exact T.add_mem (hw hya) hyb
      · intro M hm y hy
        refine ⟨hu _ hm y hy.1,?_⟩
        change (L ^ n) (M y) = 0
        rw [← Module.End.mul_apply,((hc _ hl _ hm).pow_left n).eq,Module.End.mul_apply,
          show (L ^ n) y = 0 from hy.2,map_zero]
    have heq:U ≤ W:=by
      by_contra h
      exact hmin W hw (lt_of_le_not_ge inf_le_left h)
    exact ⟨n,(heq hx).2⟩
  obtain ⟨x,_,hx,h⟩:=common_kernel_on U hnu hnil hc hu
  exact ⟨x,hx,h⟩
lemma nil_family_lift {S:Set (Module.End k W)} (hr:NilFamily R)
    {U:Type*} [AddCommGroup U] [Module k U]
    (e:W →ₗ[k] U →ₗ[k] V) (he:Function.Injective e)
    (h:∀ B ∈ S,∃ L ∈ R,∀ w u,e (B w) u = L (e w u)) :
    NilFamily S:=by
  constructor
  · intro B hb
    obtain ⟨L,hl,hL⟩:=h B hb
    obtain ⟨n,hn⟩:=hr.1 L hl
    refine ⟨n,?_⟩
    apply LinearMap.ext
    intro w
    apply he
    apply LinearMap.ext
    intro u
    have hp (m:ℕ):e ((B ^ m) w) u = (L ^ m) (e w u):=by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',pow_succ' L,Module.End.mul_apply,Module.End.mul_apply,hL,ih]
    rw [hp,hn,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · intro B hb C hc
    obtain ⟨L,hl,hL⟩:=h B hb
    obtain ⟨M,hm,hM⟩:=h C hc
    change B * C = C * B
    apply LinearMap.ext
    intro w
    apply he
    apply LinearMap.ext
    intro u
    rw [Module.End.mul_apply,Module.End.mul_apply,hL,hM,hM,hL]
    exact DFunLike.congr_fun (hr.2 L hl M hm).eq _
def ScalarOn (R:Set (Module.End k V)) (F:Module.End k V) (a:k):Prop :=
  (∀ L ∈ R,Commute L F) ∧ ∀ v,(∀ L ∈ R,L v = 0) → F v = a • v
namespace ScalarOn
variable {F G:Module.End k V} {a b:k}
lemma mul (hf:ScalarOn R F a) (hg:ScalarOn R G b):ScalarOn R (F * G) (a * b):=by
  refine ⟨fun L hl => (hf.1 L hl).mul_right (hg.1 L hl),?_⟩
  intro v hv
  rw [Module.End.mul_apply,hg.2 v hv,map_smul,hf.2 v hv,smul_smul,mul_comm b a]
lemma sub (hf:ScalarOn R F a) (hg:ScalarOn R G b):ScalarOn R (F - G) (a - b):=by
  refine ⟨fun L hl => (hf.1 L hl).sub_right (hg.1 L hl),?_⟩
  intro v hv
  rw [LinearMap.sub_apply,hg.2 v hv,hf.2 v hv,sub_smul]
lemma of_shift (hr:NilFamily R) (h:F - a • (1:Module.End k V) ∈ R) :
    ScalarOn R F a:=by
  constructor
  · intro L hl
    have he:=(hr.2 L hl _ h).eq
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul] at he
    change L * F = F * L
    simpa only [sub_add_cancel] using congrArg (fun t => t + a • L) he
  · intro v hv
    have he:=hv _ h
    rwa [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero] at he
end ScalarOn
set_option maxHeartbeats 800000 in
lemma joint_kernel_bijective [Module.Finite k V] [Module.Finite k W]
    (hr:NilFamily R) {F G Z:Module.End k V} {T:Module.End k W}
    (hf:∀ L ∈ R,Commute L F) (hg:∀ L ∈ R,Commute L G)
    (hf':∀ v,(∀ L ∈ R,L v = 0) → F v = Z v)
    (hg':∀ v,(∀ L ∈ R,L v = 0) → G v = v)
    {q r:Polynomial k} (ht:Polynomial.aeval T q = 0)
    (hz:Polynomial.aeval Z r = 0) (hc:IsCoprime q r):Function.Bijective (pencil F G T):=by
  suffices hu:LinearMap.ker (pencil F G T) = ⊥ from
    ⟨LinearMap.ker_eq_bot.mp hu,LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hu)⟩
  by_contra hu
  let S:=Set.range (fun L:R => (LinearMap.compRight k L.val:Module.End k (W →ₗ[k] V)))
  have hs:NilFamily S:=by
    refine nil_family_lift hr (LinearMap.id:(W →ₗ[k] V) →ₗ[k] W →ₗ[k] V)
      Function.injective_id ?_
    rintro _ ⟨L,rfl⟩
    exact ⟨L.val,L.property,fun _ _ => rfl⟩
  have ha:∀ B ∈ S,∀ w ∈ LinearMap.ker (pencil F G T),B w ∈ LinearMap.ker (pencil F G T):=by
    rintro _ ⟨L,rfl⟩ w hw
    apply pencil_ker.mpr
    intro x
    have he:=pencil_ker.mp hw x
    change F (L.val (w x)) = G (L.val (w (T x)))
    exact (DFunLike.congr_fun (hf L.val L.property).symm.eq _).trans
      ((congrArg L.val he).trans (DFunLike.congr_fun (hg L.val L.property).eq _))
  obtain ⟨w,hw,hw',hw0⟩:=common_kernel hs _ hu ha
  have hzero (x:W) (L:Module.End k V) (hl:L ∈ R):L (w x) = 0 :=
    DFunLike.congr_fun (hw0 _ (Set.mem_range_self (⟨L,hl⟩:R))) x
  apply hw'
  refine coprime_zero ?_ ht hz hc
  intro x
  have he:=pencil_ker.mp hw x
  rw [hf' _ (hzero _),hg' _ (hzero _)] at he
  exact he.symm
end CommonKernels
section RelativeKernels
variable {V:Type*} [AddCommGroup V] [Module k V]
  {U:Type*} [AddCommGroup U] [Module k U]
  {I:Type*} [AddCommGroup I] [Module k I]
def bEnd (F H:Module.End k V):Module.End k V:=F * H - H * F
lemma bracket_apply (F H:Module.End k V) (v:V) :
    bEnd F H v = F (H v) - H (F v):=rfl
lemma bracket_add (F H:Module.End k V) (v:V) :
    F (H v) = H (F v) + bEnd F H v:=by rw [bracket_apply,add_comm,sub_add_cancel]
lemma bracket_combo {F X Y A B:Module.End k V} (ha:Commute F A) (hb:Commute F B) :
    bEnd F (X * A - Y * B) = bEnd F X * A - bEnd F Y * B:=by
  have hx:F * X = X * F + bEnd F X:=LinearMap.ext (bracket_add _ _)
  have hy:F * Y = Y * F + bEnd F Y:=LinearMap.ext (bracket_add _ _)
  have h:=Axes.combo ha hb (Commute.one_right F) hx hy
  simp only [mul_one] at h
  rw [bEnd,h,add_sub_cancel_left]
structure Plane (d:Probe k A) (σ:Dist k A →ₐ[k] Module.End k V) where
  F:Module.End k V
  G:Module.End k V
  P:Module.End k V
  Q:Module.End k V
  Δ:Module.End k V
  c:V
  η:V →ₗ[k] k
  R:Set (Module.End k V)
  supp:d.Supported σ
  nil:NilFamily R
  inF:F ∈ R
  inG:G ∈ R
  inf':σ d.f ∈ R
  ing':σ d.g ∈ R
  commuteF:∀ b,Commute F (σ b)
  commuteG:∀ b,Commute G (σ b)
  FP:bEnd F P = Δ
  FQ:bEnd F Q = 0
  GP:bEnd G P = 0
  GQ:bEnd G Q = Δ
  fP:ScalarOn R (bEnd (σ d.f) P) 1
  fQ:ScalarOn R (bEnd (σ d.f) Q) 0
  gP:ScalarOn R (bEnd (σ d.g) P) 0
  gQ:ScalarOn R (bEnd (σ d.g) Q) 1
  Fc:F c = 0
  Gc:G c = 0
  fc':σ d.f c = 0
  gc':σ d.g c = 0
  ηc:η c = 1
  ηf:∀ v,η (σ d.f v) = η (F v)
  ηg:∀ v,η (σ d.g v) = η (G v)
namespace Plane
variable {d:Probe k A} {σ:Dist k A →ₐ[k] Module.End k V} (B:Plane d σ)
  (S:Module.End k U)
abbrev space:=LinearMap.ker (pencil B.F B.G S)
lemma space_iff {w:U →ₗ[k] V} :
    w ∈ B.space S ↔ ∀ u,B.F (w u) = B.G (w (S u)):=pencil_ker
lemma stable {L:Module.End k V} (hf:Commute B.F L) (hg:Commute B.G L)
    (w:U →ₗ[k] V) (hw:w ∈ B.space S):L.comp w ∈ B.space S:=by
  apply (B.space_iff S).mpr
  intro u
  have h:=(B.space_iff S).mp hw u
  exact (DFunLike.congr_fun hf.eq _).trans
    ((congrArg L h).trans (DFunLike.congr_fun hg.symm.eq _))
lemma action :
    ∃ τ:Dist k A →ₐ[k] Module.End k (B.space S),d.Supported τ ∧
      ∀ f w u,(τ f w).val u = σ f (w.val u):=by
  obtain ⟨ρ,hρ⟩:=post_action U σ
  have he (f:Dist k A) (w:U →ₗ[k] V) (hw:w ∈ B.space S) :
      ρ f w ∈ B.space S:=by
    rw [show ρ f w = (σ f).comp w from LinearMap.ext (hρ f w)]
    exact B.stable S (B.commuteF f) (B.commuteG f) w hw
  obtain ⟨τ,hτ⟩:=restrict_action ρ (B.space S) he
  have ha (f:Dist k A) (w:B.space S) (u:U) :
      (τ f w).val u = σ f (w.val u):=by rw [hτ,hρ]
  refine ⟨τ,?_,ha⟩
  intro f hf
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  rewrite [ha,B.supp _ hf]
  rfl
def operators:Set (Module.End k (B.space S)) :=
  {L | ∃ P ∈ B.R,∀ w u,(L w).val u = P (w.val u)}
lemma nil_operators:NilFamily (B.operators S) :=
  nil_family_lift B.nil (B.space S).subtype Subtype.val_injective (fun _ h => h)
lemma operators_all {w:B.space S} (hw:∀ L ∈ B.operators S,L w = 0) (u:U) :
    ∀ P ∈ B.R,P (w.val u) = 0:=by
  intro P hp
  let L:Module.End k (B.space S):=(LinearMap.compRight k P (M:=U)).restrict
    (B.stable S (B.nil.2 _ B.inF _ hp) (B.nil.2 _ B.inG _ hp))
  have hl:L ∈ B.operators S:=⟨P,hp,fun _ _ => rfl⟩
  change (L w).val u = 0
  rewrite [hw L hl]
  rfl
lemma aux_operator :
    ∃ H:Module.End k (B.space S),
      ∀ w u,(H w).val u = B.P (w.val (S u)) + B.Q (w.val u):=by
  let L:Module.End k (U →ₗ[k] V) :=
    (LinearMap.compRight k B.P).comp (LinearMap.lcomp k V S) + LinearMap.compRight k B.Q
  have hl (w:U →ₗ[k] V) (u:U):L w u = B.P (w (S u)) + B.Q (w u):=rfl
  have hp (w:U →ₗ[k] V) (hw:w ∈ B.space S):L w ∈ B.space S:=by
    apply (B.space_iff S).mpr
    intro u
    rw [hl,hl,map_add,map_add,bracket_add B.F B.P,bracket_add B.F B.Q,
      bracket_add B.G B.P,bracket_add B.G B.Q,B.FP,B.FQ,B.GP,B.GQ,
      LinearMap.zero_apply,LinearMap.zero_apply,(B.space_iff S).mp hw (S u),
      (B.space_iff S).mp hw u]
    abel
  exact ⟨L.restrict hp,fun _ _ => rfl⟩
lemma pre_operator :
    ∃ Z:Module.End k (B.space S),∀ w u,(Z w).val u = w.val (S u):=by
  let Z:Module.End k (B.space S):=(LinearMap.lcomp k V S).restrict (by
    intro w hw
    apply (B.space_iff S).mpr
    exact fun u => (B.space_iff S).mp hw (S u))
  exact ⟨Z,fun _ _ => rfl⟩
variable {τ:Dist k A →ₐ[k] Module.End k (B.space S)}
  {H:Module.End k (B.space S)}
set_option maxHeartbeats 800000 in
lemma aux_bracket
    (he:∀ f w u,(τ f w).val u = σ f (w.val u))
    (hh:∀ w u,(H w).val u = B.P (w.val (S u)) + B.Q (w.val u))
    (f:Dist k A) {a b:k}
    (hp:ScalarOn B.R (bEnd (σ f) B.P) a)
    (hq:ScalarOn B.R (bEnd (σ f) B.Q) b) :
    (∀ L ∈ B.operators S,Commute L (bEnd (τ f) H)) ∧
      ∀ w,(∀ L ∈ B.operators S,L w = 0) → ∀ u,
        (bEnd (τ f) H w).val u = a • w.val (S u) + b • w.val u:=by
  have ha (w:B.space S) (u:U) :
      (bEnd (τ f) H w).val u =
        bEnd (σ f) B.P (w.val (S u)) + bEnd (σ f) B.Q (w.val u):=by
    change (τ f (H w)).val u - (H (τ f w)).val u = _
    rw [he,hh,hh,he,he,map_add,bracket_apply,bracket_apply]
    abel
  constructor
  · rintro L ⟨P,hP,hL⟩
    change L * bEnd (τ f) H = bEnd (τ f) H * L
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [Module.End.mul_apply,Module.End.mul_apply,hL,ha,ha,hL,hL,map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (hp.1 P hP).eq _)
      (DFunLike.congr_fun (hq.1 P hP).eq _)
  · intro w hw u
    rw [ha,hp.2 _ (B.operators_all S hw _),hq.2 _ (B.operators_all S hw _)]
end Plane
end RelativeKernels
section RelativeTests
variable {V U I:Type*} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup I] [Module k I]
set_option maxHeartbeats 800000 in
lemma pencil_slice {F G H Z:Module.End k V} {T:Module.End k I} {R:Set (Module.End k V)}
    [Module.Finite k V] [Module.Finite k I] (hr:NilFamily R) (hf:F ∈ R) (hg:G ∈ R)
    (ha:∀ L ∈ R,Commute L (bEnd F H)) (hb:∀ L ∈ R,Commute L (bEnd G H))
    (ha':∀ v,(∀ L ∈ R,L v = 0) → bEnd F H v = Z v)
    (hb':∀ v,(∀ L ∈ R,L v = 0) → bEnd G H v = v)
    {q r:Polynomial k} (ht:Polynomial.aeval T q = 0)
    (hz:Polynomial.aeval Z r = 0) (hc:IsCoprime q r)
    {n:ℕ} (hn:(n.factorial:k) ≠ 0) (w:I →ₗ[k] V) (hw:pencil F G T w = 0) :
    ∃ z,(pencil F G T ^ n) z = w:=by
  have hk:=joint_kernel_bijective hr ha hb ha' hb' ht hz hc
  refine slice_range_bijective (H:=LinearMap.compRight k H) ?_ ?_ hk hn w hw
  · intro z
    apply LinearMap.ext
    intro x
    change F (H (z x)) - G (H (z (T x))) =
      H (F (z x) - G (z (T x))) + (bEnd F H (z x) - bEnd G H (z (T x)))
    rw [map_sub,bracket_apply,bracket_apply]
    abel
  · intro z
    apply LinearMap.ext
    intro x
    have hfa (v:V):F (bEnd F H v) = bEnd F H (F v) :=
      DFunLike.congr_fun (ha F hf).eq _
    have hga (v:V):G (bEnd F H v) = bEnd F H (G v) :=
      DFunLike.congr_fun (ha G hg).eq _
    have hfb (v:V):F (bEnd G H v) = bEnd G H (F v) :=
      DFunLike.congr_fun (hb F hf).eq _
    have hgb (v:V):G (bEnd G H v) = bEnd G H (G v) :=
      DFunLike.congr_fun (hb G hg).eq _
    simp only [pencil_apply,map_sub,hfa,hga,hfb,hgb]
    abel
lemma pencil_misses [Module.Finite k I] [Nontrivial I]
    {F G:Module.End k V} {T:Module.End k I} {j:I →ₗ[k] V} {r:V →ₗ[k] I}
    (hf:∀ x,F (j x) = 0) (hg:∀ x,G (j x) = 0) (hr:∀ x,r (j x) = x)
    (he:∀ v,r (F v) = T (r (G v))) :
    ∃ w,pencil F G T w = 0 ∧ ∀ z,pencil F G T z ≠ w:=by
  obtain ⟨b,hb⟩:∃ b,∀ x,sylvester T T x ≠ b:=by
    by_contra! h
    exact sylvester_not_surjective T h
  refine ⟨j.comp b,pencil_ker.mpr (fun _ => (hf _).trans (hg _).symm),?_⟩
  intro z hz
  apply hb ((r.comp G).comp z)
  apply LinearMap.ext
  intro x
  have h:=congrArg r (DFunLike.congr_fun hz x)
  change r (F (z x) - G (z (T x))) = r (j (b x)) at h
  rw [map_sub,he,hr] at h
  exact h
namespace Plane
variable {d:Probe k A} {σ:Dist k A →ₐ[k] Module.End k V} (B:Plane d σ)
  (S:Module.End k U) {τ:Dist k A →ₐ[k] Module.End k (B.space S)}
set_option maxHeartbeats 800000 in
lemma exact_at [Module.Finite k V] [Module.Finite k U] [Module.Finite k I]
    (he:∀ f w u,(τ f w).val u = σ f (w.val u))
    {T:Module.End k I} {q r:Polynomial k} (ht:Polynomial.aeval T q = 0)
    (hs:Polynomial.aeval S r = 0) (hc:IsCoprime q r)
    {n:ℕ} (hn:(n.factorial:k) ≠ 0) (w:I →ₗ[k] B.space S) (hw:d.test τ T w = 0) :
    ∃ z,(d.test τ T ^ n) z = w:=by
  obtain ⟨Z,hz⟩:=B.pre_operator S
  have hz':Polynomial.aeval Z r = 0 :=
    polynomial_pre (L:=(B.space S).subtype) Subtype.val_injective hz hs
  obtain ⟨H,hh⟩:=B.aux_operator S
  obtain ⟨ha,ha'⟩:=B.aux_bracket S he hh d.f B.fP B.fQ
  obtain ⟨hb,hb'⟩:=B.aux_bracket S he hh d.g B.gP B.gQ
  have hf:τ d.f ∈ B.operators S:=⟨σ d.f,B.inf',he d.f⟩
  have hg:τ d.g ∈ B.operators S:=⟨σ d.g,B.ing',he d.g⟩
  refine pencil_slice (B.nil_operators S) hf hg ha hb ?_ ?_ ht hz' hc hn w hw
  · intro v hv
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [ha' _ hv,hz,one_smul,zero_smul,add_zero]
  · intro v hv
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [hb' _ hv,zero_smul,one_smul,zero_add]
set_option maxHeartbeats 800000 in
lemma misses [Module.Finite k U] [Nontrivial U] (he:∀ f w u,(τ f w).val u = σ f (w.val u)) :
    ∃ w,d.test τ S.dualMap w = 0 ∧ ∀ z,d.test τ S.dualMap z ≠ w:=by
  let J:Module.Dual k U →ₗ[k] U →ₗ[k] V :=
    LinearMap.compRight k ((LinearMap.id:k →ₗ[k] k).smulRight B.c)
  have hj (x:Module.Dual k U):J x ∈ B.space S:=by
    apply (B.space_iff S).mpr
    intro u
    change B.F (x u • B.c) = B.G (x (S u) • B.c)
    rw [map_smul,map_smul,B.Fc,B.Gc,smul_zero,smul_zero]
  let j:=J.codRestrict (B.space S) hj
  let r:B.space S →ₗ[k] Module.Dual k U :=
    (LinearMap.compRight k B.η).comp (B.space S).subtype
  refine pencil_misses (j:=j) (r:=r) ?_ ?_ ?_ ?_
  · intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [he]
    change σ d.f (x u • B.c) = 0
    rw [map_smul,B.fc',smul_zero]
  · intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [he]
    change σ d.g (x u • B.c) = 0
    rw [map_smul,B.gc',smul_zero]
  · intro x
    apply LinearMap.ext
    intro u
    change B.η (x u • B.c) = x u
    rw [map_smul,B.ηc,smul_eq_mul,mul_one]
  · intro v
    apply LinearMap.ext
    intro u
    change B.η ((τ d.f v).val u) = B.η ((τ d.g v).val (S u))
    rw [he,he,B.ηf,B.ηg,(B.space_iff S).mp v.property u]
end Plane
namespace Probe
variable {d:Probe k A} {σ:Dist k A →ₐ[k] Module.End k V} {T:Module.End k I}
  {M:Valid k A} {n:ℕ}
def FullTest (d:Probe k A) (σ:Dist k A →ₐ[k] Module.End k V) (T:Module.End k I)
    (n:ℕ):Prop:=∀ w,d.test σ T w = 0 → ∃ z,(d.test σ T ^ n) z = w
lemma full_move {τ:Dist k A →ₐ[k] Module.End k U} (e:V ≃ₗ[k] U)
    (he:∀ f v,τ f (e v) = e (σ f v)) (h:d.FullTest σ T n):d.FullTest τ T n:=by
  intro w hw
  let v:=e.symm.toLinearMap.comp w
  have hv:e.toLinearMap.comp v = w:=by
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply _
  have h0:d.test σ T v = 0:=by
    apply pencil_ker.mpr
    intro x
    apply e.injective
    rw [← he,← he]
    change τ d.f ((e.toLinearMap.comp v) x) = τ d.g ((e.toLinearMap.comp v) (T x))
    rw [hv]
    exact pencil_ker.mp hw x
  obtain ⟨z,hz⟩:=h v h0
  have he' (b:Dist k A) (x:V):e.toLinearMap (σ b x) = τ b (e.toLinearMap x) :=
    (he b x).symm
  refine ⟨e.toLinearMap.comp z,?_⟩
  exact (pencil_power_move T e.toLinearMap (he' d.f) (he' d.g) n z).symm.trans
    ((congrArg (fun l => e.toLinearMap.comp l) hz).trans hv)
lemma test_transport (e:V ≃ₗ[k] Vec M)
    (he:∀ f v,dAct M f (e v) = e (σ f v)) (hs:d.Supported σ) :
    d.Exact T n M ↔ d.FullTest σ T n:=by
  constructor
  · intro hm
    have hsu:d.Supported (dAct M):=by
      intro f hf
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩:=e.surjective x
      rw [he,hs f hf,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    have he' (f:Dist k A) (x:Vec M):σ f (e.symm x) = e.symm (dAct M f x):=by
      obtain ⟨v,rfl⟩:=e.surjective x
      rw [he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact full_move e.symm he' (fun w => hm w (fun _ => whole hsu _))
  · intro h w _ hw
    exact full_move e he h w hw
end Probe
end RelativeTests
section PlaneObstruction
namespace Plane
variable {V:Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] [Module.Finite k A]
  {d:Probe k A} {σ:Dist k A →ₐ[k] Module.End k V} (B:Plane d σ)
set_option maxHeartbeats 800000 in
lemma model_of_parameter (r:Parameter k) :
    ∃ (M:Valid k A) (S:Module.End k (AdjoinRoot r.val))
      (τ:Dist k A →ₐ[k] Module.End k (B.space S)) (e:B.space S ≃ₗ[k] Vec M),
      Polynomial.aeval S r.val = 0 ∧ d.Supported τ ∧ d.Supported (dAct M) ∧
      (∀ f w u,(τ f w).val u = σ f (w.val u)) ∧
      ∀ f w,dAct M f (e w) = e (τ f w):=by
  haveI:Module.Finite k (AdjoinRoot r.val) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (parameter_ne r)).basis
  obtain ⟨S,hs⟩:=parameter_action r
  obtain ⟨τ,ht,hτ⟩:=B.action S
  obtain ⟨M,e,he⟩:=dist_model τ
  refine ⟨M,S,τ,e,hs,ht,?_,hτ,he⟩
  intro f hf
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩:=e.surjective x
  rw [action_matrix,he,ht f hf,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
set_option maxHeartbeats 1400000 in
theorem obstruction (B:Plane d σ) {p:ℕ} [CharP k p] (hp:p.Prime) :
    ¬ TensorFinite k A:=by
  intro hft
  choose M S τ e hS ht hm hτ he using B.model_of_parameter
  obtain ⟨s,hs⟩:=hft.retracts M
  obtain ⟨r,hr⟩:=fresh_parameter s
  haveI:Module.Finite k (AdjoinRoot r.val) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (parameter_ne r)).basis
  haveI:Nontrivial (AdjoinRoot r.val):=AdjoinRoot.nontrivial r.val
    (Polynomial.natDegree_pos_iff_degree_pos.mp r.property).ne'
  have hfac:((p - 1).factorial:k) ≠ 0:=by
    rw [Ne,CharP.cast_eq_zero_iff k p,hp.dvd_factorial,not_le]
    exact Nat.sub_lt hp.pos Nat.one_pos
  have htr:Polynomial.aeval (S r).dualMap r.val = 0 :=
    polynomial_pre (L:=(LinearMap.id:Module.Dual k (AdjoinRoot r.val) →ₗ[k]
      AdjoinRoot r.val →ₗ[k] k)) Function.injective_id (fun _ _ => rfl) (hS r)
  have hX:d.Exact (S r).dualMap (p - 1) (M r):=by
    apply Probe.exact_through (hs r)
    rintro _ ⟨t,hts,Y,rfl⟩
    haveI:Module.Finite k (AdjoinRoot t.val) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis (parameter_ne t)).basis
    refine Probe.exact_tensor hp (hm t) ?_ Y
    apply (Probe.test_transport (e t) (he t) (ht t)).mpr
    exact B.exact_at (S t) (hτ t) htr (hS t) (hr t hts) hfac
  have hfull:=(Probe.test_transport (e r) (he r) (ht r)).mp hX
  obtain ⟨w,hw,hw'⟩:=B.misses (S r) (hτ r)
  obtain ⟨z,hz⟩:=hfull w hw
  apply hw' ((d.test (τ r) (S r).dualMap ^ (p - 1 - 1)) z)
  rwa [← Module.End.mul_apply,← pow_succ',Nat.sub_add_cancel (Nat.sub_pos_of_lt hp.one_lt)]
end Plane
end PlaneObstruction
section SkewPrimitives
open scoped TensorProduct
open WithConv
abbrev Skew (k:Type u) [Field k] {A:Type v} [CommRing A] [HopfAlgebra k A] (a x:A) :
    Prop:=Coalgebra.comul (R:=k) x = x ⊗ₜ[k] 1 + a ⊗ₜ[k] x
def WI (f:Dist k A):Prop :=
  ∀ a:A,IsGroupLikeElem k a → ∀ x:A,f (a * x) = f x
lemma weight_one:WI (1:Dist k A):=by
  intro a ha x
  rw [dist_one,dist_one,Bialgebra.counit_mul,ha.counit_eq_one,one_mul]
lemma WI.translate_eq {f:Dist k A} (hf:WI f)
    {a:A} (ha:IsGroupLikeElem k a):trIn a f = f :=
  WithConv.ext (LinearMap.ext <| hf _ ha)
lemma WI.translate {f:Dist k A} (hf:WI f) (x:A) :
    WI (trIn x f):=by
  intro a ha b
  rw [trAp,mul_left_comm,hf _ ha,trAp]
lemma WI.aug {f:Dist k A} (hf:WI f) :
    WI (f - f 1 • (1:Dist k A)):=by
  intro a ha b
  rw [dist_sub_at,dist_sub_at,hf _ ha,dist_scale_at,dist_scale_at,weight_one _ ha]
lemma translate_group {a:A} (ha:IsGroupLikeElem k a) (f g:Dist k A) :
    trIn a (f * g) = trIn a f * trIn a g:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let d:=Coalgebra.Repr.arbitrary k b
  change (f * g) (a * b) = (trIn a f * trIn a g) b
  rewrite [dist_mul,Bialgebra.comul_mul,ha.comul_eq_tmul_self,← d.eq,Finset.mul_sum,
    map_sum,d.convMul_apply]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.dualDistrib_apply,trAp]
lemma WI.mul {f g:Dist k A} (hf:WI f) (hg:WI g) :
    WI (f * g):=by
  intro a ha b
  change trIn a (f * g) b = _
  rw [translate_group ha,hf.translate_eq ha,hg.translate_eq ha]
lemma WI.pow {f:Dist k A} (hf:WI f) (n:ℕ) :
    WI (f ^ n):=by
  induction n with
  | zero => rw [pow_zero]; exact weight_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf
lemma group_eval {a:A} (ha:IsGroupLikeElem k a) (f g:Dist k A) :
    (f * g) a = f a * g a:=by
  rewrite [dist_mul,ha.comul_eq_tmul_self,TensorProduct.dualDistrib_apply]
  rfl
lemma skew_eval {a x:A} (hx:Skew k a x) (f g:Dist k A) :
    (f * g) x = f x * g 1 + f a * g x:=by
  rewrite [dist_mul,hx,map_add,TensorProduct.dualDistrib_apply,TensorProduct.dualDistrib_apply]
  rfl
lemma skew_counit {a x:A} (ha:IsGroupLikeElem k a) (hx:Skew k a x) :
    Coalgebra.counit (R:=k) x = 0:=by
  have h:=skew_eval hx 1 1
  rw [one_mul,dist_one,dist_one,dist_one,Bialgebra.counit_one,ha.counit_eq_one,
    mul_one,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma antipode_skew {a x:A} (ha:IsGroupLikeElem k a) (hx:Skew k a x) :
    HopfAlgebra.antipode k x = -(HopfAlgebra.antipode k a * x):=by
  have h:=HopfAlgebra.mul_antipode_rTensor_comul_apply (R:=k) x
  rw [hx,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,map_add,
    LinearMap.mul'_apply,LinearMap.mul'_apply,mul_one,skew_counit ha hx,map_zero] at h
  exact eq_neg_of_add_eq_zero_left h
lemma translate_skew {a x:A} (hx:Skew k a x) (f g:Dist k A) :
    trIn x (f * g) =
      trIn x f * g + trIn a f * trIn x g:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let d:=Coalgebra.Repr.arbitrary k b
  change (f * g) (x * b) =
    (trIn x f * g) b + (trIn a f * trIn x g) b
  rewrite [dist_mul,Bialgebra.comul_mul,hx,← d.eq,add_mul,Finset.mul_sum,Finset.mul_sum,
    map_add,map_sum,map_sum,d.convMul_apply,d.convMul_apply]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,TensorProduct.dualDistrib_apply,
    trAp]
lemma translate_skew_inv {a x:A} (ha:IsGroupLikeElem k a) (hx:Skew k a x)
    {f:Dist k A} (hf:WI f) (g:Dist k A) :
    trIn x (f * g) = trIn x f * g + f * trIn x g:=by
  rw [translate_skew hx,hf.translate_eq ha]
lemma regular_skew {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    {a x:A} (hx:Skew k a x) (f:Dist k A) (b:A) :
    ρ f (x * b) = x * ρ f b + a * ρ (trIn x f) b:=by
  apply dist_ext (k:=k)
  intro g
  change g (ρ f (x * b)) = g.ofConv (x * ρ f b + a * ρ (trIn x f) b)
  rw [hr f g _,map_add]
  change trIn x (g * f) b =
    trIn x g (ρ f b) + trIn a g (ρ (trIn x f) b)
  rewrite [translate_skew hx,hr f _ b,hr (trIn x f) _ b]
  rfl
lemma regular_group {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    {a:A} (ha:IsGroupLikeElem k a) (f:Dist k A) (b:A) :
    ρ f (a * b) = a * ρ (trIn a f) b:=by
  apply dist_ext (k:=k)
  intro g
  rw [hr f g _]
  change trIn a (g * f) b = trIn a g (ρ (trIn a f) b)
  rw [translate_group ha,hr _ _ b]
lemma opposite_skew_general {E:Dist k A → Module.End k A} (he:∀ f,OppositeAction f (E f))
    {a x:A} (hx:Skew k a x) (f:Dist k A) (b:A) :
    E f (x * b) = x * E (trIn a f) b + E (trIn x f) b:=by
  apply dist_ext (k:=k)
  intro g
  change g (E f (x * b)) = g.ofConv (x * E (trIn a f) b + E (trIn x f) b)
  rw [he f g _,map_add]
  change trIn x (f * g) b =
    trIn x g (E (trIn a f) b) + g (E (trIn x f) b)
  rw [translate_skew hx,he (trIn a f) _ b,he (trIn x f) g b,
    dist_add_at,add_comm]
lemma opposite_group {E:Dist k A → Module.End k A} (he:∀ f,OppositeAction f (E f))
    {a:A} (ha:IsGroupLikeElem k a) (f:Dist k A) (b:A) :
    E f (a * b) = a * E (trIn a f) b:=by
  apply dist_ext (k:=k)
  intro g
  rw [he f g _]
  change trIn a (f * g) b = trIn a g (E (trIn a f) b)
  rw [translate_group ha,he _ _ b]
end SkewPrimitives
section SkewCoordinates
structure SkewAxes (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] where
  a:A
  b:A
  x:A
  y:A
  f:Dist k A
  g:Dist k A
  ga:IsGroupLikeElem k a
  gb:IsGroupLikeElem k b
  na:IsNilpotent (a - 1)
  nb:IsNilpotent (b - 1)
  px:Skew k a x
  py:Skew k b y
  wf:WI f
  wg:WI g
  f1:f 1 = 0
  g1:g 1 = 0
  fx:f x = 1
  fy:f y = 0
  gx:g x = 0
  gy:g y = 1
namespace SkewAxes
variable (d:SkewAxes k A)
def coords:Subalgebra k A :=
  Algebra.adjoin k {t | IsGroupLikeElem k t ∨ t = d.x ∨ t = d.y}
lemma mem_group {a:A} (h:IsGroupLikeElem k a):a ∈ d.coords :=
  Algebra.subset_adjoin (Or.inl h)
lemma mem_x:d.x ∈ d.coords:=Algebra.subset_adjoin (Or.inr (Or.inl rfl))
lemma mem_y:d.y ∈ d.coords:=Algebra.subset_adjoin (Or.inr (Or.inr rfl))
lemma coord_induction {P:A → Prop} (hone:P 1)
    (hadd:∀ a b,P a → P b → P (a + b)) (hsmul:∀ (c:k) a,P a → P (c • a))
    (hgrp:∀ a,IsGroupLikeElem k a → ∀ b,b ∈ d.coords → P b → P (a * b))
    (hsk:∀ a x,IsGroupLikeElem k a → x ∈ d.coords → Skew k a x →
      ∀ b,b ∈ d.coords → P b → P (x * b))
    {a:A} (ha:a ∈ d.coords):P a:=by
  have aux:∀ x ∈ d.coords,∀ b,b ∈ d.coords → P b → P (x * b):=by
    intro x hx
    unfold coords at hx
    refine Algebra.adjoin_induction (p:=fun t _ => ∀ b,b ∈ d.coords → P b → P (t * b))
      ?_ ?_ ?_ ?_ hx
    · rintro t (ht | rfl | rfl)
      · exact hgrp t ht
      · exact hsk _ _ d.ga d.mem_x d.px
      · exact hsk _ _ d.gb d.mem_y d.py
    · intro c b _ hb
      rw [← Algebra.smul_def]
      exact hsmul c b hb
    · intro u v _ _ hu hv b hmem hb
      rw [add_mul]
      exact hadd _ _ (hu _ hmem hb) (hv _ hmem hb)
    · intro u v _ hv' hu hv b hmem hb
      rw [mul_assoc]
      exact hu _ (d.coords.mul_mem hv' hmem) (hv b hmem hb)
  simpa only [mul_one] using aux a ha 1 d.coords.one_mem hone
lemma antipode_mem {a:A} (ha:a ∈ d.coords) :
    HopfAlgebra.antipode k a ∈ d.coords:=by
  refine d.coord_induction (P:=fun z => HopfAlgebra.antipode k z ∈ d.coords)
    ?_ ?_ ?_ ?_ ?_ ha
  · rw [HopfAlgebra.antipode_one]
    exact d.coords.one_mem
  · intro x y hx hy
    rw [map_add]
    exact d.coords.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact d.coords.smul_mem hx c
  · intro a ha b _ hb
    rw [HopfAlgebra.antipode_mul_distrib]
    exact d.coords.mul_mem (d.mem_group ha.antipode) hb
  · intro a x ha hx hp b _ hb
    rw [HopfAlgebra.antipode_mul_distrib,antipode_skew ha hp]
    exact d.coords.mul_mem (d.coords.neg_mem
      (d.coords.mul_mem (d.mem_group ha.antipode) hx)) hb
set_option maxHeartbeats 800000 in
lemma regular_mem {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    (f:Dist k A) {a:A} (ha:a ∈ d.coords):ρ f a ∈ d.coords:=by
  revert f
  refine d.coord_induction (P:=fun z => ∀ f,ρ f z ∈ d.coords) ?_ ?_ ?_ ?_ ?_ ha
  · intro f
    have he:ρ f 1 = f 1 • (1:A):=by
      apply dist_ext (k:=k)
      intro g
      rw [hr f g 1,group_eval IsGroupLikeElem.one,map_smul,smul_eq_mul,mul_comm]
    rw [he]
    exact d.coords.smul_mem d.coords.one_mem _
  · intro x y hx hy f
    rw [map_add]
    exact d.coords.add_mem (hx f) (hy f)
  · intro c x hx f
    rw [map_smul]
    exact d.coords.smul_mem (hx f) c
  · intro a ha b _ hb f
    rw [regular_group hr ha]
    exact d.coords.mul_mem (d.mem_group ha) (hb _)
  · intro a x ha hx hp b _ hb f
    rw [regular_skew hr hp]
    exact d.coords.add_mem (d.coords.mul_mem hx (hb f))
      (d.coords.mul_mem (d.mem_group ha) (hb _))
set_option maxHeartbeats 800000 in
lemma opposite_mem {E:Dist k A → Module.End k A} (he:∀ f,OppositeAction f (E f))
    (f:Dist k A) {a:A} (ha:a ∈ d.coords) :
    E f a ∈ d.coords:=by
  revert f
  refine d.coord_induction (P:=fun z => ∀ f,E f z ∈ d.coords)
    ?_ ?_ ?_ ?_ ?_ ha
  · intro f
    have hh:E f 1 = f 1 • (1:A):=by
      apply dist_ext (k:=k)
      intro g
      rw [he f g 1,group_eval IsGroupLikeElem.one,map_smul,smul_eq_mul]
    rw [hh]
    exact d.coords.smul_mem d.coords.one_mem _
  · intro x y hx hy f
    rw [map_add]
    exact d.coords.add_mem (hx f) (hy f)
  · intro c x hx f
    rw [map_smul]
    exact d.coords.smul_mem (hx f) c
  · intro a ha b _ hb f
    rw [opposite_group he ha]
    exact d.coords.mul_mem (d.mem_group ha) (hb _)
  · intro a x _ hx hp b _ hb f
    rw [opposite_skew_general he hp]
    exact d.coords.add_mem (d.coords.mul_mem hx (hb _)) (hb _)
lemma vanish_right {f:Dist k A} (hf:∀ b ∈ d.coords,f b = 0)
    (g:Dist k A) {a:A} (ha:a ∈ d.coords):(g * f) a = 0:=by
  revert f
  revert g
  refine d.coord_induction (P:=fun z => ∀ g f:Dist k A,
    (∀ b ∈ d.coords,f b = 0) → (g * f) z = 0) ?_ ?_ ?_ ?_ ?_ ha
  · intro g f hf
    rw [group_eval IsGroupLikeElem.one,hf _ d.coords.one_mem,mul_zero]
  · intro x y hx hy g f hf
    change (g * f).ofConv (x + y) = _
    rw [map_add,hx g f hf,hy g f hf,zero_add]
  · intro c x hx g f hf
    change (g * f).ofConv (c • x) = _
    rw [map_smul,hx g f hf,smul_zero]
  · intro x hx y _ hy g f hf
    change trIn x (g * f) y = _
    rw [translate_group hx]
    exact hy _ _ fun b hb => hf _ (d.coords.mul_mem (d.mem_group hx) hb)
  · intro a x _ hx hp y _ hy g f hf
    change trIn x (g * f) y = _
    rw [translate_skew hp,dist_add_at,hy _ f hf,zero_add]
    exact hy _ _ fun b hb => hf _ (d.coords.mul_mem hx hb)
set_option maxHeartbeats 800000 in
lemma symmetric {f g:Dist k A} (hf:WI f) (hg:WI g)
    {a:A} (ha:a ∈ d.coords):(f * g) a = (g * f) a:=by
  revert f g
  refine d.coord_induction
    (P:=fun z => ∀ {f g:Dist k A},WI f → WI g →
      (f * g) z = (g * f) z) ?_ ?_ ?_ ?_ ?_ ha
  · intro f g _ _
    rw [group_eval IsGroupLikeElem.one,group_eval IsGroupLikeElem.one,mul_comm]
  · intro x y hx hy f g hf hg
    change (f * g).ofConv (x + y) = (g * f).ofConv (x + y)
    rw [map_add,map_add,hx hf hg,hy hf hg]
  · intro c x hx f g hf hg
    change (f * g).ofConv (c • x) = (g * f).ofConv (c • x)
    rw [map_smul,map_smul,hx hf hg]
  · intro x hx y _ hy f g hf hg
    rw [(hf.mul hg) _ hx,(hg.mul hf) _ hx,hy hf hg]
  · intro a x ha _ hp y _ hy f g hf hg
    change trIn x (f * g) y = trIn x (g * f) y
    rw [translate_skew_inv ha hp hf,translate_skew_inv ha hp hg,dist_add_at,
      dist_add_at,hy (hf.translate _) hg,hy hf (hg.translate _),add_comm]
lemma power_derivative {a w x:A} (ha:a ∈ d.coords) (hw:IsGroupLikeElem k w)
    (hx:Skew k w x) {f:Dist k A} (hf:WI f) (n m:ℕ) :
    (trIn x (f ^ (n + 1)) * f ^ m) a =
      (↑(n + 1:ℕ):k) * (trIn x f * f ^ (n + m)) a:=by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f (n + 1),translate_skew_inv hw hx (hf.pow _),add_mul,dist_add_at,
      mul_assoc,← pow_succ',ih (m + 1),mul_assoc,
      d.symmetric (hf.pow (n + 1)) ((hf.translate x).mul (hf.pow m)) ha,
      mul_assoc,← pow_add,show m + (n + 1) = n + (m + 1) by omega,
      show n + 1 + m = n + (m + 1) by omega,Nat.cast_succ (n + 1),add_mul,one_mul]
lemma nil {p:ℕ} [CharP k p] (hp:p.Prime) {f:Dist k A}
    (hf:WI f) (hf':f 1 = 0) {a:A} (ha:a ∈ d.coords):(f ^ p) a = 0:=by
  refine d.coord_induction (P:=fun z => (f ^ p) z = 0) ?_ ?_ ?_ ?_ ?_ ha
  · have he:(f ^ p) 1 = f 1 ^ p:=map_pow (augmentation k A) f p
    rw [he,hf',zero_pow hp.ne_zero]
  · intro x y hx hy
    change (f ^ p).ofConv (x + y) = _
    rw [map_add,hx,hy,zero_add]
  · intro c x hx
    change (f ^ p).ofConv (c • x) = _
    rw [map_smul,hx,smul_zero]
  · intro x hx y _ hy
    rw [hf.pow p _ hx,hy]
  · intro w x hw _ hx y hy _
    have h:=d.power_derivative hy hw hx hf (p - 1) 0
    rw [Nat.sub_add_cancel hp.pos,pow_zero,mul_one,CharP.cast_eq_zero k p,zero_mul] at h
    exact h
variable [Module.Finite k A]
def probe:Probe k A where
  coords:=d.coords
  allowed:=WI
  f:=d.f
  g:=d.g
  af:=d.wf
  ag:=d.wg
  f1:=d.f1
  g1:=d.g1
  shift:=fun a _ h => h.translate a
  aug:=fun _ h => h.aug
  antipode_mem:=d.antipode_mem
  vanish:=by
    intro f hf g a ha
    obtain ⟨ρ,hr⟩:=regular_exists k A
    rw [← hr g]
    exact hf _ (d.regular_mem hr g ha)
  symmetric:=d.symmetric
  nil:=d.nil
end SkewAxes
end SkewCoordinates
section CoordinatesBimodule
namespace SkewAxes
variable (d:SkewAxes k A)
abbrev Carrier:=↥d.coords.toSubmodule
def mult (a:A) (ha:a ∈ d.coords):Module.End k d.Carrier :=
  (LinearMap.mulLeft k a).restrict (fun _ hx => d.coords.mul_mem ha hx)
lemma mult_apply (a:A) (ha:a ∈ d.coords) (v:d.Carrier) :
    (d.mult a ha v).val = a * v.val:=rfl
lemma mult_comm (a:A) (ha:a ∈ d.coords) (b:A) (hb:b ∈ d.coords) :
    Commute (d.mult a ha) (d.mult b hb):=by
  change d.mult a ha * d.mult b hb = d.mult b hb * d.mult a ha
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact mul_left_comm _ _ _
lemma mult_nil {a:A} (ha:a ∈ d.coords) (ha':IsNilpotent (a - 1)) :
    IsNilpotent (d.mult a ha - 1):=by
  obtain ⟨n,hn⟩:=ha'
  refine ⟨n,?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hh (m:ℕ):(((d.mult a ha - 1) ^ m) v).val = (a - 1) ^ m * v.val:=by
    induction m with
    | zero => simp
    | succ m ih =>
      rewrite [pow_succ',pow_succ' (a - 1),Module.End.mul_apply,mul_assoc,← ih,
        sub_mul,one_mul]
      rfl
  rewrite [hh,hn,zero_mul]
  rfl
structure Actions where
  σ:Dist k A →ₐ[k] Module.End k d.Carrier
  E:Dist k A → Module.End k d.Carrier
  right:∀ (f g:Dist k A) (v:d.Carrier),g.ofConv (σ f v).val = (g * f) v.val
  left:∀ (f g:Dist k A) (v:d.Carrier),g.ofConv (E f v).val = (f * g) v.val
lemma actions [Module.Finite k A]:Nonempty d.Actions:=by
  obtain ⟨ρ,hr⟩:=regular_exists k A
  choose E he using (opposite_exists (k:=k) (A:=A))
  obtain ⟨σ,hσ⟩:=restrict_action ρ d.coords.toSubmodule (fun f _ hx => d.regular_mem hr f hx)
  let T:Dist k A → Module.End k d.Carrier:=fun f =>
    (E f).restrict (fun _ hx => d.opposite_mem he f hx)
  refine ⟨⟨σ,T,?_,?_⟩⟩
  · intro f g v
    rw [hσ,hr]
  · intro f g v
    exact he f g v.val
namespace Actions
variable {d} (t:d.Actions)
lemma eval_right (f:Dist k A) (v:d.Carrier) :
    Coalgebra.counit (R:=k) (t.σ f v).val = f v.val:=by
  rw [← dist_one,t.right,one_mul]
lemma eval_left (f:Dist k A) (v:d.Carrier) :
    Coalgebra.counit (R:=k) (t.E f v).val = f v.val:=by
  rw [← dist_one,t.left,mul_one]
lemma vanish_left (t:d.Actions) {f:Dist k A} (hf:∀ a ∈ d.coords,f a = 0) (g:Dist k A)
    {a:A} (ha:a ∈ d.coords):(f * g) a = 0:=by
  let v:d.Carrier:=⟨a,ha⟩
  exact (t.right g f v).symm.trans (hf _ (t.σ g v).property)
lemma supported [Module.Finite k A]:d.probe.Supported t.σ:=by
  intro f hf
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.σ f v).val = g.ofConv 0
  rw [t.right,d.vanish_right hf _ v.property,map_zero]
lemma commute_cross (f g:Dist k A):Commute (t.E f) (t.σ g):=by
  change t.E f * t.σ g = t.σ g * t.E f
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro x
  rw [Module.End.mul_apply,Module.End.mul_apply,t.left,t.right,t.right,t.left,mul_assoc]
lemma commute_left {f g:Dist k A} (hf:WI f) (hg:WI g) :
    Commute (t.E f) (t.E g):=by
  change t.E f * t.E g = t.E g * t.E f
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro x
  rw [Module.End.mul_apply,Module.End.mul_apply,t.left,t.left,t.left,t.left,
    ← mul_assoc,← mul_assoc]
  have h:∀ a ∈ d.coords,(g * f - f * g) a = 0 :=
    fun a ha => (dist_sub_at _ _ a).trans (sub_eq_zero.mpr (d.symmetric hg hf ha))
  have hz:=t.vanish_left h x v.property
  rwa [sub_mul,dist_sub_at,sub_eq_zero] at hz
lemma commute_weight_right {f:Dist k A} (hf:WI f)
    {a:A} (ha:IsGroupLikeElem k a):Commute (t.σ f) (d.mult a (d.mem_group ha)):=by
  change t.σ f * d.mult a (d.mem_group ha) = d.mult a (d.mem_group ha) * t.σ f
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.σ f (d.mult a (d.mem_group ha) v)).val =
    trIn a g (t.σ f v).val
  rw [t.right,mult_apply,t.right,← trAp,translate_group ha,hf.translate_eq ha]
lemma commute_weight_left {f:Dist k A} (hf:WI f)
    {a:A} (ha:IsGroupLikeElem k a):Commute (t.E f) (d.mult a (d.mem_group ha)):=by
  change t.E f * d.mult a (d.mem_group ha) = d.mult a (d.mem_group ha) * t.E f
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.E f (d.mult a (d.mem_group ha) v)).val =
    trIn a g (t.E f v).val
  rw [t.left,mult_apply,t.left,← trAp,translate_group ha,hf.translate_eq ha]
lemma left_aug (f:Dist k A) :
    t.E (f - f 1 • (1:Dist k A)) = t.E f - f 1 • (1:Module.End k d.Carrier):=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.E (f - f 1 • (1:Dist k A)) v).val = g.ofConv ((t.E f v).val - f 1 • v.val)
  rw [t.left,sub_mul,smul_mul_assoc,one_mul,dist_sub_at,dist_scale_at,
    map_sub,map_smul,t.left,smul_eq_mul]
lemma left_nil {p:ℕ} [CharP k p] (hp:p.Prime) {f:Dist k A}
    (hf:WI f) (h:f 1 = 0):t.E f ^ p = 0:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  have hh (n:ℕ) (b:Dist k A):b ((t.E f ^ n) v).val = (f ^ n * b) v.val:=by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (t.E f),Module.End.mul_apply,t.left,ih,← mul_assoc,← pow_succ]
  change g ((t.E f ^ p) v).val = g.ofConv 0
  rw [hh,map_zero]
  exact t.vanish_left (fun _ hx => d.nil hp hf h hx) g v.property
lemma bracket_right {a x:A} (ha:IsGroupLikeElem k a) (hm:x ∈ d.coords)
    (hx:Skew k a x) (f:Dist k A) :
    bEnd (t.σ f) (d.mult x hm) = d.mult a (d.mem_group ha) * t.σ (trIn x f):=by
  apply LinearMap.ext
  intro v
  rw [bracket_apply,sub_eq_iff_eq_add]
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.σ f (d.mult x hm v)).val =
    g.ofConv (a * (t.σ (trIn x f) v).val + x * (t.σ f v).val)
  rw [t.right,mult_apply,map_add]
  change trIn x (g * f) v.val =
    trIn a g (t.σ (trIn x f) v).val + trIn x g (t.σ f v).val
  rw [translate_skew hx,t.right,t.right,dist_add_at,add_comm]
lemma bracket_left {a x:A} (ha:IsGroupLikeElem k a) (hm:x ∈ d.coords)
    (hx:Skew k a x) {f:Dist k A} (hf:WI f) :
    bEnd (t.E f) (d.mult x hm) = t.E (trIn x f):=by
  apply LinearMap.ext
  intro v
  rw [bracket_apply,sub_eq_iff_eq_add]
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.E f (d.mult x hm v)).val =
    g.ofConv ((t.E (trIn x f) v).val + x * (t.E f v).val)
  rw [t.left,mult_apply,map_add]
  change trIn x (f * g) v.val =
    g (t.E (trIn x f) v).val + trIn x g (t.E f v).val
  rw [translate_skew_inv ha hx hf,t.left,t.left,dist_add_at]
end Actions
end SkewAxes
end CoordinatesBimodule
section SkewOperators
namespace SkewAxes.Actions
variable {d:SkewAxes k A} (t:d.Actions)
lemma commute_sub_one {X Y:Module.End k d.Carrier} (h:Commute X Y):
    Commute (X - 1) Y:=by
  change (X - 1) * Y = Y * (X - 1)
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,
    LinearMap.sub_apply,Module.End.one_apply,map_sub]
  have hh:X (Y v) = Y (X v):=by
    simpa only [Module.End.mul_apply] using DFunLike.congr_fun h.eq v
  rw [hh]
lemma commute_sub_one_right {X Y:Module.End k d.Carrier} (h:Commute X Y):
    Commute X (Y - 1):=by
  change X * (Y - 1) = (Y - 1) * X
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,
    LinearMap.sub_apply,Module.End.one_apply,map_sub]
  have hh:X (Y v) = Y (X v):=by
    simpa only [Module.End.mul_apply] using DFunLike.congr_fun h.eq v
  rw [hh]
def fam:Set (Module.End k d.Carrier) :=
  {L | (∃ f:Dist k A,WI f ∧ f 1 = 0 ∧ (L = t.σ f ∨ L = t.E f)) ∨
    ∃ a:A,∃ ha:IsGroupLikeElem k a,IsNilpotent (a - 1) ∧
      L = d.mult a (d.mem_group ha) - 1}
lemma family_right {f:Dist k A} (hf:WI f) (h:f 1 = 0) :
    t.σ f ∈ t.fam:=Or.inl ⟨f,hf,h,Or.inl rfl⟩
lemma family_left {f:Dist k A} (hf:WI f) (h:f 1 = 0) :
    t.E f ∈ t.fam:=Or.inl ⟨f,hf,h,Or.inr rfl⟩
lemma family_weight {a:A} (ha:IsGroupLikeElem k a) (hn:IsNilpotent (a - 1)) :
    d.mult a (d.mem_group ha) - 1 ∈ t.fam:=Or.inr ⟨a,ha,hn,rfl⟩
lemma central_weight {a:A} (ha:IsGroupLikeElem k a) (L:Module.End k d.Carrier)
    (hl:L ∈ t.fam):Commute L (d.mult a (d.mem_group ha)):=by
  rcases hl with ⟨f,hf,_,rfl | rfl⟩ | ⟨b,hb,_,rfl⟩
  · exact t.commute_weight_right hf ha
  · exact t.commute_weight_left hf ha
  · exact commute_sub_one (d.mult_comm b (d.mem_group hb) a (d.mem_group ha))
lemma central_left {f:Dist k A} (hf:WI f) (L:Module.End k d.Carrier)
    (hl:L ∈ t.fam):Commute L (t.E f):=by
  rcases hl with ⟨g,hg,_,rfl | rfl⟩ | ⟨b,hb,_,rfl⟩
  · exact (t.commute_cross f g).symm
  · exact t.commute_left hg hf
  · exact commute_sub_one (t.commute_weight_left hf hb).symm
variable [Module.Finite k A]
lemma central_right {f:Dist k A} (hf:WI f) (L:Module.End k d.Carrier)
    (hl:L ∈ t.fam):Commute L (t.σ f):=by
  rcases hl with ⟨g,hg,_,rfl | rfl⟩ | ⟨b,hb,_,rfl⟩
  · exact Probe.supported_commute t.supported hg hf
  · exact t.commute_cross g f
  · exact commute_sub_one (t.commute_weight_right hf hb).symm
lemma nil_family {p:ℕ} [CharP k p] (hp:p.Prime):NilFamily t.fam:=by
  constructor
  · rintro _ (⟨f,hf,hz,rfl | rfl⟩ | ⟨a,ha,hn,rfl⟩)
    · exact ⟨p,Probe.supported_nil t.supported hp hf hz⟩
    · exact ⟨p,t.left_nil hp hf hz⟩
    · exact d.mult_nil _ hn
  · rintro L hl _ (⟨f,hf,_,rfl | rfl⟩ | ⟨a,ha,_,rfl⟩)
    · exact t.central_right hf _ hl
    · exact t.central_left hf _ hl
    · exact commute_sub_one_right (t.central_weight ha L hl)
lemma right_scalar (hn:NilFamily t.fam) {f:Dist k A} (hf:WI f) :
    ScalarOn t.fam (t.σ f) (f 1):=by
  apply ScalarOn.of_shift hn
  have h:=t.family_right hf.aug (augmentation_sub f)
  rwa [map_sub,map_smul,map_one (t.σ)] at h
lemma left_scalar (hn:NilFamily t.fam) {f:Dist k A} (hf:WI f) :
    ScalarOn t.fam (t.E f) (f 1):=by
  apply ScalarOn.of_shift hn
  rw [← t.left_aug]
  exact t.family_left hf.aug (augmentation_sub f)
lemma weight_scalar (hn:NilFamily t.fam) {a:A} (ha:IsGroupLikeElem k a)
    (h:IsNilpotent (a - 1)):ScalarOn t.fam (d.mult a (d.mem_group ha)) 1:=by
  apply ScalarOn.of_shift hn
  rw [one_smul]
  exact t.family_weight ha h
lemma right_bracket_scalar (hn:NilFamily t.fam) {a x:A} (ha:IsGroupLikeElem k a)
    (h:IsNilpotent (a - 1)) (hm:x ∈ d.coords) (hx:Skew k a x) {f:Dist k A}
    (hf:WI f) :
    ScalarOn t.fam (bEnd (t.σ f) (d.mult x hm)) (f x):=by
  rw [t.bracket_right ha hm hx]
  have hh:=(t.weight_scalar hn ha h).mul (t.right_scalar hn (hf.translate x))
  rwa [one_mul,trAp,mul_one] at hh
lemma left_derivative_scalar (hn:NilFamily t.fam) {f:Dist k A}
    (hf:WI f) (x:A) :
    ScalarOn t.fam (t.E (trIn x f)) (f x):=by
  simpa only [trAp,mul_one] using t.left_scalar hn (hf.translate x)
def operator (x y:A) (hx:x ∈ d.coords) (hy:y ∈ d.coords) (g:Dist k A) :
    Module.End k d.Carrier :=
  d.mult x hx * t.E (trIn y g) - d.mult y hy * t.E (trIn x g)
lemma operator_left {a b x y:A} (ha:IsGroupLikeElem k a) (hb:IsGroupLikeElem k b)
    (hx:x ∈ d.coords) (hy:y ∈ d.coords) (hpx:Skew k a x) (hpy:Skew k b y)
    {f g:Dist k A} (hf:WI f) (hg:WI g) :
    bEnd (t.E f) (t.operator x y hx hy g) =
      t.E (trIn x f) * t.E (trIn y g) -
        t.E (trIn y f) * t.E (trIn x g):=by
  rw [operator,bracket_combo (t.commute_left hf (hg.translate y))
    (t.commute_left hf (hg.translate x)),t.bracket_left ha hx hpx hf,t.bracket_left hb hy hpy hf]
lemma operator_zero {a b x y:A} (ha:IsGroupLikeElem k a) (hb:IsGroupLikeElem k b)
    (hx:x ∈ d.coords) (hy:y ∈ d.coords) (hpx:Skew k a x) (hpy:Skew k b y)
    {f:Dist k A} (hf:WI f) :
    bEnd (t.E f) (t.operator x y hx hy f) = 0:=by
  rw [t.operator_left ha hb hx hy hpx hpy hf hf]
  exact sub_eq_zero.mpr (t.commute_left (hf.translate x) (hf.translate y)).eq
lemma operator_scalar (hn:NilFamily t.fam) {a b x y:A} (ha:IsGroupLikeElem k a)
    (hb:IsGroupLikeElem k b) (hna:IsNilpotent (a - 1)) (hnb:IsNilpotent (b - 1))
    (hx:x ∈ d.coords) (hy:y ∈ d.coords) (hpx:Skew k a x) (hpy:Skew k b y)
    {f g:Dist k A} (hf:WI f) (hg:WI g) :
    ScalarOn t.fam (bEnd (t.σ f) (t.operator x y hx hy g)) (f x * g y - f y * g x):=by
  rw [operator,bracket_combo (t.commute_cross (trIn y g) f).symm
    (t.commute_cross (trIn x g) f).symm]
  exact ((t.right_bracket_scalar hn ha hna hx hpx hf).mul
    (t.left_derivative_scalar hn hg y)).sub
      ((t.right_bracket_scalar hn hb hnb hy hpy hf).mul (t.left_derivative_scalar hn hg x))
lemma constant_right {f:Dist k A} (hf:f 1 = 0) :
    t.σ f ⟨1,d.coords.one_mem⟩ = 0:=by
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.σ f ⟨1,d.coords.one_mem⟩).val = g.ofConv 0
  rw [t.right,map_zero]
  change (g * f) 1 = 0
  rw [group_eval IsGroupLikeElem.one,hf,mul_zero]
lemma constant_left {f:Dist k A} (hf:f 1 = 0) :
    t.E f ⟨1,d.coords.one_mem⟩ = 0:=by
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.E f ⟨1,d.coords.one_mem⟩).val = g.ofConv 0
  rw [t.left,map_zero]
  change (f * g) 1 = 0
  rw [group_eval IsGroupLikeElem.one,hf,zero_mul]
set_option maxHeartbeats 1000000 in
lemma plane {p:ℕ} [CharP k p] (hp:p.Prime):Nonempty (Plane d.probe t.σ):=by
  have hn:=t.nil_family hp
  let P:=t.operator d.x d.y d.mem_x d.mem_y d.g
  let Q:=t.operator d.y d.x d.mem_y d.mem_x d.f
  let η:=(Coalgebra.counit (R:=k)).comp d.coords.toSubmodule.subtype
  have hp' {f g:Dist k A} (hf:WI f) (hg:WI g) :=
    t.operator_scalar hn d.ga d.gb d.na d.nb d.mem_x d.mem_y d.px d.py hf hg
  have hq' {f g:Dist k A} (hf:WI f) (hg:WI g) :=
    t.operator_scalar hn d.gb d.ga d.nb d.na d.mem_y d.mem_x d.py d.px hf hg
  refine ⟨⟨t.E d.f,t.E d.g,P,Q,bEnd (t.E d.f) P,
    ⟨1,d.coords.one_mem⟩,η,t.fam,t.supported,hn,t.family_left d.wf d.f1,
    t.family_left d.wg d.g1,t.family_right d.wf d.f1,t.family_right d.wg d.g1,
    t.commute_cross d.f,t.commute_cross d.g,rfl,
    t.operator_zero d.gb d.ga d.mem_y d.mem_x d.py d.px d.wf,
    t.operator_zero d.ga d.gb d.mem_x d.mem_y d.px d.py d.wg,?_,?_,?_,?_,?_,
    t.constant_left d.f1,t.constant_left d.g1,t.constant_right d.f1,t.constant_right d.g1,
    Bialgebra.counit_one,?_,?_⟩⟩
  · dsimp only [P,Q]
    rw [t.operator_left d.gb d.ga d.mem_y d.mem_x d.py d.px d.wg d.wf,
      t.operator_left d.ga d.gb d.mem_x d.mem_y d.px d.py d.wf d.wg,
      (t.commute_left (d.wg.translate d.y) (d.wf.translate d.x)).eq,
      (t.commute_left (d.wg.translate d.x) (d.wf.translate d.y)).eq]
  · simpa only [d.fx,d.fy,d.gx,d.gy,one_mul,zero_mul,sub_zero] using! hp' d.wf d.wg
  · simpa only [d.fx,d.fy,one_mul,zero_mul,sub_zero] using! hq' d.wf d.wf
  · simpa only [d.gx,d.gy,one_mul,zero_mul,sub_zero] using! hp' d.wg d.wg
  · simpa only [d.fx,d.fy,d.gx,d.gy,one_mul,zero_mul,sub_zero] using! hq' d.wg d.wf
  · intro v
    exact (t.eval_right d.f v).trans (t.eval_left d.f v).symm
  · intro v
    exact (t.eval_right d.g v).trans (t.eval_left d.g v).symm
end SkewAxes.Actions
theorem SkewAxes.obstruction [Module.Finite k A] (d:SkewAxes k A)
    {p:ℕ} [CharP k p] (hp:p.Prime):¬ TensorFinite k A:=by
  obtain ⟨t⟩:=d.actions
  obtain ⟨B⟩:=t.plane hp
  exact B.obstruction hp
end SkewOperators
section WeightSeparation
open WithConv
structure WeightProjection (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] where
  L:Dist k A
  unit:L 1 = 1
  other:∀ a:GroupLike k A,a ≠ 1 → L a.val = 0
lemma projection_exists (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Nonempty (WeightProjection k A):=by
  have h:LinearIndependent k (GroupLike.val (R:=k) (A:=A)):=linearIndep_groupLikeVal
  let W:=Submodule.span k (Set.range (GroupLike.val (R:=k) (A:=A)))
  let t:W →ₗ[k] k:=(Finsupp.lapply (1:GroupLike k A)).comp h.repr
  obtain ⟨φ,hφ⟩:=t.exists_extend
  have he (a:GroupLike k A):φ a.val = Finsupp.single a (1:k) 1:=by
    let v:W:=⟨a.val,Submodule.subset_span (Set.mem_range_self a)⟩
    change φ (W.subtype v) = _
    rw [← LinearMap.comp_apply,hφ]
    change h.repr v 1 = _
    rw [h.repr_eq_single a v rfl]
  refine ⟨⟨toConv φ,?_,?_⟩⟩
  · exact (he 1).trans (Finsupp.single_eq_same)
  · intro a ha
    exact (he a).trans (Finsupp.single_eq_of_ne ha.symm)
namespace WeightProjection
variable (P:WeightProjection k A)
def normalize (a x:A):A:=x - P.L x • ((1:A) - a)
lemma normalize_eq_zero {a x:A} (ha:IsGroupLikeElem k a) :
    P.normalize a x = 0 ↔ ∃ c:k,x = c • ((1:A) - a):=by
  constructor
  · intro h
    exact ⟨P.L x,sub_eq_zero.mp h⟩
  · rintro ⟨c,rfl⟩
    by_cases he:a = 1
    · simp [he,normalize]
    have hz:=P.other ⟨a,ha⟩ (fun h => he (congrArg GroupLike.val h))
    change P.L a = 0 at hz
    unfold normalize
    rw [map_smul,map_sub,P.unit,hz,sub_zero,smul_eq_mul,mul_one,sub_self]
noncomputable def remove_weights (f:Dist k A):Dist k A:=distProduct f P.L - f 1 • P.L
lemma remove_weights_eq (f:Dist k A):P.remove_weights f = f * P.L - f 1 • P.L:=rfl
lemma remove_at_weight (f:Dist k A) {a:A} (ha:IsGroupLikeElem k a) :
    P.remove_weights f a = 0:=by
  rw [P.remove_weights_eq,dist_sub_at,group_eval ha,dist_scale_at]
  by_cases h:a = 1
  · rw [h,sub_self]
  · have hz:P.L a = 0:=P.other ⟨a,ha⟩ (fun he => h (congrArg GroupLike.val he))
    rw [hz,mul_zero,mul_zero,sub_zero]
lemma remove_at_skew (f:Dist k A) {a x:A} (hx:Skew k a x) :
    P.remove_weights f x = f (P.normalize a x):=by
  rw [P.remove_weights_eq,dist_sub_at,skew_eval hx,dist_scale_at,P.unit,mul_one,
    normalize,map_sub,map_smul,map_sub,smul_eq_mul]
  ring
variable [Module.Finite k A]
set_option maxHeartbeats 1000000 in
lemma invariant_distribution (f:Dist k A) :
    ∃ g:Dist k A,WI g ∧ g 1 = 0 ∧
      ∀ a x:A,IsGroupLikeElem k a → Skew k a x → g x = f (P.normalize a x):=by
  classical
  haveI:Finite (GroupLike k A) :=
    (linearIndep_groupLikeVal (R:=k) (A:=A)).finite_of_isNoetherian
  letI:=Fintype.ofFinite (GroupLike k A)
  let s:A:=∑ a:GroupLike k A,a.val
  have hmul (a:A) (ha:IsGroupLikeElem k a):s * a = s:=by
    dsimp only [s]
    rw [Finset.sum_mul]
    exact (Group.mulRight_bijective (⟨a,ha⟩:GroupLike k A)).sum_comp GroupLike.val
  let h:=P.remove_weights f
  refine ⟨trIn s (h * P.L),?_,?_,?_⟩
  · intro a ha x
    rw [trAp,← mul_assoc,hmul a ha,trAp]
  · rw [trAp,mul_one]
    dsimp only [s]
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [group_eval a.isGroupLikeElem_val,show h a.val = 0 from
        P.remove_at_weight f a.isGroupLikeElem_val,zero_mul]
  · intro a x ha hx
    rw [trAp]
    dsimp only [s]
    rw [Finset.sum_mul,map_sum,Finset.sum_eq_single (1:GroupLike k A)]
    · change (h * P.L) (1 * x) = _
      rw [one_mul,skew_eval hx,P.unit,show h a = 0 from P.remove_at_weight f ha,
        zero_mul,add_zero,mul_one]
      exact P.remove_at_skew f hx
    · intro b _ hb
      change trIn b.val (h * P.L) x = 0
      rw [translate_group b.isGroupLikeElem_val,skew_eval hx,trAp,
        trAp,trAp,trAp,mul_one,P.other b hb,
        show h (b.val * a) = 0 from P.remove_at_weight f (b.isGroupLikeElem_val.mul ha),
        mul_zero,zero_mul,add_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
set_option maxHeartbeats 800000 in
lemma axes_of_independent {a b x y:A} (ha:IsGroupLikeElem k a)
    (hb:IsGroupLikeElem k b) (hna:IsNilpotent (a - 1)) (hnb:IsNilpotent (b - 1))
    (hx:Skew k a x) (hy:Skew k b y) (hnx:P.normalize a x ≠ 0)
    (hxy:¬ ∃ c:k,P.normalize b y = c • P.normalize a x):Nonempty (SkewAxes k A):=by
  let v:=P.normalize a x
  let w:=P.normalize b y
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one k hnx
  have hn:w - φ w • v ≠ 0:=fun h => hxy ⟨φ w,sub_eq_zero.mp h⟩
  obtain ⟨ψ,hψ⟩:=Module.Projective.exists_dual_eq_one k hn
  let g:Dist k A:=toConv ψ - ψ v • toConv φ
  have hgv:g v = 0:=by
    change ψ v - ψ v * φ (P.normalize a x) = 0
    rw [hφ,mul_one,sub_self]
  have hgw:g w = 1:=by
    change ψ w - ψ v * φ w = 1
    rw [map_sub,map_smul,smul_eq_mul,mul_comm (φ w)] at hψ
    exact hψ
  let f:Dist k A:=toConv φ - φ w • g
  have hfv:f v = 1:=by
    change φ v - φ w * g v = 1
    rw [hgv,mul_zero,sub_zero]
    exact hφ
  have hfw:f w = 0:=by
    change φ w - φ w * g w = 0
    rw [hgw,mul_one,sub_self]
  obtain ⟨F,hF,hF1,hf⟩:=P.invariant_distribution f
  obtain ⟨G,hG,hG1,hg⟩:=P.invariant_distribution g
  exact ⟨⟨a,b,x,y,F,G,ha,hb,hna,hnb,hx,hy,hF,hG,hF1,hG1,
    (hf _ _ ha hx).trans hfv,(hf _ _ hb hy).trans hfw,
    (hg _ _ ha hx).trans hgv,(hg _ _ hb hy).trans hgw⟩⟩
theorem unique_skew_line {p:ℕ} [CharP k p] (hp:p.Prime)
    (hft:TensorFinite k A)
    {a b x y:A} (ha:IsGroupLikeElem k a) (hb:IsGroupLikeElem k b)
    (hna:IsNilpotent (a - 1)) (hnb:IsNilpotent (b - 1))
    (hx:Skew k a x) (hy:Skew k b y) (hnx:P.normalize a x ≠ 0) :
    ∃ c:k,P.normalize b y = c • P.normalize a x:=by
  by_contra h
  obtain ⟨d⟩:=P.axes_of_independent ha hb hna hnb hx hy hnx h
  exact d.obstruction hp hft
end WeightProjection
end WeightSeparation
section ExtensionLines
lemma WeightProjection.normalize_eval (P:WeightProjection k A)
    {a x:A} (ha:IsGroupLikeElem k a) (hx:Skew k a x) (f g:Dist k A) :
    (f * g) (P.normalize a x) =
      f (P.normalize a x) * g 1 + f a * g (P.normalize a x):=by
  simp only [WeightProjection.normalize,map_sub,map_smul,smul_eq_mul,
    skew_eval hx,group_eval ha,group_eval (IsGroupLikeElem.one (R:=k) (A:=A))]
  ring
lemma WeightProjection.weight_eq (P:WeightProjection k A)
    {a b x y:A} (ha:IsGroupLikeElem k a) (hb:IsGroupLikeElem k b)
    (hx:Skew k a x) (hy:Skew k b y) (hny:P.normalize b y ≠ 0)
    {c:k} (hc:P.normalize b y = c • P.normalize a x):a = b:=by
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one k hny
  let g:=WithConv.toConv φ
  have hg:g (P.normalize b y) = 1:=hφ
  have hg':c * g (P.normalize a x) = 1:=by
    rw [hc,map_smul,smul_eq_mul] at hg
    exact hg
  apply dist_ext (k:=k)
  intro f
  have h:=P.normalize_eval hb hy f g
  rw [hg,mul_one,hc,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    P.normalize_eval ha hx] at h
  calc
    f a = f a * (c * g (P.normalize a x)):=by rw [hg',mul_one]
    _ = f b:=by linear_combination h
def OneExtension (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]:Prop :=
  ∀ a b x y:A,IsGroupLikeElem k a → IsGroupLikeElem k b → Skew k a x → Skew k b y →
    (¬ ∃ c:k,x = c • ((1:A) - a)) → (¬ ∃ c:k,y = c • ((1:A) - b)) →
      a = b ∧ ∃ c e:k,y = c • x + e • ((1:A) - a)
theorem one_extension_nil [Module.Finite k A]
    (hnil:∀ a:A,IsGroupLikeElem k a → IsNilpotent (a - 1))
    {p:ℕ} [CharP k p] (hp:p.Prime) (hft:TensorFinite k A) :
    OneExtension k A:=by
  intro a b x y ha hb hx hy hx' hy'
  obtain ⟨P⟩:=projection_exists k A
  have hnx:=(P.normalize_eq_zero ha).not.mpr hx'
  have hny:=(P.normalize_eq_zero hb).not.mpr hy'
  obtain ⟨c,hc⟩:=P.unique_skew_line hp hft ha hb (hnil a ha) (hnil b hb) hx hy hnx
  have he:=P.weight_eq ha hb hx hy hny hc
  subst b
  refine ⟨rfl,c,P.L y - c * P.L x,?_⟩
  unfold WeightProjection.normalize at hc
  rw [smul_sub c,smul_smul] at hc
  rw [sub_smul]
  exact (sub_eq_iff_eq_add.mp hc).trans (by abel)
end ExtensionLines
namespace Serial
section Covers
variable {R M N Q:Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
def Single (R M:Type*) [Ring R] [AddCommGroup M] [Module R M]:Prop :=
  ∀ L P:Submodule R M,IsCompl L P → L = ⊥ ∨ P = ⊥
def Thin (R M:Type*) [Ring R] [AddCommGroup M] [Module R M]:Prop :=
  ∀ L P:Submodule R M,L ⊔ P = ⊤ → L = ⊤ ∨ P = ⊤
def Chain (R M:Type*) [Ring R] [AddCommGroup M] [Module R M]:Prop :=
  ∀ L P:Submodule R M,L ≤ P ∨ P ≤ L
lemma single_nil [IsArtinian R M] [IsNoetherian R M] (hs:Single R M)
    {f:Module.End R M} (hn:¬ Function.Surjective f):IsNilpotent f:=by
  obtain ⟨n,h,hp⟩:=(f.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  rcases hs _ _ h with hk | hr
  · have hz:=h.sup_eq_top
    rw [hk,bot_sup_eq,LinearMap.range_eq_top] at hz
    exfalso
    apply hn
    intro x
    obtain ⟨y,hy⟩:=hz x
    exact ⟨(f ^ (n - 1)) y,by
      rwa [← Module.End.mul_apply,← pow_succ',Nat.sub_add_cancel hp]⟩
  · exact ⟨n,LinearMap.range_eq_bot.mp hr⟩
lemma thin_of_single [IsArtinian R M] [IsNoetherian R M] [Module.Projective R M]
    (hs:Single R M):Thin R M:=by
  intro L P h
  by_cases hl:L = ⊤
  · exact Or.inl hl
  right
  let q:=L.subtype.coprod P.subtype
  have hq:Function.Surjective q:=by
    rw [← LinearMap.range_eq_top,LinearMap.range_coprod,Submodule.range_subtype,
      Submodule.range_subtype,h]
  obtain ⟨r,hr⟩:=Module.projective_lifting_property q LinearMap.id hq
  let f:Module.End R M:=L.subtype.comp ((LinearMap.fst R L P).comp r)
  have hf:¬ Function.Surjective f:=by
    intro hu
    apply hl
    exact Submodule.eq_top_iff'.mpr fun x => by
      obtain ⟨y,rfl⟩:=hu x
      exact (r y).1.property
  have hi:=(Module.End.isUnit_iff _).mp (single_nil hs hf).isUnit_one_sub
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨y,rfl⟩:=hi.2 x
  have he:(r y).1.val + (r y).2.val = y:=DFunLike.congr_fun hr y
  change y - (r y).1.val ∈ P
  have hp:y - (r y).1.val = (r y).2.val :=
    sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))
  rw [hp]
  exact (r y).2.property
lemma baer_of_split (h:Module.Baer R M) (i:N →ₗ[R] M) (r:M →ₗ[R] N)
    (hi:∀ x,r (i x) = x):Module.Baer R N:=by
  intro I g
  obtain ⟨l,hl⟩:=h I (i.comp g)
  refine ⟨r.comp l,?_⟩
  intro x hx
  rw [LinearMap.comp_apply,hl x hx,LinearMap.comp_apply,hi]
lemma projective_of_compl [Module.Projective R M] {L P:Submodule R M}
    (h:IsCompl L P):Module.Projective R L :=
  Module.Projective.of_split L.subtype (L.projectionOnto P h)
    (LinearMap.ext fun _ => Submodule.projectionOnto_apply_left h _)
lemma baer_of_compl (hi:Module.Baer R M) {L P:Submodule R M}
    (h:IsCompl L P):Module.Baer R L :=
  baer_of_split hi L.subtype (L.projectionOnto P h) (Submodule.projectionOnto_apply_left h)
lemma thin_image (ht:Thin R M) (f:M →ₗ[R] N) (hs:Function.Surjective f) :
    Thin R N:=by
  intro L P h
  have hi:L.comap f ⊔ P.comap f = ⊤:=by
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx:f x ∈ L ⊔ P:=by rw [h]; exact Submodule.mem_top
    obtain ⟨l,hl,y,hy,he⟩:=Submodule.mem_sup.mp hx
    obtain ⟨u,rfl⟩:=hs l
    refine Submodule.mem_sup.mpr ⟨u,hl,x - u,?_,by abel⟩
    change f (x - u) ∈ P
    rw [map_sub,← he,add_sub_cancel_left]
    exact hy
  have hh (D:Submodule R N) (hd:D.comap f = ⊤):D = ⊤:=by
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x,rfl⟩:=hs y
    exact (Submodule.eq_top_iff'.mp hd x)
  exact (ht _ _ hi).imp (hh L) (hh P)
lemma below_coatom (ht:Thin R M) {K:Submodule R M} (hk:IsCoatom K)
    {L:Submodule R M} (hl:L ≠ ⊤):L ≤ K:=by
  by_contra h
  have he:=hk.2 _ (show K < K ⊔ L from lt_of_le_not_ge le_sup_left
    (fun hu => h (le_sup_right.trans hu)))
  exact hl ((ht _ _ he).resolve_left hk.1)
lemma lifts_onto (ht:Thin R M) [IsSimpleModule R N] {q:M →ₗ[R] N}
    (hq:Function.Surjective q) {r:Q →ₗ[R] M} (hr:Function.Surjective (q.comp r)) :
    Function.Surjective r:=by
  rw [← LinearMap.range_eq_top]
  by_contra h
  have hle:=below_coatom ht (LinearMap.isCoatom_ker_of_surjective hq) h
  haveI:=IsSimpleModule.nontrivial R N
  obtain ⟨x,hx⟩:=exists_ne (0:N)
  obtain ⟨y,rfl⟩:=hr x
  exact hx (hle (LinearMap.mem_range_self r y))
lemma small_cyclic (ht:Thin R M) [IsNoetherian R M] [Nontrivial M] :
    ∃ x:M,∀ y:M,∃ a:R,a • x = y:=by
  obtain ⟨K,hk,_⟩:=IsCoatomic.eq_top_or_exists_le_coatom
    (⊥:Submodule R M) |>.resolve_left bot_ne_top
  obtain ⟨x,_,hx⟩:=SetLike.exists_of_lt hk.lt_top
  have h:Submodule.span R ({x}:Set M) = ⊤:=by
    by_contra hn
    exact hx (below_coatom ht hk hn (Submodule.mem_span_singleton_self x))
  exact ⟨x,fun y => Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.mem_top)⟩
end Covers
section Projectors
variable {R M:Type*} [Ring R] [AddCommGroup M] [Module R M]
lemma nested {U:Submodule R M} {e:Module.End R M} (he:LinearMap.IsProj U e)
    {L P:Submodule R U} (h:IsCompl L P) :
    LinearMap.IsProj (L.map U.subtype)
      (U.subtype.comp ((L.projection P h).comp he.codRestrict)):=by
  constructor
  · intro x
    exact ⟨_,Submodule.projection_apply_mem h _,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    change U.subtype (L.projection P h (he.codRestrict x.val)) = U.subtype x
    rw [he.codRestrict_apply_cod,Submodule.projection_apply_of_mem_left h hx]
lemma strict_part {U:Submodule R M} {L P:Submodule R U} (h:IsCompl L P)
    (hp:P ≠ ⊥):L.map U.subtype < U:=by
  have hlt:L < ⊤:=by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hi:=h.inf_eq_bot
    rw [he,top_inf_eq] at hi
    exact hp hi
  have hh:=Submodule.map_strictMono_of_injective U.subtype_injective hlt
  rwa [Submodule.map_subtype_top] at hh
lemma single_projector [IsArtinian R M] {x:M} (hx:x ≠ 0) :
    ∃ (U:Submodule R M) (e:Module.End R M),
      LinearMap.IsProj U e ∧ e x ≠ 0 ∧ Single R U:=by
  let s:Set (Submodule R M):={U | ∃ e:Module.End R M,LinearMap.IsProj U e ∧ e x ≠ 0}
  have hs:s.Nonempty:=⟨⊤,1,⟨fun _ => Submodule.mem_top,fun _ _ => rfl⟩,hx⟩
  obtain ⟨U,⟨e,he,h⟩,hmin⟩:=wellFounded_lt.has_min s hs
  refine ⟨U,e,he,h,?_⟩
  intro L P hc
  by_contra! hn
  have hz {V W:Submodule R U} (hv:IsCompl V W) (hw:W ≠ ⊥) :
      he.codRestrict x ∈ W:=by
    rw [← Submodule.projection_apply_eq_zero_iff hv]
    by_contra hne
    refine hmin _ ⟨_,nested he hv,?_⟩ (strict_part hv hw)
    intro hz
    exact hne (U.subtype_injective (hz.trans (map_zero _).symm))
  have h0:=Submodule.disjoint_def.mp hc.disjoint _
    (hz hc.symm hn.1) (hz hc hn.2)
  exact h (congrArg Subtype.val h0)
set_option maxHeartbeats 800000 in
lemma finite_parts [IsArtinian R M] :
    ∃ s:Finset (Submodule R M),
      (∀ U ∈ s,IsComplemented U ∧ Single R U) ∧
        ∀ D:Submodule R M,(∀ U ∈ s,U ≤ D) → D = ⊤:=by
  classical
  have aux (U:Submodule R M) (e:Module.End R M) (he:LinearMap.IsProj U e) :
      ∃ s:Finset (Submodule R M),
        (∀ V ∈ s,IsComplemented V ∧ Single R V) ∧
          ∀ D:Submodule R M,(∀ V ∈ s,V ≤ D) → U ≤ D:=by
    induction U using IsArtinian.induction generalizing e with
    | hgt U ih =>
      by_cases hs:Single R U
      · refine ⟨{U},?_,fun D h => h _ (Finset.mem_singleton_self _)⟩
        intro V hv
        obtain rfl:=Finset.mem_singleton.mp hv
        exact ⟨⟨_,he.isCompl⟩,hs⟩
      unfold Single at hs
      push Not at hs
      obtain ⟨L,P,h,hl,hp⟩:=hs
      obtain ⟨s,hs,hsl⟩:=ih _ (strict_part h hp) _ (nested he h)
      obtain ⟨t,ht,htp⟩:=ih _ (strict_part h.symm hl) _ (nested he h.symm)
      refine ⟨s ∪ t,fun V hv => (Finset.mem_union.mp hv).elim (hs V) (ht V),?_⟩
      intro D hd
      have hh:=sup_le (hsl D (fun _ hv => hd _ (Finset.mem_union_left _ hv)))
        (htp D (fun _ hv => hd _ (Finset.mem_union_right _ hv)))
      rwa [← Submodule.map_sup,h.sup_eq_top,Submodule.map_subtype_top] at hh
  obtain ⟨s,hs,he⟩:=aux ⊤ 1 ⟨fun _ => Submodule.mem_top,fun _ _ => rfl⟩
  exact ⟨s,hs,fun D h => top_unique (he D h)⟩
end Projectors
section Presentations
variable {R X S P Q:Type*} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup S] [Module R S] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1200000 in
lemma thin_kernel [IsSimpleModule R S] [Module.Projective R P] [Module.Projective R Q]
    [IsArtinian R Q] [IsNoetherian R Q] (hi:Module.Baer R Q)
    (w:P →ₗ[R] S) (hw:Function.Surjective w)
    (f:Q →ₗ[R] P) (hf:LinearMap.range f = LinearMap.ker w)
    (ha:IsAtom (LinearMap.ker f)) (ht:Thin R X)
    (q:X →ₗ[R] S) (hq:Function.Surjective q) :
    Thin R (LinearMap.ker q):=by
  obtain ⟨x,hx,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot ha.1
  obtain ⟨U,e,he,hne,hu⟩:=single_projector (R:=R) hn
  let K:=LinearMap.ker e
  have hd:Disjoint (LinearMap.ker f) K:=by
    by_contra h
    exact hne (ha.not_disjoint_iff_le.mp h hx)
  let i:=f.comp K.subtype
  have hii:Function.Injective i:=by
    intro b c h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hd
    · rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact h
    · exact K.sub_mem b.property c.property
  obtain ⟨r,hr⟩:=(baer_of_compl hi he.isCompl.symm).extension_property i hii LinearMap.id
  obtain ⟨g,hg⟩:=Module.projective_lifting_property q w hq
  let z:=g - g.comp (i.comp r)
  have hz (a:P):q (z a) = w a:=by
    have heq (b:P):q (g b) = w b:=DFunLike.congr_fun hg b
    have h0:w (i (r a)) = 0:=by
      rw [← LinearMap.mem_ker,← hf]
      exact LinearMap.mem_range_self _ _
    change q (g a - g (i (r a))) = w a
    rw [map_sub,heq,heq,h0,sub_zero]
  have hz':Function.Surjective z :=
    lifts_onto ht hq (show Function.Surjective (q.comp z) by
      rw [show q.comp z = w from LinearMap.ext hz]
      exact hw)
  have hz0 (b:K):z (i b) = 0:=by
    change g (i b) - g (i (r (i b))) = 0
    rw [show r (i b) = b from DFunLike.congr_fun hr b,sub_self]
  have hmem (b:U):z (f b.val) ∈ LinearMap.ker q:=by
    rw [LinearMap.mem_ker,hz,← LinearMap.mem_ker,← hf]
    exact LinearMap.mem_range_self _ _
  letI:Module.Projective R U:=projective_of_compl he.isCompl
  apply thin_image (thin_of_single hu)
    ((z.comp (f.comp U.subtype)).codRestrict (LinearMap.ker q) hmem)
  intro y
  obtain ⟨a,hya⟩:=hz' y.val
  have hy:a ∈ LinearMap.range f:=by
    rw [hf,LinearMap.mem_ker,← hz,hya]
    exact y.property
  obtain ⟨b,rfl⟩:=hy
  have hb:b - e b ∈ K:=by
    change e (b - e b) = 0
    rw [map_sub,he.map_id _ (he.map_mem _),sub_self]
  have hh:z (f (b - e b)) = 0:=hz0 ⟨_,hb⟩
  rw [map_sub,map_sub,sub_eq_zero] at hh
  exact ⟨he.codRestrict b,Subtype.ext (hh.symm.trans hya)⟩
def Narrow (R:Type*) [Ring R]:Prop :=
  ∀ P:Submodule R R,IsComplemented P → Single R P →
    ∀ K:Submodule R P,IsCoatom K → Thin R K
lemma thin_cover [IsArtinianRing R] [IsNoetherian R X] [Nontrivial X]
    (ht:Thin R X) :
    ∃ P:Submodule R R,IsComplemented P ∧ Single R P ∧
      ∃ g:P →ₗ[R] X,Function.Surjective g:=by
  classical
  obtain ⟨x,hx⟩:=small_cyclic ht
  let g:=LinearMap.toSpanSingleton R X x
  obtain ⟨s,hs,h⟩:=finite_parts (R:=R) (M:=R)
  obtain ⟨K,hk,_⟩:=IsCoatomic.eq_top_or_exists_le_coatom
    (⊥:Submodule R X) |>.resolve_left bot_ne_top
  by_contra hn
  have he:K.comap g = ⊤:=by
    apply h
    intro P hp a ha
    have hne:LinearMap.range (g.comp P.subtype) ≠ ⊤:=by
      intro hsurj
      rw [LinearMap.range_eq_top] at hsurj
      exact hn ⟨P,(hs P hp).1,(hs P hp).2,g.comp P.subtype,hsurj⟩
    exact below_coatom ht hk hne (LinearMap.mem_range_self (g.comp P.subtype) ⟨a,ha⟩)
  apply hk.1
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨a,rfl⟩:=hx y
  exact Submodule.eq_top_iff'.mp he a
lemma thin_radical [IsArtinianRing R] [IsNoetherian R X] (hr:Narrow R)
    (ht:Thin R X) {K:Submodule R X} (hk:IsCoatom K):Thin R K:=by
  haveI:Nontrivial X:=by
    obtain ⟨x,_,hx⟩:=SetLike.exists_of_lt hk.lt_top
    exact ⟨x,0,fun he => hx (he.symm ▸ K.zero_mem)⟩
  obtain ⟨P,hp,hs,g,hg⟩:=thin_cover ht
  letI:IsSimpleModule R (X ⧸ K):=isSimpleModule_iff_isCoatom.mpr hk
  have hco:IsCoatom (K.comap g):=by
    have h:=LinearMap.isCoatom_ker_of_surjective (f:=K.mkQ.comp g)
      (K.mkQ_surjective.comp hg)
    rwa [LinearMap.ker_comp,Submodule.ker_mkQ] at h
  apply thin_image (hr P hp hs _ hco)
    ((g.comp (K.comap g).subtype).codRestrict K (fun x => x.property))
  intro x
  obtain ⟨y,hy⟩:=hg x.val
  have hm:g y ∈ K:=hy.symm ▸ x.property
  exact ⟨⟨y,hm⟩,Subtype.ext hy⟩
end Presentations
section Chains
variable {R:Type*} [Ring R] {M:Type w} [AddCommGroup M] [Module R M]
  {N:Type*} [AddCommGroup N] [Module R N]
lemma chain_image (ht:Chain R M) (f:M →ₗ[R] N) (hf:Function.Surjective f) :
    Chain R N:=by
  have h {L P:Submodule R N} (hle:L.comap f ≤ P.comap f):L ≤ P:=by
    intro x hx
    obtain ⟨y,rfl⟩:=hf x
    exact @hle y hx
  exact fun L P => (ht (L.comap f) (P.comap f)).imp h h
set_option maxHeartbeats 800000 in
lemma chain_of_thin [IsArtinianRing R] (hr:Narrow R)
    [IsArtinian R M] [IsNoetherian R M] (ht:Thin R M):Chain R M:=by
  suffices aux:∀ n:ℕ,∀ (Y:Type w) [AddCommGroup Y] [Module R Y]
      [IsArtinian R Y] [IsNoetherian R Y],
      Module.length R Y ≤ (n:ℕ∞) → Thin R Y → Chain R Y from
    aux (Module.length R M).toNat M (ENat.natCast_toNat Module.length_ne_top).symm.le ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ _ _ hl h L P
    by_cases he:L = ⊤
    · exact Or.inr (he.symm ▸ le_top)
    by_cases he':P = ⊤
    · exact Or.inl (he'.symm ▸ le_top)
    obtain ⟨K,hk,hlk⟩:=(eq_top_or_exists_le_coatom L).resolve_left he
    have hpk:=below_coatom h hk he'
    have heq:=ENat.natCast_toNat (Module.length_ne_top (R:=R) (M:=K))
    have hn:(Module.length R K).toNat < n:=by
      have hlt:((Module.length R K).toNat:ℕ∞) < n:=by
        rw [heq]
        exact (Submodule.length_lt hk.1).trans_le hl
      exact_mod_cast hlt
    have hch:=ih _ hn K heq.symm.le (thin_radical hr h hk)
    have hmon {A B:Submodule R Y} (ha:A ≤ K)
        (hab:A.comap K.subtype ≤ B.comap K.subtype):A ≤ B:=by
      intro x hx
      exact @hab ⟨x,ha hx⟩ hx
    exact (hch (L.comap K.subtype) (P.comap K.subtype)).imp (hmon hlk) (hmon hpk)
lemma chain_summand [IsArtinianRing R] [IsNoetherianRing R] (hr:Narrow R)
    {P:Submodule R R} (hp:IsComplemented P) (hs:Single R P) :
    Chain R P:=by
  obtain ⟨L,hl⟩:=hp
  letI:Module.Projective R P:=projective_of_compl hl
  exact chain_of_thin hr (thin_of_single hs)
lemma chain_le [IsArtinian R M] [IsNoetherian R M] (hc:Chain R M)
    {L P:Submodule R M} (hl:Module.length R L ≤ Module.length R P):L ≤ P:=by
  rcases hc L P with h | h
  · exact h
  by_contra hn
  rw [Module.length_submodule,Module.length_submodule] at hl
  exact (not_lt_of_ge hl) (Submodule.height_strictMono (lt_of_le_not_ge h hn))
lemma chain_finite [IsArtinian R M] [IsNoetherian R M] (hc:Chain R M) :
    Finite (Submodule R M):=by
  let f:Submodule R M → Fin ((Module.length R M).toNat + 1) :=
    fun L => ⟨(Module.length R L).toNat,Nat.lt_succ_of_le
      (ENat.toNat_le_toNat (Module.length_le_of_injective L.subtype L.subtype_injective)
        Module.length_ne_top)⟩
  apply Finite.of_injective f
  intro L P h
  have he:(Module.length R L).toNat = (Module.length R P).toNat :=
    congrArg Fin.val h
  have he':=congrArg (Nat.cast:ℕ → ℕ∞) he
  rw [ENat.natCast_toNat Module.length_ne_top,
    ENat.natCast_toNat Module.length_ne_top] at he'
  exact le_antisymm (chain_le hc he'.le) (chain_le hc he'.ge)
end Chains
section Quotients
variable {R M:Type*} [Ring R] [AddCommGroup M] [Module R M]
def Separates (R M:Type*) [Ring R] [AddCommGroup M] [Module R M]:Prop :=
  ∀ x:M,x ≠ 0 → ∃ f:M →ₗ[R] R,f x ≠ 0
lemma covering_parts {s:Finset (Submodule R R)}
    (hs:∀ D:Submodule R R,(∀ U ∈ s,U ≤ D) → D = ⊤)
    (D:Submodule R M) (hd:∀ U ∈ s,∀ f:U →ₗ[R] M,LinearMap.range f ≤ D) :
    D = ⊤:=by
  apply Submodule.eq_top_iff'.mpr
  intro x
  let f:=LinearMap.toSpanSingleton R M x
  have he:D.comap f = ⊤:=by
    apply hs
    intro U hu a ha
    exact hd _ hu (f.comp U.subtype) (LinearMap.mem_range_self (f.comp U.subtype) ⟨a,ha⟩)
  have h:f 1 ∈ D:=Submodule.eq_top_iff'.mp he 1
  exact (LinearMap.toSpanSingleton_apply_one R M x) ▸ h
set_option maxHeartbeats 800000 in
lemma maximum_image [Nontrivial M] [IsArtinian R M] [IsNoetherian R M]
    {s:Finset (Submodule R R)}
    (hs:∀ D:Submodule R R,(∀ U ∈ s,U ≤ D) → D = ⊤) :
    ∃ U ∈ s,∃ f:U →ₗ[R] M,LinearMap.range f ≠ ⊥ ∧
      ∀ V ∈ s,∀ g:V →ₗ[R] M,
        Module.length R (LinearMap.range g) ≤ Module.length R (LinearMap.range f):=by
  let t:Set ℕ:={n | ∃ U ∈ s,∃ f:U →ₗ[R] M,LinearMap.range f ≠ ⊥ ∧
    (Module.length R (LinearMap.range f)).toNat = n}
  have ht:t.Finite:=by
    apply (Set.finite_le_nat (Module.length R M).toNat).subset
    rintro _ ⟨U,_,f,_,rfl⟩
    exact ENat.toNat_le_toNat (Module.length_le_of_injective
      (LinearMap.range f).subtype (LinearMap.range f).subtype_injective) Module.length_ne_top
  have hne:t.Nonempty:=by
    by_contra hn
    apply bot_ne_top (α:=Submodule R M)
    apply covering_parts hs
    intro U hu f
    apply le_of_eq
    by_contra h
    exact hn ⟨_,U,hu,f,h,rfl⟩
  obtain ⟨n,hn,hmax⟩:=Set.exists_max_image t id ht hne
  obtain ⟨U,hu,f,hf,rfl⟩:=hn
  refine ⟨U,hu,f,hf,?_⟩
  intro V hv g
  by_cases hg:LinearMap.range g = ⊥
  · rw [hg,Module.length_bot]
    exact zero_le
  have h:(Module.length R (LinearMap.range g)).toNat ≤
      (Module.length R (LinearMap.range f)).toNat:=hmax _ ⟨V,hv,g,hg,rfl⟩
  have h':((Module.length R (LinearMap.range g)).toNat:ℕ∞) ≤
      (Module.length R (LinearMap.range f)).toNat:=by exact_mod_cast h
  rwa [ENat.natCast_toNat Module.length_ne_top,ENat.natCast_toNat Module.length_ne_top] at h'
lemma embeds_in_part [IsArtinianRing R] [IsArtinian R M]
    (hc:Separates R M) {L:Submodule R M} (hl:L ≠ ⊥) (hh:Chain R L) :
    ∃ U:Submodule R R,IsComplemented U ∧ Single R U ∧
      ∃ g:M →ₗ[R] U,Function.Injective (g.comp L.subtype):=by
  obtain ⟨x,hx,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hl
  haveI:Nontrivial L :=
    ⟨⟨x,hx⟩,0,fun h => hn (congrArg Subtype.val h)⟩
  obtain ⟨K,hk⟩:=IsAtomic.exists_atom (α:=Submodule R L)
  obtain ⟨y,hy,hny⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk.1
  obtain ⟨f,hf⟩:=hc y.val (fun h => hny (Subtype.ext h))
  obtain ⟨U,e,he,hne,hu⟩:=single_projector (R:=R) hf
  let g:=he.codRestrict.comp f
  refine ⟨U,⟨_,he.isCompl⟩,hu,g,?_⟩
  rw [← LinearMap.ker_eq_bot]
  have h:¬ K ≤ LinearMap.ker (g.comp L.subtype):=by
    intro hle
    have heq:g y.val = 0:=hle hy
    exact hne (congrArg Subtype.val heq)
  exact (hk.lt_iff.mp (lt_of_le_not_ge ((hh K _).resolve_left h) h))
set_option maxHeartbeats 1200000 in
lemma all_quotients [IsArtinianRing R] [IsNoetherianRing R]
    [IsArtinian R M] [IsNoetherian R M] [Nontrivial M]
    (hr:Narrow R) (hc:Separates R M) (hm:Single R M)
    {s:Finset (Submodule R R)}
    (hp:∀ U ∈ s,IsComplemented U ∧ Single R U)
    (hs:∀ D:Submodule R R,(∀ U ∈ s,U ≤ D) → D = ⊤) :
    ∃ U ∈ s,∃ K:Submodule R U,Nonempty ((U ⧸ K) ≃ₗ[R] M):=by
  obtain ⟨U,hu,f,hf,hmax⟩:=maximum_image (M:=M) hs
  let L:=LinearMap.range f
  have hl:Chain R L:=chain_image (chain_summand hr (hp U hu).1 (hp U hu).2)
    f.rangeRestrict f.surjective_rangeRestrict
  obtain ⟨W,hw,hw',g,hi⟩:=embeds_in_part hc hf hl
  have hch:=chain_summand hr hw hw'
  have he:L ⊔ LinearMap.ker g = ⊤:=by
    apply covering_parts hs
    intro V hv a
    have hle:LinearMap.range (g.comp a) ≤ LinearMap.range (g.comp L.subtype):=by
      apply chain_le hch
      rw [← (LinearEquiv.ofInjective _ hi).length_eq]
      refine le_trans ?_ (hmax V hv a)
      let b:=g.comp (LinearMap.range a).subtype
      have heq:LinearMap.range (g.comp a) = LinearMap.range b:=by
        rw [LinearMap.range_comp,show b = g.comp (LinearMap.range a).subtype from rfl,
          LinearMap.range_comp,Submodule.range_subtype]
      rw [heq]
      exact Module.length_le_of_surjective b.rangeRestrict b.surjective_rangeRestrict
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩:=hle (LinearMap.mem_range_self _ x)
    refine Submodule.mem_sup.mpr ⟨y.val,y.property,a x - y.val,?_,by abel⟩
    change g (a x - y.val) = 0
    rw [map_sub,sub_eq_zero]
    exact hy.symm
  have hd:Disjoint L (LinearMap.ker g):=by
    apply Submodule.disjoint_def.mpr
    intro x hx h
    have h0:(⟨x,hx⟩:L) = 0:=hi ((show g x = 0 from h).trans (map_zero _).symm)
    exact congrArg Subtype.val h0
  have hk:=(hm _ _ ⟨hd,codisjoint_iff.mpr he⟩).resolve_left hf
  rw [hk,sup_bot_eq] at he
  exact ⟨U,hu,_,⟨f.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp he)⟩⟩
end Quotients
end Serial
section MatrixModules
variable {V:Type w} [AddCommGroup V] [Module k V]
instance dist_finite [Module.Finite k A]:Module.Finite k (Dist k A) :=
  Module.Finite.of_surjective (WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap
    (WithConv.linearEquiv k (A →ₗ[k] k)).symm.surjective
lemma action_tower {B:Type*} [Ring B] [Algebra k B] (ρ:B →ₐ[k] Module.End k V) :
    letI:=Module.compHom V ρ.toRingHom
    IsScalarTower k B V:=by
  letI:=Module.compHom V ρ.toRingHom
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change ρ (algebraMap k B c) x = c • x
  rewrite [ρ.commutes,Algebra.algebraMap_eq_smul_one]
  rfl
lemma matrix_equiv {M N:Valid k A} (e:Vec M ≃ₗ[k] Vec N)
    (he:∀ (a:Dist k A) x,e (dAct M a x) = dAct N a (e x)) :
    IsIsomorphic k M.val N.val:=by
  apply arrows_iso (M:=M) (N:=N) (Q:=LinearMap.toMatrix' e.symm.toLinearMap)
    (matrix_of_morphism (M:=M) (N:=N) e.toLinearMap he)
  · rw [← LinearMap.toMatrix'_comp,show e.symm.toLinearMap.comp e.toLinearMap =
      LinearMap.id from LinearMap.ext e.symm_apply_apply,LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp,show e.toLinearMap.comp e.symm.toLinearMap =
      LinearMap.id from LinearMap.ext e.apply_symm_apply,LinearMap.toMatrix'_id]
set_option maxHeartbeats 800000 in
lemma single_matrix {M:Valid k A} (hm:IsIndecomposable k M.val) :
    letI:=Module.compHom (Vec M) (dAct M).toRingHom
    Serial.Single (Dist k A) (Vec M):=by
  letI:=Module.compHom (Vec M) (dAct M).toRingHom
  letI:=action_tower (dAct M)
  change Serial.Single (Dist k A) (Vec M)
  intro L P h
  let F:=L.projection P h
  let f:=F.restrictScalars k
  have hf:LinearMap.toMatrix' f ∈ arrows M M :=
    matrix_of_morphism (M:=M) (N:=M) f (fun a x => map_smul F a x)
  have hi:f.comp f = f:=by
    apply LinearMap.ext
    intro x
    exact Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h x)
  have he:LinearMap.toMatrix' f * LinearMap.toMatrix' f = LinearMap.toMatrix' f:=by
    rw [← LinearMap.toMatrix'_comp,hi]
  rcases indecomp_idem hm hf he with h0 | h1
  · have hzero:f = 0 :=
      LinearMap.toMatrix'.injective (h0.trans (map_zero _).symm)
    left
    apply eq_bot_iff.mpr
    intro x hx
    have hn:f x = x:=Submodule.projection_apply_of_mem_left h hx
    rw [hzero] at hn
    exact hn.symm
  · have hone:f = LinearMap.id :=
      LinearMap.toMatrix'.injective (h1.trans LinearMap.toMatrix'_id.symm)
    right
    apply eq_bot_iff.mpr
    intro x hx
    have hn:f x = 0:=Submodule.projection_apply_of_mem_right h hx
    rw [hone] at hn
    exact hn
def Realizes (M:Valid k A) (X:Type*) [AddCommGroup X] [Module k X]
    [Module (Dist k A) X]:Prop :=
  ∃ e:X ≃ₗ[k] Vec M,∀ (a:Dist k A) x,dAct M a (e x) = e (a • x)
variable [Module.Finite k A]
lemma realize_module (X:Type*) [AddCommGroup X] [Module k X] [Module (Dist k A) X]
    [IsScalarTower k (Dist k A) X] [Module.Finite k X] :
    ∃ M:Valid k A,Realizes M X:=by
  obtain ⟨M,e,he⟩:=dist_model (A:=A) (Algebra.lsmul k k X)
  exact ⟨M,e,he⟩
lemma models_iso {M N:Valid k A} [Module (Dist k A) V] [IsScalarTower k (Dist k A) V]
    (hn:Realizes N V)
    (he:letI:=Module.compHom (Vec M) (dAct M).toRingHom;
          Nonempty (V ≃ₗ[Dist k A] Vec M)):IsIsomorphic k M.val N.val:=by
  letI:=Module.compHom (Vec M) (dAct M).toRingHom
  letI:=action_tower (dAct M)
  obtain ⟨e⟩:=he
  obtain ⟨b,hb⟩:=hn
  apply matrix_equiv (M:=M) (N:=N) ((e.symm.restrictScalars k).trans b)
  intro a x
  change b (e.symm (a • x)) = dAct N a (b (e.symm x))
  rw [map_smul,hb]
def Separated (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]:Prop :=
  ∀ M:Valid k A,letI:=Module.compHom (Vec M) (dAct M).toRingHom;
                   Serial.Separates (Dist k A) (Vec M)
set_option maxHeartbeats 1000000 in
theorem finite_of_narrow (hr:Serial.Narrow (Dist k A)) (hc:Separated k A) :
    HasFiniteRepresentationType k A:=by
  classical
  letI:IsArtinianRing (Dist k A):=IsArtinianRing.of_finite k _
  letI:IsNoetherianRing (Dist k A):=IsNoetherianRing.of_finite k _
  obtain ⟨s,hp,hs⟩:=Serial.finite_parts (R:=Dist k A) (M:=Dist k A)
  letI hfin (U:s):Finite (Submodule (Dist k A) U.val) :=
    Serial.chain_finite (Serial.chain_summand hr
      (hp U.val U.property).1 (hp U.val U.property).2)
  let ι:=Σ U:s,Submodule (Dist k A) U.val
  letI:Fintype ι:=Fintype.ofFinite ι
  have h (i:ι):∃ M:Valid k A,Realizes M (i.1.val ⧸ i.2):=by
    letI:Module.Finite k i.1.val:=Module.Finite.of_injective
      (i.1.val.subtype.restrictScalars k) i.1.val.subtype_injective
    exact realize_module _
  choose m hm using h
  choose b hb hcov using fun i => summand_list (m i)
  refine ⟨Finset.univ.biUnion b,?_,?_⟩
  · intro X hx
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hx
    exact hb i X hi
  intro X hx
  let D:Valid k A:=⟨X,hx.1⟩
  letI:Nonempty (Ix D):=⟨⟨0,hx.2.1⟩⟩
  letI:=Module.compHom (Vec D) (dAct D).toRingHom
  letI:=action_tower (dAct D)
  letI:IsArtinian (Dist k A) (Vec D):=isArtinian_of_tower k inferInstance
  letI:IsNoetherian (Dist k A) (Vec D):=isNoetherian_of_tower k inferInstance
  obtain ⟨U,hu,K,he⟩:=Serial.all_quotients hr (hc D) (single_matrix (M:=D) hx) hp hs
  let i:ι:=⟨⟨U,hu⟩,K⟩
  have hi:=models_iso (M:=D) (hm i) he
  obtain ⟨N,hn,heq⟩:=hcov i D hx (retract_of_iso (M:=D) (N:=m i) hi)
  exact ⟨N,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hn⟩,heq⟩
end MatrixModules
section Shifts
open scoped TensorProduct
lemma dist_sum_at {ι:Type*} (t:Finset ι) (f:ι → Dist k A) (a:A) :
    (∑ i ∈ t,f i) a = ∑ i ∈ t,f i a:=by
  rw [WithConv.ofConv_sum,LinearMap.sum_apply]
lemma translate_entry (M:Valid k A) (i j:Ix M) (f g:Dist k A) :
    trIn (M.val.2 i j) (f * g) =
      ∑ l,trIn (M.val.2 i l) f * trIn (M.val.2 l j) g:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let d:=Coalgebra.Repr.arbitrary k b
  rw [trAp,dist_mul,Bialgebra.comul_mul,M.property.2,← d.eq,
    Finset.sum_mul,map_sum,dist_sum_at]
  apply Finset.sum_congr rfl
  intro l _
  rewrite [Finset.mul_sum,map_sum,d.convMul_apply]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.dualDistrib_apply,trAp]
lemma translate_identity (M:Valid k A) (i j:Ix M) :
    trIn (M.val.2 i j) (1:Dist k A) = if i = j then 1 else 0:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  rw [trAp,dist_one,Bialgebra.counit_mul,M.property.1]
  split_ifs
  · rw [one_mul,dist_one]
  · rewrite [zero_mul]
    rfl
lemma translate_add (a:A) (f g:Dist k A) :
    trIn a (f + g) = trIn a f + trIn a g:=by
  exact WithConv.ext (LinearMap.ext fun _ => rfl)
lemma translate_zero (a:A):trIn a (0:Dist k A) = 0 :=
  WithConv.ext (LinearMap.ext fun _ => rfl)
lemma translate_arg (a b:A) (f:Dist k A) :
    trIn a (trIn b f) = trIn (a * b) f:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro c
  rw [trAp,trAp,trAp,mul_assoc,mul_left_comm]
lemma translate_unit (f:Dist k A):trIn 1 f = f:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro c
  rw [trAp,one_mul]
lemma regular_entry {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    (M:Valid k A) (i j:Ix M) (f:Dist k A) (b:A) :
    ρ f (M.val.2 i j * b) =
      ∑ l,M.val.2 i l * ρ (trIn (M.val.2 l j) f) b:=by
  apply dist_ext (k:=k)
  intro g
  rw [hr f g _,map_sum]
  change trIn (M.val.2 i j) (g * f) b = _
  rw [translate_entry,dist_sum_at]
  apply Finset.sum_congr rfl
  intro l _
  exact (hr (trIn (M.val.2 l j) f) (trIn (M.val.2 i l) g) b).symm
def Shifted (M:Valid k A) (V:Type*):=Ix M → V
namespace Shifted
variable {V W Z:Type*} {M:Valid k A}
def pack (M:Valid k A) (x:Ix M → V):Shifted M V:=x
def row (x:Shifted M V):Ix M → V:=x
lemma ext {x y:Shifted M V} (h:∀ i,row x i = row y i):x = y:=funext h
lemma row_pack (x:Ix M → V) (i:Ix M):row (pack M x) i = x i:=rfl
variable [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
instance:AddCommGroup (Shifted M V):=inferInstanceAs (AddCommGroup (Ix M → V))
lemma row_zero (i:Ix M):row (0:Shifted M V) i = 0:=rfl
lemma row_add (x y:Shifted M V) (i:Ix M):row (x + y) i = row x i + row y i:=rfl
variable [Module (Dist k A) V] [Module (Dist k A) W] [Module (Dist k A) Z]
noncomputable def act (M:Valid k A) (a:Dist k A) (x:Shifted M V):Shifted M V :=
  pack M fun i => ∑ j,trIn (M.val.2 i j) a • row x j
lemma row_act (a:Dist k A) (x:Shifted M V) (i:Ix M) :
    row (act M a x) i = ∑ j,trIn (M.val.2 i j) a • row x j:=rfl
set_option maxHeartbeats 800000 in
noncomputable instance:Module (Dist k A) (Shifted M V) where
  smul:=act M
  one_smul:=by
    intro x
    apply ext
    intro i
    change row (act M 1 x) i = row x i
    rw [row_act,Finset.sum_eq_single i]
    · rw [translate_identity,if_pos rfl,one_smul]
    · intro j _ hij
      have hij':i ≠ j:=Ne.symm hij
      rw [translate_identity,if_neg hij']
      exact Module.zero_smul (R:=Dist k A) (M:=V) (row x j)
    · intro hi; simp at hi
  mul_smul:=by
    intro a b x
    apply ext
    intro i
    change row (act M (a * b) x) i = row (act M a (act M b x)) i
    simp only [row_act,translate_entry,Finset.sum_smul,Finset.smul_sum,mul_smul]
    rw [Finset.sum_comm]
  smul_zero:=by
    intro a
    apply ext
    intro i
    change row (act M a (0:Shifted M V)) i = row (0:Shifted M V) i
    simp [row_act,row_zero]
  smul_add:=by
    intro a x y
    apply ext
    intro i
    change row (act M a (x + y)) i = row (act M a x + act M a y) i
    simp only [row_act,row_add,smul_add,Finset.sum_add_distrib]
  add_smul:=by
    intro a b x
    apply ext
    intro i
    change row (act M (a + b) x) i = row (act M a x + act M b x) i
    simp only [row_act,row_add,translate_add,add_smul,Finset.sum_add_distrib]
  zero_smul:=by
    intro x
    apply ext
    intro i
    change row (act M 0 x) i = row (0:Shifted M V) i
    rw [row_act]
    simp only [translate_zero,row_zero]
    apply Finset.sum_eq_zero
    intro j _
    exact Module.zero_smul (R:=Dist k A) (M:=V) (row x j)
lemma row_smul (a:Dist k A) (x:Shifted M V) (i:Ix M) :
    row (a • x) i = ∑ j,trIn (M.val.2 i j) a • row x j:=rfl
noncomputable def map (M:Valid k A) (f:V →ₗ[Dist k A] W):Shifted M V →ₗ[Dist k A] Shifted M W where
  toFun x:=pack M fun i => f (row x i)
  map_add':=by
    intro x y
    apply ext
    intro i
    exact map_add f _ _
  map_smul':=by
    intro a x
    apply ext
    intro i
    change f (row (a • x) i) = row (a • pack M (fun j => f (row x j))) i
    simp only [row_smul,map_sum,map_smul,row_pack]
lemma lift_split (M:Valid k A) (i:V →ₗ[Dist k A] W) (r:W →ₗ[Dist k A] V)
    (h:∀ x,r (i x) = x) (x:Shifted M V):map M r (map M i x) = x :=
  ext fun j => h (row x j)
end Shifted
end Shifts
namespace Shifted
section Free
variable {ι:Type*} [Fintype ι]
def transVec (P:Matrix ι ι A) (x:ι → Dist k A) (i:ι):Dist k A :=
  ∑ j,trIn (P i j) (x j)
lemma transVec_at (P:Matrix ι ι A) (x:ι → Dist k A) (i:ι) (a:A) :
    transVec P x i a = ∑ j,x j (P i j * a) :=
  dist_sum_at _ _ _
lemma transVec_mul (P Q:Matrix ι ι A) (x:ι → Dist k A) :
    transVec P (transVec Q x) = transVec (P * Q) x:=by
  funext i
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  simp only [transVec_at,Matrix.mul_apply,Finset.sum_mul,map_sum,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_left_comm]
lemma transVec_one [DecidableEq ι] (x:ι → Dist k A):transVec 1 x = x:=by
  funext i
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  rw [transVec_at,Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq,one_mul]
  · intro j _ h
    rw [Matrix.one_apply_ne (Ne.symm h),zero_mul,map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim
set_option maxHeartbeats 800000 in
lemma free_equiv (M:Valid k A) :
    Nonempty ((Ix M → Dist k A) ≃ₗ[Dist k A] Shifted M (Dist k A)):=by
  let N:=M.val.2.map (HopfAlgebra.antipode k)
  exact ⟨{
    toFun:=fun x => pack M (transVec M.val.2 x)
    invFun:=fun x => transVec N (row x)
    left_inv:=by
      intro x
      change transVec N (transVec M.val.2 x) = x
      rw [transVec_mul,show N * M.val.2 = 1 from left_inverse M,transVec_one]
    right_inv:=by
      intro x
      change pack M (transVec M.val.2 (transVec N (row x))) = x
      rewrite [transVec_mul,show M.val.2 * N = 1 from right_inverse M,transVec_one]
      rfl
    map_add':=by
      intro x y
      apply ext
      intro i
      simp only [row_add,row_pack,transVec,Pi.add_apply,translate_add,Finset.sum_add_distrib]
    map_smul':=by
      intro a x
      apply ext
      intro i
      change transVec M.val.2 (a • x) i =
        ∑ j,trIn (M.val.2 i j) a * transVec M.val.2 x j
      simp only [transVec,Pi.smul_apply,smul_eq_mul,translate_entry,Finset.mul_sum]
      rw [Finset.sum_comm]
  }⟩
set_option maxHeartbeats 800000 in
lemma cofree_equiv (M:Valid k A) {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ) :
    letI:=Module.compHom A ρ.toRingHom
    Nonempty (Shifted M A ≃ₗ[Dist k A] (Ix M → A)):=by
  letI:=Module.compHom A ρ.toRingHom
  let N:=M.val.2.map (HopfAlgebra.antipode k)
  exact ⟨{
    toFun:=fun x => M.val.2.mulVec (row x)
    invFun:=fun x => pack M (N.mulVec x)
    left_inv:=by
      intro x
      change pack M (N.mulVec (M.val.2.mulVec (row x))) = x
      rewrite [Matrix.mulVec_mulVec,show N * M.val.2 = 1 from left_inverse M,Matrix.one_mulVec]
      rfl
    right_inv:=by
      intro x
      change M.val.2.mulVec (N.mulVec x) = x
      rw [Matrix.mulVec_mulVec,show M.val.2 * N = 1 from right_inverse M,Matrix.one_mulVec]
    map_add':=by
      intro x y
      exact Matrix.mulVec_add _ _ _
    map_smul':=by
      intro a x
      funext i
      change (∑ j,M.val.2 i j * row (a • x) j) =
        ρ a (∑ j,M.val.2 i j * row x j)
      rw [map_sum]
      simp only [row_smul,Finset.mul_sum,regular_entry hr M]
      rewrite [Finset.sum_comm]
      rfl
  }⟩
end Free
end Shifted
section ShiftSymmetry
namespace Shifted
variable {V W:Type*} [AddCommGroup V] [Module k V] [Module (Dist k A) V]
  [AddCommGroup W] [Module k W] [Module (Dist k A) W]
  {M N:Valid k A}
set_option maxHeartbeats 800000 in
lemma symmetry (hm:Realizes M W) (hn:Realizes N V) :
    Nonempty (Shifted M V ≃ₗ[Dist k A] Shifted N W):=by
  obtain ⟨a,ha⟩:=hm
  obtain ⟨b,hb⟩:=hn
  let F:Shifted M V → Shifted N W:=fun x =>
    pack N fun j => a.symm (fun i => b (row x i) j)
  let G:Shifted N W → Shifted M V:=fun y =>
    pack M fun i => b.symm (fun j => a (row y j) i)
  exact ⟨{
    toFun:=F
    invFun:=G
    left_inv:=by
      intro x
      apply ext
      intro i
      simp only [F,G,row_pack,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    right_inv:=by
      intro y
      apply ext
      intro j
      simp only [F,G,row_pack,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    map_add':=by
      intro x y
      apply ext
      intro j
      apply a.injective
      funext i
      simp only [F,row_pack,row_add,map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
    map_smul':=by
      intro f x
      change F (f • x) = f • F x
      apply ext
      intro j
      apply a.injective
      funext i
      simp only [F,row_pack,row_smul,LinearEquiv.apply_symm_apply,map_sum,Finset.sum_apply,
        ← ha,← hb,action_apply,trAp]
      rw [Finset.sum_comm]
      simp only [mul_comm]
  }⟩
end Shifted
lemma baer_power {R X:Type*} [Ring R] [AddCommGroup X] [Module R X]
    (hb:Module.Baer R X) (ι:Type*):Module.Baer R (ι → X):=by
  intro I g
  choose f hf using fun i:ι => hb I ((LinearMap.proj i).comp g)
  exact ⟨LinearMap.pi f,fun x hx => funext fun i => hf i x hx⟩
lemma separates_of_power {R X Y ι:Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e:X ≃ₗ[R] (ι → R)) (g:Y →ₗ[R] X)
    {y:Y} (hy:g y ≠ 0):∃ f:Y →ₗ[R] R,f y ≠ 0:=by
  by_contra! hn
  apply hy
  apply e.injective
  rw [map_zero]
  funext i
  exact hn ((LinearMap.proj i).comp (e.toLinearMap.comp g))
variable [Module.Finite k A]
set_option maxHeartbeats 800000 in
lemma cofree_baer {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ) :
    letI:=Module.compHom A ρ.toRingHom
    Module.Baer (Dist k A) A:=by
  letI:=Module.compHom A ρ.toRingHom
  letI:=action_tower ρ
  change Module.Baer (Dist k A) A
  intro I g
  let L:I.restrictScalars k →ₗ[k] k :=
    (Coalgebra.counit (R:=k)).comp (g.restrictScalars k)
  obtain ⟨φ,hφ⟩:=L.exists_extend
  obtain ⟨y,hy⟩:=dist_coefficient φ
  refine ⟨LinearMap.toSpanSingleton (Dist k A) A y,?_⟩
  intro x hx
  apply dist_ext (k:=k)
  intro f
  change f (ρ x y) = f (g ⟨x,hx⟩)
  rw [hr x f y,hy]
  have he:φ (f * x) = Coalgebra.counit (R:=k) (g (f • (⟨x,hx⟩:I))) :=
    DFunLike.congr_fun hφ (f • (⟨x,hx⟩:I))
  rw [he,map_smul g]
  exact regular_counit hr f _
lemma cofree_detects {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    (M:Valid k A) {x:Vec M} (hx:x ≠ 0) :
    letI:=Module.compHom A ρ.toRingHom
    letI:=Module.compHom (Vec M) (dAct M).toRingHom
    ∃ g:Vec M →ₗ[Dist k A] A,g x ≠ 0:=by
  letI:=Module.compHom A ρ.toRingHom
  letI:=Module.compHom (Vec M) (dAct M).toRingHom
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one k hx
  obtain ⟨u,hu,h⟩:=coinduced_map hr M φ
  have hn:u x ≠ 0:=by
    intro he
    have hi:=hu 1 x
    rw [he,map_zero,map_one,Module.End.one_apply,hφ] at hi
    exact zero_ne_one hi
  exact ⟨{ toFun:=u,map_add':=u.map_add,map_smul':=h },hn⟩
lemma has_index {M:Valid k A} {V:Type*} [AddCommGroup V] [Module k V]
    [Module (Dist k A) V] [Nontrivial V] (hm:Realizes M V):Nonempty (Ix M):=by
  obtain ⟨e,_⟩:=hm
  by_contra hn
  letI:=not_nonempty_iff.mp hn
  obtain ⟨x,hx⟩:=exists_ne (0:V)
  exact hx (e.injective (Subsingleton.elim _ _))
set_option maxHeartbeats 800000 in
theorem frobenius_properties (k:Type u) [Field k] (A:Type v) [CommRing A]
    [HopfAlgebra k A] [Module.Finite k A] :
    Module.Baer (Dist k A) (Dist k A) ∧ Separated k A:=by
  haveI:Nontrivial A:=⟨0,1,fun h => zero_ne_one (α:=k) (by
    have he:=congrArg (Coalgebra.counit (R:=k)) h
    rwa [map_zero,Bialgebra.counit_one] at he)⟩
  haveI:Nontrivial (Dist k A):=(augmentation k A).domain_nontrivial
  obtain ⟨ρ,hr⟩:=regular_exists k A
  letI:=Module.compHom A ρ.toRingHom
  letI:=action_tower ρ
  obtain ⟨M,hm⟩:=realize_module (k:=k) (A:=A) A
  obtain ⟨N,hn⟩:=realize_module (k:=k) (A:=A) (Dist k A)
  obtain ⟨i⟩:=has_index hm
  obtain ⟨j⟩:=has_index hn
  obtain ⟨e⟩:=Shifted.free_equiv M
  obtain ⟨b⟩:=Shifted.symmetry hm hn
  obtain ⟨c⟩:=Shifted.cofree_equiv N hr
  let d:=(e.trans b).trans c
  constructor
  · have hba:Module.Baer (Dist k A) (Ix M → Dist k A) :=
      Module.Baer.of_equiv d.symm (baer_power (cofree_baer hr) _)
    exact Serial.baer_of_split hba (LinearMap.pi (fun _ => LinearMap.id))
      (LinearMap.proj i) (fun _ => rfl)
  · intro D
    letI:=Module.compHom (Vec D) (dAct D).toRingHom
    change Serial.Separates (Dist k A) (Vec D)
    intro x hx
    obtain ⟨g,hg⟩:=cofree_detects hr D hx
    exact separates_of_power d.symm (LinearMap.pi (fun _ => g))
      (fun h => hg (congrFun h j))
end ShiftSymmetry
section Characters
open scoped TensorProduct
lemma eigenline [Module.Finite k A] {V:Type*} [AddCommGroup V] [Module k V]
    [Module (Dist k A) V] [IsScalarTower k (Dist k A) V] {z:V} (hz:z ≠ 0)
    (h:∀ f:Dist k A,∃ c:k,f • z = c • z) :
    ∃ a:A,IsGroupLikeElem k a ∧ ∀ f:Dist k A,f • z = f a • z:=by
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one k hz
  let ψ:=φ.comp ((LinearMap.toSpanSingleton (Dist k A) V z).restrictScalars k)
  obtain ⟨a,ha⟩:=dist_coefficient ψ
  have he (f:Dist k A):f a = φ (f • z):=ha f
  have heig (f:Dist k A):f • z = f a • z:=by
    obtain ⟨c,hc⟩:=h f
    rw [he,hc,map_smul,hφ,smul_eq_mul,mul_one]
  refine ⟨a,⟨?_,?_⟩,heig⟩
  · rw [← dist_one,he,one_smul,hφ]
  · apply dist_tensor_ext (k:=k)
    intro f g
    rw [← dist_mul,TensorProduct.dualDistrib_apply]
    change (f * g) a = f a * g a
    rw [he,mul_smul,heig g,smul_comm f,map_smul,← he,smul_eq_mul,mul_comm]
lemma group_inverse {a:A} (ha:IsGroupLikeElem k a) :
    a * HopfAlgebra.antipode k a = 1:=by
  have h:=HopfAlgebra.mul_antipode_lTensor_comul_apply (R:=k) a
  rwa [ha.comul_eq_tmul_self,LinearMap.lTensor_tmul,LinearMap.mul'_apply,
    ha.counit_eq_one,map_one] at h
lemma realize_cyclic {S:Type*} [AddCommGroup S] [Module k S]
    [Module (Dist k A) S] [IsSimpleModule (Dist k A) S] {M:Valid k A}
    (hm:Realizes M S) {x:Vec M} (hx:x ≠ 0) (y:Vec M) :
    ∃ f:Dist k A,dAct M f x = y:=by
  obtain ⟨e,he⟩:=hm
  obtain ⟨v,rfl⟩:=e.surjective x
  have hv:v ≠ 0:=fun h => hx (by rw [h,map_zero])
  obtain ⟨f,hf⟩:=IsSimpleModule.toSpanSingleton_surjective (Dist k A) hv (e.symm y)
  change f • v = e.symm y at hf
  exact ⟨f,by rw [he,hf,LinearEquiv.apply_symm_apply]⟩
end Characters
namespace Shifted
section Simple
variable {S V W:Type*} [AddCommGroup S] [Module k S] [Module (Dist k A) S]
  [AddCommGroup V] [Module k V] [Module (Dist k A) V] [IsScalarTower k (Dist k A) V]
  [AddCommGroup W] [Module (Dist k A) W] {M:Valid k A}
set_option maxHeartbeats 1200000 in
lemma simple_kernel [Module.Finite k A] [IsSimpleModule (Dist k A) S] (hm:Realizes M S)
    (g:V →ₗ[Dist k A] W) {z:V} (hz:z ≠ 0)
    (h:∀ v:V,g v = 0 ↔ ∃ c:k,c • z = v) :
    IsAtom (LinearMap.ker (map M g)):=by
  have hi (a:Dist k A):∃ c:k,a • z = c • z:=by
    have h0:=(h z).mpr ⟨1,one_smul _ _⟩
    obtain ⟨c,hc⟩:=(h (a • z)).mp (by rw [map_smul,h0,smul_zero])
    exact ⟨c,hc.symm⟩
  obtain ⟨a,ha,he⟩:=eigenline hz hi
  have hx {x:Shifted M V} (hx:x ∈ LinearMap.ker (map M g)) :
      ∃ b:Vec M,∀ i,row x i = b i • z:=by
    have hh (i:Ix M):g (row x i) = 0 :=
      congrArg (fun w => row w i) (LinearMap.mem_ker.mp hx)
    choose b hb using fun i => (h _).mp (hh i)
    exact ⟨b,fun i => (hb i).symm⟩
  constructor
  · intro hk
    haveI:=IsSimpleModule.nontrivial (Dist k A) S
    obtain ⟨i⟩:=has_index hm
    have hn:pack M (fun _ => z) ∈ LinearMap.ker (map M g):=by
      rw [LinearMap.mem_ker]
      exact ext fun _ => (h z).mpr ⟨1,one_smul _ _⟩
    rw [hk,Submodule.mem_bot] at hn
    exact hz (congrArg (fun x => row x i) hn)
  · intro L hL
    by_contra hn
    obtain ⟨x,hxl,hnx⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨b,hb⟩:=hx (hL.le hxl)
    have hnb:b ≠ 0:=by
      intro hb0
      apply hnx
      apply ext
      intro i
      rw [hb,hb0,Pi.zero_apply,zero_smul,row_zero]
    apply hL.not_ge
    intro y hy
    obtain ⟨c,hc⟩:=hx hy
    obtain ⟨f,hf⟩:=realize_cyclic hm hnb c
    let t:=trIn (HopfAlgebra.antipode k a) f
    have ht:t • x = y:=by
      apply ext
      intro i
      rw [row_smul,hc,← hf,action_apply,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hb,smul_comm,he,smul_smul,mul_comm]
      have hval:trIn (M.val.2 i j) t a = f (M.val.2 i j):=by
        change f (HopfAlgebra.antipode k a * (M.val.2 i j * a)) = _
        rw [mul_left_comm,mul_comm (HopfAlgebra.antipode k a),group_inverse ha,mul_one]
      rw [hval]
    exact ht ▸ L.smul_mem t hxl
set_option maxHeartbeats 1000000 in
lemma simple_cokernel (hm:Realizes M S) (q:V →ₗ[k] k)
    (hq:Function.Surjective q)
    (he:∀ (f:Dist k A) (v:V),q (f • v) = f 1 * q v)
    (g:W →ₗ[Dist k A] V) (hg:∀ v:V,v ∈ LinearMap.range g ↔ q v = 0) :
    ∃ w:Shifted M V →ₗ[Dist k A] S,Function.Surjective w ∧
      LinearMap.range (map M g) = LinearMap.ker w:=by
  obtain ⟨e,hm'⟩:=hm
  let v:Shifted M V → Vec M:=fun x i => q (row x i)
  have hv (a:Dist k A) (x:Shifted M V) :
      v (a • x) = dAct M a (v x):=by
    funext i
    simp only [v,row_smul,map_sum,he,trAp,mul_one,action_apply]
  let w:Shifted M V →ₗ[Dist k A] S :=
    { toFun:=fun x => e.symm (v x)
      map_add':=by
        intro x y
        have h:v (x + y) = v x + v y:=funext fun i => map_add q _ _
        rw [h,map_add]
      map_smul':=by
        intro a x
        change e.symm (v (a • x)) = a • e.symm (v x)
        apply e.injective
        rw [LinearEquiv.apply_symm_apply,← hm',LinearEquiv.apply_symm_apply,hv] }
  have hw (x:Shifted M V):w x = 0 ↔ ∀ i,q (row x i) = 0:=by
    change e.symm (v x) = 0 ↔ _
    rw [show e.symm (v x) = 0 ↔ v x = 0 from
      ⟨fun h => e.symm.injective (h.trans (map_zero e.symm).symm),fun h => by rw [h,map_zero]⟩]
    exact funext_iff
  refine ⟨w,?_,le_antisymm ?_ ?_⟩
  · intro y
    choose x hx using fun i => hq (e y i)
    refine ⟨pack M x,?_⟩
    change e.symm (v (pack M x)) = y
    rw [show v (pack M x) = e y from funext hx,LinearEquiv.symm_apply_apply]
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,hw]
    exact fun i => (hg _).mp (LinearMap.mem_range_self g (row x i))
  · intro x hx
    rw [LinearMap.mem_ker,hw] at hx
    have hh (i:Ix M):∃ y:W,g y = row x i:=(hg _).mpr (hx i)
    choose y hy using hh
    exact ⟨pack M y,ext hy⟩
end Simple
end Shifted
section UnitResolution
def UnitPresentation (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Prop :=
  ∃ P Q:Submodule (Dist k A) (Dist k A),IsComplemented P ∧ IsComplemented Q ∧
    ∃ (q:P →ₗ[k] k) (g:Q →ₗ[Dist k A] P),
      Function.Surjective q ∧ (∀ (f:Dist k A) v,q (f • v) = f 1 * q v) ∧
      (∀ v,v ∈ LinearMap.range g ↔ q v = 0) ∧
      ∃ z:Q,z ≠ 0 ∧ ∀ y,g y = 0 ↔ ∃ c:k,c • z = y
lemma Shifted.parts [Module.Finite k A] (hb:Module.Baer (Dist k A) (Dist k A))
    (M:Valid k A) {P:Submodule (Dist k A) (Dist k A)} (hp:IsComplemented P) :
    Module.Projective (Dist k A) (Shifted M P) ∧
    Module.Baer (Dist k A) (Shifted M P) ∧
    IsArtinian (Dist k A) (Shifted M P) ∧ IsNoetherian (Dist k A) (Shifted M P):=by
  letI:IsArtinianRing (Dist k A):=IsArtinianRing.of_finite k _
  letI:IsNoetherianRing (Dist k A):=IsNoetherianRing.of_finite k _
  letI:AddCommGroup P:=
    { @Submodule.addCommGroup (Dist k A) (Dist k A) _ _ _ P with
        toAddCommMonoid := P.addCommMonoid }
  obtain ⟨Q,h⟩:=hp
  obtain ⟨e⟩:=Shifted.free_equiv M
  let i:=Shifted.map M P.subtype
  let r:=Shifted.map M (P.projectionOnto Q h)
  have hi:∀ x,r (i x) = x :=
    Shifted.lift_split M _ _ (Submodule.projectionOnto_apply_left h)
  letI:=Module.Projective.of_equiv' e
  letI:=isArtinian_of_linearEquiv e
  letI:=isNoetherian_of_linearEquiv e
  have hinj:Function.Injective i:=Function.LeftInverse.injective (g:=r) hi
  exact ⟨Module.Projective.of_split i r (LinearMap.ext hi),
    Serial.baer_of_split (Module.Baer.of_equiv e (baer_power hb _)) i r hi,
    isArtinian_of_injective i hinj,isNoetherian_of_injective i hinj⟩
set_option maxHeartbeats 1000000 in
theorem finite_of_presentation [Module.Finite k A] (h:UnitPresentation k A) :
    HasFiniteRepresentationType k A:=by
  obtain ⟨hb,hc⟩:=frobenius_properties k A
  refine finite_of_narrow ?_ hc
  obtain ⟨P,Q,hp,hq,q,g,hs,he,hg,z,hz,hker⟩:=h
  letI:AddCommGroup P:=
    { @Submodule.addCommGroup (Dist k A) (Dist k A) _ _ _ P with
        toAddCommMonoid := P.addCommMonoid }
  letI:AddCommGroup Q:=
    { @Submodule.addCommGroup (Dist k A) (Dist k A) _ _ _ Q with
        toAddCommMonoid := Q.addCommMonoid }
  letI:IsArtinianRing (Dist k A):=IsArtinianRing.of_finite k _
  letI:IsNoetherianRing (Dist k A):=IsNoetherianRing.of_finite k _
  intro X hx hsingle K hk
  obtain ⟨Y,hy⟩:=hx
  letI:=Serial.projective_of_compl hy
  letI:IsSimpleModule (Dist k A) (X ⧸ K):=isSimpleModule_iff_isCoatom.mpr hk
  letI:Module.Finite k X:=Module.Finite.of_injective
    (X.subtype.restrictScalars k) X.subtype_injective
  obtain ⟨M,hm⟩:=realize_module (k:=k) (A:=A) (X ⧸ K)
  obtain ⟨w,hw,hex⟩:=Shifted.simple_cokernel hm q hs he g hg
  have hat:=Shifted.simple_kernel hm g hz hker
  haveI:=(Shifted.parts hb M hp).1
  have hQ:=Shifted.parts hb M hq
  haveI:=hQ.1
  haveI:=hQ.2.2.1
  haveI:=hQ.2.2.2
  have hthin:=Serial.thin_kernel hQ.2.1 w hw (Shifted.map M g) hex hat
    (Serial.thin_of_single hsingle) K.mkQ K.mkQ_surjective
  rwa [Submodule.ker_mkQ] at hthin
end UnitResolution
section PointedCover
def cocycle {V:Type*} [AddCommGroup V] [Module k V] [Module (Dist k A) V]
    (d:Dist k A →ₗ[k] V):Prop :=
  ∀ f g:Dist k A,d (f * g) = f • d g + g 1 • d f
def principalCocycle {V:Type*} [AddCommGroup V] [Module k V] [Module (Dist k A) V]
    (d:Dist k A →ₗ[k] V):Prop :=
  ∃ y:V,∀ f:Dist k A,d f = f 1 • y - f • y
def ScalarCocycles (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] :
    Prop :=
  ∀ (S:Type (max u v)) [AddCommGroup S] [Module k S] [Module (Dist k A) S]
    [IsScalarTower k (Dist k A) S] [Module.Finite k S] [IsSimpleModule (Dist k A) S]
    (d:Dist k A →ₗ[k] S),cocycle d → ¬ principalCocycle d → Module.finrank k S = 1
structure Cover (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A] where
  P:Submodule (Dist k A) (Dist k A)
  summand:IsComplemented P
  thin:Serial.Thin (Dist k A) P
  e:P
  unit:e.val 1 = 1
set_option maxHeartbeats 800000 in
lemma cover_exists (k:Type u) [Field k] (A:Type v) [CommRing A] [HopfAlgebra k A]
    [Module.Finite k A]:Nonempty (Cover k A):=by
  letI:IsArtinianRing (Dist k A):=IsArtinianRing.of_finite k _
  letI:IsNoetherianRing (Dist k A):=IsNoetherianRing.of_finite k _
  obtain ⟨s,hp,hs⟩:=Serial.finite_parts (R:=Dist k A) (M:=Dist k A)
  have h:∃ P ∈ s,∃ f:P,f.val 1 ≠ 0:=by
    by_contra! hn
    let I:=RingHom.ker (augmentation k A)
    have he:(I:Submodule (Dist k A) (Dist k A)) = ⊤:=by
      apply hs
      intro P hP f hf
      exact RingHom.mem_ker.mpr (hn P hP ⟨f,hf⟩)
    have hz:augmentation k A 1 = 0:=RingHom.mem_ker.mp (Submodule.eq_top_iff'.mp he 1)
    rw [map_one] at hz
    exact one_ne_zero hz
  obtain ⟨P,hP,f,hf⟩:=h
  obtain ⟨Q,hQ⟩:=(hp P hP).1
  letI:=Serial.projective_of_compl hQ
  exact ⟨⟨P,⟨Q,hQ⟩,Serial.thin_of_single (hp P hP).2,(f.val 1)⁻¹ • f,
    inv_mul_cancel₀ hf⟩⟩
namespace Cover
variable (p:Cover k A)
noncomputable instance (priority := 2000) PAddCommGroup (p:Cover k A):
    AddCommGroup p.P:=
  { @Submodule.addCommGroup (Dist k A) (Dist k A) _ _ _ p.P with
      toAddCommMonoid := p.P.addCommMonoid }
def q:p.P →ₗ[k] k where
  toFun v:=v.val 1
  map_add':=by intros; rfl
  map_smul':=by intros; rfl
lemma q_smul (f:Dist k A) (v:p.P):p.q (f • v) = f 1 * p.q v :=
  map_mul (augmentation k A) f v.val
lemma q_e:p.q p.e = 1:=p.unit
lemma q_onto:Function.Surjective p.q:=by
  intro c
  exact ⟨c • p.e,by rw [map_smul,p.q_e,smul_eq_mul,mul_one]⟩
def K:Submodule (Dist k A) p.P where
  carrier:={x | p.q x = 0}
  zero_mem':=map_zero _
  add_mem':=fun {x y} hx hy => by
    change p.q (x + y) = 0
    rw [map_add,show p.q x = 0 from hx,show p.q y = 0 from hy,add_zero]
  smul_mem':=fun f x hx => by
    change p.q (f • x) = 0
    rw [p.q_smul,show p.q x = 0 from hx,mul_zero]
noncomputable instance (priority := 2000) KAddCommGroup (p:Cover k A):
    AddCommGroup p.K:=
  { @Submodule.addCommGroup (Dist k A) p.P _ _ _ p.K with
      toAddCommMonoid := p.K.addCommMonoid }
lemma q_K (v:p.K):p.q v.val = 0:=v.property
lemma cover {x:p.P} (hx:p.q x = 1) (y:p.P):∃ f:Dist k A,f • x = y:=by
  have he:Submodule.span (Dist k A) {x} ⊔ p.K = ⊤:=by
    apply Submodule.eq_top_iff'.mpr
    intro v
    refine Submodule.mem_sup.mpr ⟨p.q v • x,
      Submodule.smul_of_tower_mem _ (p.q v) (Submodule.mem_span_singleton_self x),
      v - p.q v • x,?_,by abel⟩
    change p.q (v - p.q v • x) = 0
    rw [map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]
  have hn:p.K ≠ ⊤:=by
    intro h
    have hh:p.q x = 0:=Submodule.eq_top_iff'.mp h x
    exact one_ne_zero (hx.symm.trans hh)
  have h:=(p.thin _ _ he).resolve_right hn
  exact Submodule.mem_span_singleton.mp (Submodule.eq_top_iff'.mp h y)
set_option maxHeartbeats 800000 in
noncomputable def d:Dist k A →ₗ[k] p.K where
  toFun f:=⟨⟨distProduct f p.e.val - f 1 • p.e.val,
    p.P.sub_mem (p.P.smul_mem f p.e.property) (p.P.smul_of_tower_mem (f 1) p.e.property)⟩,by
    change p.q (f • p.e - f 1 • p.e) = 0
    rw [map_sub,p.q_smul,map_smul,smul_eq_mul,sub_self]⟩
  map_add':=by
    intro f g
    apply Subtype.ext
    change (f + g) • p.e - (f + g) 1 • p.e =
      (f • p.e - f 1 • p.e) + (g • p.e - g 1 • p.e)
    rw [dist_add_at,add_smul,add_smul]
    abel
  map_smul':=by
    intro c f
    apply Subtype.ext
    change (c • f) • p.e - (c • f) 1 • p.e = c • (f • p.e - f 1 • p.e)
    rw [dist_scale_at,smul_assoc,smul_sub,smul_smul]
lemma d_apply (f:Dist k A):(p.d f).val = f • p.e - f 1 • p.e:=rfl
lemma d_law:cocycle p.d:=by
  intro f g
  apply Subtype.ext
  change (p.d (f * g)).val = f • (p.d g).val + g 1 • (p.d f).val
  have he:(f * g) 1 = f 1 * g 1:=map_mul (augmentation k A) f g
  have hms:f • (g • p.e) = (f * g) • p.e := (mul_smul f g p.e).symm
  rw [p.d_apply,p.d_apply,p.d_apply,he,smul_sub,smul_sub,hms,smul_comm f (g 1),
    smul_smul (g 1) (f 1),mul_comm (g 1)]
  abel
lemma reaches (v w:p.K) :
    ∃ f:Dist k A,p.d f + f • v - f 1 • v = w:=by
  have hx:p.q (p.e + v.val) = 1:=by rw [map_add,p.q_e,p.q_K,add_zero]
  obtain ⟨f,hf⟩:=p.cover hx w.val
  have h0:f 1 = 0:=by
    have h:=congrArg p.q hf
    rwa [p.q_smul,hx,mul_one,p.q_K] at h
  refine ⟨f,Subtype.ext ?_⟩
  change (p.d f).val + f • v.val - f 1 • v.val = w.val
  rw [p.d_apply,h0,zero_smul,zero_smul,sub_zero,sub_zero,← smul_add,hf]
lemma quotient_law (U:Submodule (Dist k A) p.K) :
    cocycle ((U.mkQ.restrictScalars k).comp p.d):=by
  intro f g
  change U.mkQ (p.d (f * g)) = f • U.mkQ (p.d g) + g 1 • U.mkQ (p.d f)
  rw [p.d_law f g,map_add,map_smul,LinearMap.map_smul_of_tower]
lemma nonsplit {U:Submodule (Dist k A) p.K} (hu:U ≠ ⊤) :
    ¬ principalCocycle ((U.mkQ.restrictScalars k).comp p.d):=by
  rintro ⟨y,hy⟩
  obtain ⟨v,rfl⟩:=U.mkQ_surjective y
  apply hu
  apply Submodule.eq_top_iff'.mpr
  intro w
  obtain ⟨f,rfl⟩:=p.reaches v w
  rw [← U.ker_mkQ,LinearMap.mem_ker]
  have h:U.mkQ (p.d f) = f 1 • U.mkQ v - f • U.mkQ v:=hy f
  rw [map_sub,map_add,map_smul U.mkQ f,LinearMap.map_smul_of_tower,h]
  abel
end Cover
end PointedCover
namespace Cover
section Heads
variable {p:Cover k A} {U V:Submodule (Dist k A) p.K}
structure Head (p:Cover k A) (U:Submodule (Dist k A) p.K) where
  a:A
  x:A
  weight:IsGroupLikeElem k a
  skew:Skew k a x
  nonzero:¬ ∃ c:k,x = c • ((1:A) - a)
  φ:p.K →ₗ[k] k
  detects:∀ v,φ v = 0 ↔ v ∈ U
  action:∀ (f:Dist k A) v,φ (f • v) = f a * φ v
  pairing:∀ f:Dist k A,φ (p.d f) = f x
lemma cancel_principal (p:Cover k A) (a:A) (c:k) (φ:p.K →ₗ[k] k)
    (ha:∀ (f:Dist k A) v,φ (f • v) = f a * φ v)
    (hc:∀ f:Dist k A,φ (p.d f) = c * (f 1 - f a)) (v:p.K):φ v = 0:=by
  by_contra hn
  let y:=(c / φ v) • v
  have hy:φ y = c:=by
    rw [show y = (c / φ v) • v from rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
  obtain ⟨f,hf⟩:=p.reaches y v
  apply hn
  rw [← hf,map_sub,map_add,ha,hc,hy,map_smul,hy,smul_eq_mul]
  ring
lemma head_le (ho:OneExtension k A) (b:Head p U) (d:Head p V):U ≤ V:=by
  obtain ⟨he,c,e,hx⟩ :=
    ho _ _ _ _ b.weight d.weight b.skew d.skew b.nonzero d.nonzero
  let φ:=d.φ - c • b.φ
  have hφ (v:p.K):φ v = d.φ v - c * b.φ v:=rfl
  have ha (f:Dist k A) (v:p.K):φ (f • v) = f b.a * φ v:=by
    rw [hφ,hφ,b.action,d.action,← he]
    ring
  have hc (f:Dist k A):φ (p.d f) = e * (f 1 - f b.a):=by
    rw [hφ,b.pairing,d.pairing,hx,map_add,map_smul,map_smul,map_sub,
      smul_eq_mul,smul_eq_mul]
    ring
  intro v hv
  apply (d.detects v).mp
  have h:=p.cancel_principal b.a e φ ha hc v
  rwa [hφ,(b.detects v).mpr hv,mul_zero,sub_zero] at h
variable [Module.Finite k A]
set_option maxHeartbeats 900000 in
lemma head_exists (hs:ScalarCocycles k A) (hu:IsCoatom U):Nonempty (Head p U):=by
  letI:Module.Finite k p.P :=
    Module.Finite.of_injective (p.P.subtype.restrictScalars k) p.P.subtype_injective
  haveI:IsNoetherian k p.P:=isNoetherian_of_isNoetherianRing_of_finite k p.P
  letI:Module.Finite k p.K :=
    Module.Finite.of_injective (p.K.subtype.restrictScalars k) p.K.subtype_injective
  letI:IsSimpleModule (Dist k A) (p.K ⧸ U):=isSimpleModule_iff_isCoatom.mpr hu
  haveI:=IsSimpleModule.nontrivial (Dist k A) (p.K ⧸ U)
  have hdim:=hs _ ((U.mkQ.restrictScalars k).comp p.d) (p.quotient_law U) (p.nonsplit hu.1)
  obtain ⟨z,hz⟩:=exists_ne (0:p.K ⧸ U)
  have hsp:=(finrank_eq_one_iff_of_nonzero' z hz).mp hdim
  obtain ⟨a,ha,hact⟩:=eigenline (k:=k) (A:=A) hz (fun f => by
    obtain ⟨c,hc⟩:=hsp (f • z)
    exact ⟨c,hc.symm⟩)
  obtain ⟨ψ,hψ⟩:=Module.Projective.exists_dual_eq_one k hz
  have hrec (y:p.K ⧸ U):ψ y • z = y:=by
    obtain ⟨c,rfl⟩:=hsp y
    rw [map_smul,hψ,smul_eq_mul,mul_one]
  let φ:=ψ.comp (U.mkQ.restrictScalars k)
  have hr (v:p.K):φ v • z = U.mkQ v:=hrec _
  have det (v:p.K):φ v = 0 ↔ v ∈ U:=by
    rw [← U.ker_mkQ,LinearMap.mem_ker]
    constructor
    · intro h
      rw [← hr,h,zero_smul]
    · intro h
      change ψ (U.mkQ v) = 0
      rw [h,map_zero]
  have act (f:Dist k A) (v:p.K):φ (f • v) = f a * φ v:=by
    change ψ (U.mkQ (f • v)) = _
    rw [map_smul,← hr,smul_comm f,hact,map_smul,map_smul,hψ,smul_eq_mul,
      smul_eq_mul,mul_one,mul_comm]
  obtain ⟨x,hx⟩:=dist_coefficient (φ.comp p.d)
  have pair (f:Dist k A):φ (p.d f) = f x:=(hx f).symm
  have hsk:Skew k a x:=by
    apply dist_tensor_ext (k:=k)
    intro f g
    rw [← dist_mul,map_add,TensorProduct.dualDistrib_apply,TensorProduct.dualDistrib_apply]
    change (f * g) x = f x * g 1 + f a * g x
    rw [← pair,p.d_law f g,map_add,act,map_smul,pair,pair,smul_eq_mul,mul_comm (g 1),
      add_comm]
  refine ⟨⟨a,x,ha,hsk,?_,φ,det,act,pair⟩⟩
  rintro ⟨c,hc⟩
  apply hu.1
  apply Submodule.eq_top_iff'.mpr
  intro v
  apply (det v).mp
  refine p.cancel_principal a c φ act ?_ v
  intro f
  rw [pair,hc,map_smul,map_sub,smul_eq_mul]
lemma thin_K (p:Cover k A) (hs:ScalarCocycles k A) (ho:OneExtension k A) :
    Serial.Thin (Dist k A) p.K:=by
  letI:IsNoetherianRing (Dist k A):=IsNoetherianRing.of_finite k _
  intro L P h
  by_contra! hn
  obtain ⟨U,hu,hlu⟩:=(eq_top_or_exists_le_coatom L).resolve_left hn.1
  obtain ⟨V,hv,hpv⟩:=(eq_top_or_exists_le_coatom P).resolve_left hn.2
  obtain ⟨b⟩:=head_exists (p:=p) hs hu
  obtain ⟨d⟩:=head_exists (p:=p) hs hv
  apply hv.1
  exact top_unique (h ▸ sup_le (hlu.trans (head_le ho b d)) hpv)
end Heads
end Cover
section TwistedIdeals
def twistIdeal {a:A} (ha:IsGroupLikeElem k a)
    (P:Submodule (Dist k A) (Dist k A)):Submodule (Dist k A) (Dist k A) where
  carrier:={x | trIn a x ∈ P}
  zero_mem':=by
    change trIn a 0 ∈ P
    rw [translate_zero]
    exact P.zero_mem
  add_mem':=by
    intro x y hx hy
    change trIn a (x + y) ∈ P
    rw [translate_add]
    exact P.add_mem hx hy
  smul_mem':=by
    intro f x hx
    change trIn a (f * x) ∈ P
    rw [translate_group ha]
    exact P.smul_mem _ hx
lemma translation_bijective {a:A} (ha:IsGroupLikeElem k a) :
    Function.Bijective (trIn (k:=k) a):=by
  let b:=HopfAlgebra.antipode k a
  have hl:Function.LeftInverse (trIn (k:=k) b) (trIn a):=by
    intro x
    rw [translate_arg,mul_comm,show a * b = 1 from group_inverse ha,translate_unit]
  have hr:Function.RightInverse (trIn (k:=k) b) (trIn a):=by
    intro x
    rw [translate_arg,show a * b = 1 from group_inverse ha,translate_unit]
  exact ⟨hl.injective,hr.surjective⟩
lemma twist_dimension {a:A} (ha:IsGroupLikeElem k a)
    (P:Submodule (Dist k A) (Dist k A)) :
    Module.finrank k (twistIdeal ha P) = Module.finrank k P:=by
  let T:twistIdeal ha P →ₗ[k] P :=
    { toFun:=fun f => ⟨trIn a f.val,f.property⟩
      map_add':=fun f g => Subtype.ext (translate_add a f.val g.val)
      map_smul':=by
        intro c f
        apply Subtype.ext
        exact WithConv.ext (LinearMap.ext fun _ => rfl) }
  refine (LinearEquiv.ofBijective T ⟨?_,?_⟩).finrank_eq
  · intro f g h
    exact Subtype.ext ((translation_bijective ha).1 (congrArg Subtype.val h))
  · intro g
    obtain ⟨f,hf⟩:=(translation_bijective ha).2 g.val
    have h:trIn a f ∈ P:=by rw [hf]; exact g.property
    exact ⟨⟨f,h⟩,Subtype.ext hf⟩
lemma twist_complement {a:A} (ha:IsGroupLikeElem k a)
    {P:Submodule (Dist k A) (Dist k A)} (hp:IsComplemented P) :
    IsComplemented (twistIdeal ha P):=by
  obtain ⟨Q,hq⟩:=hp
  refine ⟨twistIdeal ha Q,?_,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    have h:trIn a x = 0:=Submodule.disjoint_def.mp hq.disjoint _ hx hy
    exact (translation_bijective ha).1 (h.trans (translate_zero a).symm)
  · apply codisjoint_iff.mpr
    apply Submodule.eq_top_iff'.mpr
    intro x
    have h:trIn a x ∈ P ⊔ Q:=by rw [hq.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
    obtain ⟨f,rfl⟩:=(translation_bijective ha).2 u
    obtain ⟨g,rfl⟩:=(translation_bijective ha).2 v
    exact Submodule.mem_sup.mpr
      ⟨f,hu,g,hv,(translation_bijective ha).1 ((translate_add _ _ _).trans he)⟩
namespace Cover
variable (p:Cover k A)
lemma twisted_element {a:A} (ha:IsGroupLikeElem k a) :
    ∃ f:twistIdeal ha p.P,f.val a = 1:=by
  obtain ⟨g,hg⟩:=(translation_bijective ha).2 p.e.val
  have hm:trIn a g ∈ p.P:=by rw [hg]; exact p.e.property
  refine ⟨⟨g,hm⟩,?_⟩
  change g a = 1
  calc
    _ = trIn a g 1:=by rw [trAp,mul_one]
    _ = 1:=by rw [hg,p.unit]
variable [Module.Finite k A]
lemma has_source (hs:ScalarCocycles k A) (ho:OneExtension k A) :
    ∃ Q:Submodule (Dist k A) (Dist k A),IsComplemented Q ∧
      Module.finrank k Q = Module.finrank k p.P ∧
        ∃ g:Q →ₗ[Dist k A] p.K,Function.Surjective g:=by
  letI:IsNoetherianRing (Dist k A):=IsNoetherianRing.of_finite k _
  rcases eq_top_or_exists_le_coatom (⊥:Submodule (Dist k A) p.K) with h | ⟨U,hu,_⟩
  · refine ⟨p.P,p.summand,rfl,0,?_⟩
    intro y
    have hy:y = 0:=Submodule.eq_top_iff'.mp h y
    exact ⟨0,hy.symm⟩
  obtain ⟨b⟩:=head_exists (p:=p) hs hu
  obtain ⟨y,_,hy⟩:=SetLike.exists_of_lt hu.lt_top
  let Q:=twistIdeal b.weight p.P
  let g:Q →ₗ[Dist k A] p.K :=
    (LinearMap.toSpanSingleton (Dist k A) p.K y).comp Q.subtype
  refine ⟨Q,twist_complement b.weight p.summand,twist_dimension b.weight p.P,g,?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨f,hf⟩:=p.twisted_element b.weight
  have he:g f ∈ U :=
    Serial.below_coatom (p.thin_K hs ho) hu hn (LinearMap.mem_range_self _ f)
  have h0:b.φ (f.val • y) = 0:=(b.detects _).mpr he
  rw [b.action,hf,one_mul] at h0
  exact hy ((b.detects _).mp h0)
set_option maxHeartbeats 10000000 in
lemma pres (p:Cover k A) (hs:ScalarCocycles k A) (ho:OneExtension k A) :
    UnitPresentation k A:=by
  obtain ⟨Q,hq,hdim,g,hg⟩:=p.has_source hs ho
  let f:=p.K.subtype.comp g
  have he:LinearMap.range f = p.K:=by
    rw [show f = p.K.subtype.comp g from rfl,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hg,Submodule.map_subtype_top]
  refine ⟨p.P,Q,p.summand,hq,p.q,f,p.q_onto,p.q_smul,
    fun v => by rewrite [he]; rfl,?_⟩
  letI:Module.Finite k p.P :=
    Module.Finite.of_injective (p.P.subtype.restrictScalars k) p.P.subtype_injective
  letI:Module.Finite k Q :=
    Module.Finite.of_injective (Q.subtype.restrictScalars k) Q.subtype_injective
  let F:=f.restrictScalars k
  letI:AddCommGroup ↥(LinearMap.ker F):=
    { @Submodule.addCommGroup k Q _ _ _ (LinearMap.ker F) with
        toAddCommMonoid := (LinearMap.ker F).addCommMonoid }
  have hr:LinearMap.range F = LinearMap.ker p.q:=by
    rewrite [show F = f.restrictScalars k from rfl,LinearMap.range_restrictScalars,he]
    rfl
  have hp:=LinearMap.finrank_range_add_finrank_ker (K:=k) (V:=p.P) (V₂:=k) p.q
  rw [LinearMap.range_eq_top.mpr p.q_onto,finrank_top,Module.finrank_self] at hp
  have hf:=LinearMap.finrank_range_add_finrank_ker (K:=k) (V:=Q) (V₂:=p.P) F
  rw [hr,hdim] at hf
  have h1:Module.finrank k (LinearMap.ker F) = 1:=by omega
  have hker:LinearMap.ker F ≠ ⊥:=by
    intro hb
    rw [hb,finrank_bot] at h1
    omega
  obtain ⟨z,hz,hn⟩:=(LinearMap.ker F).ne_bot_iff.mp hker
  refine ⟨z,hn,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨c,hc⟩:=(finrank_eq_one_iff_of_nonzero' (⟨z,hz⟩:LinearMap.ker F)
      (fun h => hn (by simpa using congrArg Subtype.val h))).mp h1 ⟨y,hy⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  · rintro ⟨c,rfl⟩
    exact (LinearMap.ker F).smul_mem c hz
end Cover
theorem finite_of_scalar_cocycles [Module.Finite k A] (hs:ScalarCocycles k A)
    (ho:OneExtension k A):HasFiniteRepresentationType k A:=by
  obtain ⟨p⟩:=cover_exists k A
  exact finite_of_presentation (p.pres hs ho)
end TwistedIdeals
namespace Geometry
abbrev Affine (K:Type*) [Field K] (d:ℕ):=MvPolynomial (Fin d) K
section Height
variable {K:Type*} [Field K] {d n h:ℕ}
set_option maxHeartbeats 1200000 in
lemma origin_height (K:Type*) [Field K] (d:ℕ) :
    (d:ℕ∞) ≤ (RingHom.ker (aeval (R:=K) (0:Fin d → K))).height:=by
  let t (m:ℕ):Fin d → Affine K d:=fun i => if i.val < m then 0 else X i
  let F (m:ℕ):=aeval (R:=K) (t m)
  let I (m:ℕ):=RingHom.ker (F m)
  have step (m:ℕ) (hm:m < d):I m < I (m + 1):=by
    have he:(F (m + 1)).comp (F m) = F (m + 1):=by
      apply MvPolynomial.algHom_ext
      intro i
      dsimp only [F,AlgHom.comp_apply]
      rw [aeval_X,aeval_X]
      by_cases hi:i.val < m
      · simp [t,hi,Nat.lt_succ_of_lt hi]
      · rw [show t m i = X i by simp [t,hi],aeval_X]
    apply lt_of_le_not_ge
    · intro a ha
      rw [RingHom.mem_ker] at ha ⊢
      exact (DFunLike.congr_fun he a).symm.trans (by
        rw [AlgHom.comp_apply,ha,map_zero])
    · intro hle
      let j:Fin d:=⟨m,hm⟩
      have hx:X j ∈ I (m + 1):=by
        change aeval (R:=K) (t (m + 1)) (X j) = 0
        simp [t,j]
      have h:=hle hx
      change aeval (R:=K) (t m) (X j) = 0 at h
      simpa [t,j] using h
  have lower (m:ℕ) (hm:m ≤ d):(m:ℕ∞) ≤ (I m).height:=by
    induction m with
    | zero => simp
    | succ m ih =>
      letI:(I m).IsPrime:=RingHom.ker_isPrime _
      letI:(I (m + 1)).IsPrime:=RingHom.ker_isPrime _
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hm)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (step m hm))
  refine (lower d le_rfl).trans (Ideal.height_mono ?_)
  let g:=aeval (R:=K) (0:Fin d → K)
  have he:g.comp (F d) = g:=by
    apply MvPolynomial.algHom_ext
    intro i
    simp [F,g,t,i.isLt]
  intro a ha
  change F d a = 0 at ha
  change g a = 0
  exact (DFunLike.congr_fun he a).symm.trans (by rw [AlgHom.comp_apply,ha,map_zero])
set_option maxHeartbeats 1000000 in
lemma fix_integral_fiber (S:Subalgebra K (Affine K d))
    (g:Affine K n →ₐ[K] S) (hg:g.IsIntegral)
    (P:Ideal (Affine K d)) [P.IsPrime]
    (hp:P ≤ RingHom.ker (aeval (R:=K) (0:Fin d → K)))
    (hs:∀ i:Fin n,(g (X i)).val -
      C (aeval (R:=K) (0:Fin d → K) (g (X i)).val) ∈ P) :
    ∀ s:S,s.val - C (aeval (R:=K) (0:Fin d → K) s.val) ∈ P:=by
  let e:=aeval (R:=K) (0:Fin d → K)
  let f:=(e.comp S.val).comp g
  let J:=P.comap S.val
  let L:=(RingHom.ker e).comap S.val
  haveI:J.IsPrime:=Ideal.comap_isPrime _ _
  haveI:L.IsPrime:=by
    letI:=RingHom.ker_isPrime e
    exact Ideal.comap_isPrime _ _
  have hsur:Function.Surjective f:=fun a => ⟨algebraMap K _ a,f.commutes a⟩
  have heq:(Ideal.Quotient.mkₐ K P).comp (S.val.comp g) =
      (Algebra.ofId K (Affine K d ⧸ P)).comp f:=by
    apply MvPolynomial.algHom_ext
    intro i
    exact Ideal.Quotient.eq.mpr (hs i)
  have hx:RingHom.ker f ≤ J.comap g.toRingHom:=by
    intro a ha
    rw [RingHom.mem_ker] at ha
    change (g a).val ∈ P
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh:=DFunLike.congr_fun heq a
    change (Ideal.Quotient.mkₐ K P) (g a).val = (Algebra.ofId K (Affine K d ⧸ P)) (f a) at hh
    rwa [ha,map_zero] at hh
  have hm:(J.comap g.toRingHom).IsMaximal:=by
    have hprime:(J.comap g.toRingHom).IsPrime:=Ideal.comap_isPrime _ _
    rw [← (RingHom.ker_isMaximal_of_surjective f hsur).eq_of_le hprime.ne_top hx]
    exact RingHom.ker_isMaximal_of_surjective f hsur
  have hj:=Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' g.toRingHom hg J hm
  have he:J = L:=hj.eq_of_le Ideal.IsPrime.ne_top' (fun _ h => hp h)
  intro s
  have h:s - algebraMap K S (e s.val) ∈ J:=by
    rw [he]
    change e (s.val - algebraMap K (Affine K d) (e s.val)) = 0
    rw [map_sub,e.commutes,Algebra.algebraMap_self_apply,sub_self]
  exact h
set_option maxHeartbeats 1200000 in
lemma dimension_bound [IsAlgClosed K] (S:Subalgebra K (Affine K d))
    (g:Affine K n →ₐ[K] S) (hg:g.IsIntegral)
    (F:Fin h → Affine K d) (hF:∀ i,aeval (R:=K) (0:Fin d → K) (F i) = 0)
    (hz:∀ x:Fin d → K,(∀ s:S,aeval (R:=K) x s.val =
        aeval (R:=K) (0:Fin d → K) s.val) →
      (∀ i,aeval (R:=K) x (F i) = 0) → x = 0):d ≤ n + h:=by
  classical
  let e:=aeval (R:=K) (0:Fin d → K)
  let I:=RingHom.ker e
  let G:Fin n → Affine K d:=fun i => (g (X i)).val - C (e (g (X i)).val)
  let s:=Finset.univ.image G ∪ Finset.univ.image F
  have hi:Ideal.span (s:Set (Affine K d)) ≤ I:=by
    apply Ideal.span_le.mpr
    intro p hp
    rcases Finset.mem_union.mp hp with hu | hu
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
      change e ((g (X i)).val - C (e (g (X i)).val)) = 0
      rw [map_sub,show ∀ a:K,e (C a) = a from fun a => e.commutes a,sub_self]
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
      exact RingHom.mem_ker.mpr (hF i)
  have hm:I ∈ (Ideal.span (s:Set (Affine K d))).minimalPrimes:=by
    refine ⟨⟨RingHom.ker_isPrime e,hi⟩,?_⟩
    intro P hP hp
    letI:=hP.1
    have hsub:∀ a ∈ s,a ∈ P:=fun a ha => hP.2 (Ideal.subset_span ha)
    have fixed:=fix_integral_fiber S g hg P hp fun i =>
      hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem G (Finset.mem_univ i)))
    have hloc (x:Fin d → K) (hx:x ∈ zeroLocus K P):x = 0:=by
      apply hz
      · intro t
        have he':=hx _ (fixed t)
        rwa [map_sub,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero] at he'
      · intro i
        exact hx _ (hsub _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem F (Finset.mem_univ i))))
    intro a ha
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
    intro x hx
    rw [hloc x hx]
    exact RingHom.mem_ker.mp ha
  have hle:(d:ℕ∞) ≤ s.card :=
    (origin_height K d).trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm)
  have hcard:s.card ≤ n + h:=by
    refine (Finset.card_union_le _ _).trans ?_
    simpa using Nat.add_le_add (Finset.card_image_le (f:=G) (s:=Finset.univ))
      (Finset.card_image_le (f:=F) (s:=Finset.univ))
  exact le_trans (by exact_mod_cast hle:d ≤ s.card) hcard
end Height
section Parameters
variable {K:Type*} [Field K] {d n h r:ℕ}
lemma dependent (f:Fin n → Affine K r) (hn:r < n) :
    ∃ p:Affine K n,p ≠ 0 ∧ aeval f p = 0:=by
  by_contra! hx
  have hi:AlgebraicIndependent K f:=by
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra h
    exact hx p h hp
  have hle:=hi.lift_cardinalMk_le_trdeg
  simp only [Affine,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin,
    Cardinal.lift_natCast] at hle
  exact hn.not_ge (by exact_mod_cast hle)
variable {ι J:Type*} [Fintype J]
set_option maxHeartbeats 1000000 in
lemma bound_normalization [Infinite K] (P:ι → Affine K d) (B:J → ι → Affine K r)
    (he:∀ x:Fin d → K,∃ (j:J) (y:Fin r → K),
      ∀ i,aeval (R:=K) x (P i) = aeval (R:=K) y (B j i))
    (g:Affine K n →ₐ[K] (aeval (R:=K) P).range) (hg:Function.Injective g) :
    n ≤ r:=by
  classical
  by_contra! hn
  let S:=(aeval (R:=K) P).range
  have hx (i:Fin n):∃ q:MvPolynomial ι K,aeval P q = (g (X i)).val :=
    (g (X i)).property
  choose q hq using hx
  let b (j:J) (i:Fin n):=aeval (R:=K) (B j) (q i)
  choose F hF hrel using fun j => dependent (b j) hn
  let H:=∏ j,F j
  have hne:H ≠ 0:=Finset.prod_ne_zero_iff.mpr fun j _ => hF j
  have hz:(g H).val = 0:=by
    apply MvPolynomial.funext
    intro x
    change aeval (R:=K) x (g H).val = aeval (R:=K) x 0
    obtain ⟨j,y,hy⟩:=he x
    let l:=(aeval (R:=K) x).comp (S.val.comp g)
    let t:=(aeval (R:=K) y).comp (aeval (R:=K) (b j))
    have hlt:l = t:=by
      apply MvPolynomial.algHom_ext
      intro i
      change aeval (R:=K) x (g (X i)).val = aeval (R:=K) y (aeval (b j) (X i))
      rw [← hq,aeval_X]
      unfold b
      rw [comp_aeval_apply,comp_aeval_apply]
      exact congrArg (fun z:ι → K => aeval (R:=K) z (q i)) (funext hy)
    rw [map_zero]
    change l (∏ j,F j) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hlt]
    change aeval (R:=K) y (aeval (b j) (F j)) = 0
    rw [hrel,map_zero]
  exact hne (hg ((show g H = 0 from Subtype.ext hz).trans (map_zero g).symm))
set_option maxHeartbeats 800000 in
lemma parameter_bound [IsAlgClosed K] [Finite ι]
    (P:ι → Affine K d) (B:J → ι → Affine K r)
    (he:∀ x:Fin d → K,∃ (j:J) (y:Fin r → K),
      ∀ i,aeval (R:=K) x (P i) = aeval (R:=K) y (B j i))
    (F:Fin h → Affine K d) (hF:∀ i,aeval (R:=K) (0:Fin d → K) (F i) = 0)
    (hz:∀ x:Fin d → K,(∀ i,aeval (R:=K) x (P i) =
        aeval (R:=K) (0:Fin d → K) (P i)) →
      (∀ i,aeval (R:=K) x (F i) = 0) → x = 0):d ≤ r + h:=by
  let S:=(aeval (R:=K) P).range
  letI:Algebra.FiniteType K S :=
    Algebra.FiniteType.of_surjective (aeval P).rangeRestrict (aeval P).rangeRestrict_surjective
  obtain ⟨n,g,hinj,hi⟩:=exists_integral_inj_algHom_of_fg K S
  have hle:=bound_normalization P B he g hinj
  refine (dimension_bound S g hi F hF ?_).trans (Nat.add_le_add_right hle h)
  intro x hx
  apply hz
  intro i
  have hm:P i ∈ S:=⟨X i,aeval_X _ _⟩
  exact hx ⟨_,hm⟩
end Parameters
section FrobeniusRows
variable {K ι V:Type*} [Field K] [AddCommGroup V] [Module K V] {p r N:ℕ}
abbrev Fixed (K:Type*) [Field K] (p:ℕ):={c:K // c ^ p = c}
lemma fixed_finite (K:Type*) [Field K] {p:ℕ} (hp:p.Prime) :
    Finite (Fixed K p):=by
  classical
  let P:=(Polynomial.X:Polynomial K) ^ p - Polynomial.X
  have hn:P ≠ 0:=by
    intro h
    have he:=congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X] at he
    exact hp.ne_one he
  have h:{c:K | c ^ p = c} ⊆ (P.roots.toFinset:Set K):=by
    intro c hc
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
    simp [P,show c ^ p = c from hc]
  exact Set.finite_coe_iff.mpr (P.roots.toFinset.finite_toSet.subset h)
variable [CharP K p] [Fact p.Prime]
lemma fixed_power (c:Fixed K p) (n:ℕ):c.val ^ p ^ n = c.val:=by
  induction n with
  | zero => rw [pow_zero,pow_one]
  | succ n ih => rw [pow_succ,pow_mul,ih,c.property]
lemma basis_relation [IsAlgClosed K] {κ:Type*} [Fintype κ]
    (v:ℕ → V) (hv:∀ a b:Module.Dual K V,(∀ n,a (v n) = b (v n)) → a = b)
    (w:ι → Module.Dual K V) (hw:∀ i n,w i (v (n + 1)) = w i (v n) ^ p)
    {a:κ → ι} (ha:LinearIndependent K (w ∘ a)) (c:κ → K) (i:ι)
    (hc:∑ j,c j • w (a j) = w i):∀ j,c j ^ p = c j:=by
  choose b hb using fun j => IsAlgClosed.exists_pow_nat_eq (c j) (Fact.out:p.Prime).pos
  have hb':∑ j,b j • w (a j) = w i:=by
    apply hv
    intro n
    have he:=DFunLike.congr_fun hc (v (n + 1))
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hw] at he
    apply frobenius_inj K p
    change ((∑ j,b j • w (a j)) (v n)) ^ p = w i (v n) ^ p
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,sum_pow_char p,
      mul_pow,hb,he]
  have heq:b = c:=by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mp ha
    rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
    exact hb'.trans hc.symm
  subst b
  exact hb
lemma padded {κ:Type*} [Fintype κ] (hκ:Fintype.card κ ≤ r) (c:ι → κ → Fixed K p)
    (x:κ → K) :
    ∃ (C:ι → Fin r → Fixed K p) (y:Fin r → K),
      ∀ i,(∑ l,(c i l).val * x l) = ∑ l,(C i l).val * y l:=by
  classical
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
    (show Fintype.card κ ≤ Fintype.card (Fin r) by rwa [Fintype.card_fin])
  let C:ι → Fin r → Fixed K p :=
    fun i => Function.extend e (c i) (fun _ => ⟨1,one_pow _⟩)
  let y:Fin r → K:=Function.extend e x 0
  refine ⟨C,y,fun i => ?_⟩
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    have hy:y j = 0:=Function.extend_apply' x (fun _ => (0:K)) j hj
    exact mul_eq_zero_of_right _ hy
  · intro j
    simp [C,y,e.injective.extend_apply]
set_option maxHeartbeats 800000 in
lemma row_parameters [IsAlgClosed K] [Finite ι] [Module.Finite K V]
    (hd:Module.finrank K V ≤ r) (v:ℕ → V)
    (hv:∀ a b:Module.Dual K V,(∀ n,a (v n) = b (v n)) → a = b)
    (w:ι → Module.Dual K V) (z:ι → K) (hw:∀ i n,w i (v n) = z i ^ p ^ (N + n)) :
    ∃ (C:ι → Fin r → Fixed K p) (y:Fin r → K),
      ∀ i,z i = ∑ j,(C i j).val * y j:=by
  classical
  obtain ⟨κ,a,hin,hspan,ha⟩:=exists_linearIndependent' K w
  letI:=Fintype.ofFinite ι
  letI:=Fintype.ofInjective a hin
  have hcard:Fintype.card κ ≤ r :=
    ha.fintype_card_le_finrank.trans (Subspace.dual_finrank_eq.le.trans hd)
  have hmem (i:ι):w i ∈ Submodule.span K (Set.range (w ∘ a)):=by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hmem i)
  have hpow (i:ι) (n:ℕ):w i (v (n + 1)) = w i (v n) ^ p:=by
    rw [hw,hw,← Nat.add_assoc,pow_succ,pow_mul]
  let b (i:ι) (j:κ):Fixed K p :=
    ⟨c i j,basis_relation v hv w hpow ha (c i) i (hc i) j⟩
  obtain ⟨C,y,hy⟩:=padded hcard b (z ∘ a)
  refine ⟨C,y,fun i => ?_⟩
  rw [← hy]
  apply iterateFrobenius_inj K p N
  have h:=DFunLike.congr_fun (hc i) (v 0)
  simp only [Function.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    hw,add_zero] at h
  rw [iterateFrobenius_def,iterateFrobenius_def,sum_pow_char_pow p N]
  simp only [mul_pow,fixed_power]
  exact h.symm
end FrobeniusRows
section PowerSpaces
variable {K B:Type*} [Field K] [Ring B] [Algebra K B] {p:ℕ}
def commuting (S:Submodule K B):Prop:=∀ x ∈ S,∀ y ∈ S,Commute x y
lemma commute_span {s:Set B} (hs:∀ x ∈ s,∀ y ∈ s,Commute x y) :
    commuting (Submodule.span K s):=by
  have aux (x:B) (hx:x ∈ s) (y:B) (hy:y ∈ Submodule.span K s):Commute x y:=by
    refine Submodule.span_induction (p:=fun z _ => Commute x z)
      (hs x hx) (Commute.zero_right x) ?_ ?_ hy
    · exact fun _ _ _ _ ha hb => ha.add_right hb
    · exact fun c _ _ ha => ha.smul_right c
  intro x hx y hy
  refine Submodule.span_induction (p:=fun z _ => Commute z y)
    (fun z hz => aux z hz y hy) (Commute.zero_left y) ?_ ?_ hx
  · exact fun _ _ _ _ ha hb => ha.add_left hb
  · exact fun c _ _ ha => ha.smul_left c
def sSpace (K:Type*) [Field K] (p:ℕ) {B:Type*} [Ring B] [Algebra K B]
    (x:B) (i:ℕ):Submodule K B :=
  Submodule.span K (Set.range fun j:ℕ => x ^ p ^ (i + j))
lemma series_mem (x:B) (i j:ℕ):x ^ p ^ (i + j) ∈ sSpace K p x i :=
  Submodule.subset_span (Set.mem_range_self j)
lemma series_first (x:B) (i:ℕ):x ^ p ^ i ∈ sSpace K p x i:=series_mem x i 0
lemma series_commuting (x:B) (i:ℕ):commuting (sSpace K p x i):=by
  apply commute_span
  rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
  exact ((Commute.refl x).pow_left _).pow_right _
lemma series_le {S:Submodule K B} (hs:∀ x ∈ S,x ^ p ∈ S) {x:B} (hx:x ∈ S)
    (i:ℕ):sSpace K p x i ≤ S:=by
  have hpow (n:ℕ):x ^ p ^ n ∈ S:=by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ,pow_mul]; exact hs _ ih
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact hpow _
lemma series_mono (x:B) {i l:ℕ} (hil:i ≤ l) :
    sSpace K p x l ≤ sSpace K p x i:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hil
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change x ^ p ^ (i + n + j) ∈ sSpace K p x i
  rw [Nat.add_assoc]
  exact series_mem _ _ _
variable [Fact p.Prime]
lemma series_nil {x:B} (hx:IsNilpotent x) (i:ℕ) {y:B}
    (hy:y ∈ sSpace K p x i):IsNilpotent y:=by
  refine Submodule.span_induction (p:=fun z _ => IsNilpotent z)
    ?_ (by exact ⟨1,pow_one _⟩) ?_ ?_ hy
  · rintro _ ⟨n,rfl⟩
    exact hx.pow_of_pos (pow_pos (Fact.out:p.Prime).pos _).ne'
  · exact fun a b ha hb h₁ h₂ => (series_commuting _ _ _ ha _ hb).isNilpotent_add h₁ h₂
  · exact fun c _ _ h => h.smul c
variable [CharP B p]
lemma series_kill {x:B} {i j:ℕ} (hx:x ^ p ^ (i + j) = 0)
    {y:B} (hy:y ∈ sSpace K p x i):y ^ p ^ j = 0:=by
  have hp:=(Fact.out:p.Prime).pos
  refine Submodule.span_induction (p:=fun z _ => z ^ p ^ j = 0)
    ?_ (zero_pow (pow_pos hp _).ne') ?_ ?_ hy
  · rintro _ ⟨n,rfl⟩
    rw [← pow_mul,← pow_add]
    exact pow_eq_zero_of_le (Nat.pow_le_pow_right hp (by omega)) hx
  · intro a b ha hb h₁ h₂
    rw [add_pow_char_pow_of_commute p j (series_commuting _ _ _ ha _ hb),h₁,h₂,add_zero]
  · intro c a _ h
    rw [smul_pow,h,smul_zero]
lemma series_strict {x:B} (hx:IsNilpotent x) {i:ℕ} (hi:x ^ p ^ i ≠ 0) :
    sSpace K p x (i + 1) < sSpace K p x i:=by
  apply lt_of_le_not_ge (series_mono x (Nat.le_succ i))
  intro hle
  have step (j:ℕ) (hj:x ^ p ^ (i + j) = 0):False:=by
    induction j with
    | zero => exact hi hj
    | succ j ih =>
      have he:x ^ p ^ (i + 1 + j) = 0:=by rwa [show i + 1 + j = i + (j + 1) by omega]
      have hz:=series_kill he (hle (series_first x i))
      rw [← pow_mul,← pow_add] at hz
      exact ih hz
  obtain ⟨n,hn⟩:=hx
  apply step n
  exact pow_eq_zero_of_le (by
    have h:n < p ^ n:=Nat.lt_pow_self (Fact.out:p.Prime).one_lt
    exact h.le.trans (Nat.pow_le_pow_right (Fact.out:p.Prime).pos (Nat.le_add_left _ _))) hn
lemma nil_height [Module.Finite K B] {x:B} (hx:IsNilpotent x) {h:ℕ}
    (hh:Module.finrank K (sSpace K p x 0) ≤ h):x ^ p ^ h = 0:=by
  by_contra hn
  have hp:=(Fact.out:p.Prime).pos
  have hl (i:ℕ) (hi:i ≤ h):i + Module.finrank K (sSpace K p x i) ≤ h:=by
    induction i with
    | zero => simpa using hh
    | succ i ih =>
      have hne:x ^ p ^ i ≠ 0 :=
        fun he => hn (pow_eq_zero_of_le (Nat.pow_le_pow_right hp (by omega)) he)
      have ht:=Submodule.finrank_lt_finrank_of_lt (series_strict (K:=K) hx hne)
      have:=ih (by omega)
      omega
  have h0:Module.finrank K (sSpace K p x h) = 0:=by have:=hl h le_rfl; omega
  have hb:=Submodule.finrank_eq_zero.mp h0
  have hm:x ^ p ^ h ∈ sSpace K p x h:=series_first _ _
  exact hn (by simpa [hb] using hm)
lemma series_root [IsAlgClosed K] {x:B} {i:ℕ} {y:B}
    (hy:y ∈ sSpace K p x i) :
    ∃ z ∈ sSpace K p x 0,z ^ p ^ i = y:=by
  have hp:=(Fact.out:p.Prime).pos
  refine Submodule.span_induction
    (p:=fun v _ => ∃ z ∈ sSpace K p x 0,z ^ p ^ i = v) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨n,rfl⟩
    refine ⟨x ^ p ^ n,?_,?_⟩
    · simpa using series_mem (K:=K) (p:=p) x 0 n
    · rw [← pow_mul,← pow_add,Nat.add_comm n]
  · exact ⟨0,Submodule.zero_mem _,zero_pow (pow_pos hp _).ne'⟩
  · rintro _ _ _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,Submodule.add_mem _ hu hv,
      add_pow_char_pow_of_commute p i (series_commuting _ _ _ hu _ hv)⟩
  · rintro c _ _ ⟨u,hu,rfl⟩
    obtain ⟨b,hb⟩:=IsAlgClosed.exists_pow_nat_eq c (pow_pos hp i)
    exact ⟨_,Submodule.smul_mem _ b hu,by rw [smul_pow,hb]⟩
end PowerSpaces
section Spectra
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {p r N:ℕ}
lemma nil_dimension {x:Matrix ι ι K} (hx:IsNilpotent x):x ^ Fintype.card ι = 0:=by
  have h:=sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx))
  have he:=Matrix.aeval_self_charpoly x
  rwa [h,map_pow,Polynomial.aeval_X] at he
lemma series_reduced [IsAlgClosed K] [CharP K p] [Fact p.Prime] [Nonempty ι]
    (x:Matrix ι ι K) {y:Matrix ι ι K}
    (hy:y ∈ sSpace K p x (Fintype.card ι)) (hn:IsNilpotent y):y = 0:=by
  obtain ⟨z,_,rfl⟩:=series_root hy
  exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out:p.Prime).one_lt).le
    (nil_dimension hn.of_pow)
lemma roots_table [IsAlgClosed K] (x:Matrix ι ι K) :
    ∃ z:ι → K,(∀ i,Module.End.HasEigenvalue x.toLin' (z i)) ∧
      x.charpoly = ∏ i,(Polynomial.X - Polynomial.C (z i)):=by
  classical
  have hs:=IsAlgClosed.splits x.charpoly
  let m:=x.charpoly.roots
  have hcard:Fintype.card ι = Fintype.card m:=by
    rw [Multiset.card_coe,← hs.natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim]
  let e:=Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i:K),?_,?_⟩
  · intro i
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin',
      ← Polynomial.mem_roots x.charpoly_monic.ne_zero]
    exact Multiset.coe_mem
  · let f:=fun a:K => Polynomial.X - Polynomial.C a
    calc
      x.charpoly = (m.map f).prod:=hs.eq_prod_roots_of_monic x.charpoly_monic
      _ = ∏ a:m,f (a:K):=by
        change (m.map f).prod = ((Finset.univ:Finset m).val.map fun a:m => f (a:K)).prod
        rw [Multiset.map_univ]
      _ = _:=(e.prod_comp (fun a:m => f (a:K))).symm
lemma eigen_form {x:Matrix ι ι K} {z:K} (hz:Module.End.HasEigenvalue x.toLin' z) :
    ∃ f:Module.Dual K (Matrix ι ι K),∀ n:ℕ,f (x ^ n) = z ^ n:=by
  obtain ⟨v,hv⟩:=hz.exists_hasEigenvector
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one K hv.2
  let f:Module.Dual K (Matrix ι ι K) :=
    { toFun:=fun y => φ (Matrix.toLin' y v)
      map_add':=by
        intro a b
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul':=by
        intro c a
        change φ (Matrix.toLin' (c • a) v) = c • φ (Matrix.toLin' a v)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  refine ⟨f,fun n => ?_⟩
  change φ (Matrix.toLin' (x ^ n) v) = z ^ n
  rw [Matrix.toLin'_pow,hv.pow_apply,map_smul,hφ,smul_eq_mul,mul_one]
set_option maxHeartbeats 800000 in
lemma spectrum_parameters [IsAlgClosed K] [CharP K p] [Fact p.Prime]
    (x:Matrix ι ι K) (hr:Module.finrank K (sSpace K p x N) ≤ r) :
    ∃ (c:ι → Fin r → Fixed K p) (y:Fin r → K),
      x.charpoly = ∏ i,(Polynomial.X - Polynomial.C (∑ j,(c i j).val * y j)):=by
  obtain ⟨z,hz,h⟩:=roots_table x
  choose f hf using fun i => eigen_form (hz i)
  let V:=sSpace K p x N
  let v:ℕ → V:=fun n => ⟨_,series_mem x N n⟩
  have hv (a b:Module.Dual K V) (hab:∀ n,a (v n) = b (v n)):a = b:=by
    apply LinearMap.ext
    rintro ⟨w,hw⟩
    refine Submodule.span_induction
      (p:=fun t ht => a ⟨t,ht⟩ = b ⟨t,ht⟩) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨n,rfl⟩
      exact hab n
    · exact (map_zero a).trans (map_zero b).symm
    · intro t u ht hu h₁ h₂
      change a (⟨t,ht⟩ + ⟨u,hu⟩) = b (⟨t,ht⟩ + ⟨u,hu⟩)
      rw [map_add,map_add,h₁,h₂]
    · intro c t ht h₁
      change a (c • ⟨t,ht⟩) = b (c • ⟨t,ht⟩)
      rw [map_smul,map_smul,h₁]
  let w:=fun i => (f i).comp V.subtype
  obtain ⟨c,y,hy⟩:=row_parameters (p:=p) (N:=N) hr v hv w z
    (fun i n => hf i _)
  exact ⟨c,y,h.trans (Finset.prod_congr rfl (fun i _ => by rw [hy]))⟩
end Spectra
section GenericMatrix
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι] {d p h r:ℕ}
lemma universal_matrix (G:Submodule K (Matrix ι ι K)) (b:Module.Basis (Fin d) K G) :
    ∃ Z:Matrix ι ι (Affine K d),∀ x:Fin d → K,
      Z.map (aeval (R:=K) x).toRingHom = (b.equivFun.symm x).val:=by
  refine ⟨Matrix.of fun i j => ∑ t,X t * C ((b t).val i j),fun x => ?_⟩
  ext i j
  simp only [Matrix.map_apply,Matrix.of_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply,
    Module.Basis.equivFun_symm_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
lemma universal_form (f:Module.Dual K (Matrix ι ι K)) (Z:Matrix ι ι (Affine K d)) :
    ∃ P:Affine K d,∀ x:Fin d → K,
      aeval (R:=K) x P = f (Z.map (aeval (R:=K) x).toRingHom):=by
  refine ⟨∑ i,∑ j,Z i j * C (f (Matrix.single i j 1)),fun x => ?_⟩
  let M:=Z.map (aeval (R:=K) x).toRingHom
  change _ = f M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum,map_mul,aeval_C,Algebra.algebraMap_self_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change M i j * f (Matrix.single i j 1) = f (Matrix.single i j (M i j))
  rw [← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
lemma eval_charpoly (Z:Matrix ι ι (Affine K d)) (x:Fin d → K) (n:ℕ) :
    aeval (R:=K) x (Z.charpoly.coeff n) =
      (Z.map (aeval (R:=K) x).toRingHom).charpoly.coeff n:=by
  rw [Matrix.charpoly_map]
  exact (Polynomial.coeff_map _ _).symm
lemma eval_model_poly (c:ι → Fin r → Fixed K p) (y:Fin r → K) (n:ℕ) :
    aeval (R:=K) y ((∏ i,(Polynomial.X -
      Polynomial.C (∑ l,C ((c i l).val) * X l):Polynomial (Affine K r))).coeff n) =
    (∏ i,(Polynomial.X - Polynomial.C (∑ l,(c i l).val * y l))).coeff n:=by
  let P:Polynomial (Affine K r):=∏ i,(Polynomial.X -
      Polynomial.C (∑ l,C ((c i l).val) * X l))
  let φ:=(aeval (R:=K) y).toRingHom
  change φ (P.coeff n) = _
  rw [← Polynomial.coeff_map]
  simp only [P,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_sum,Polynomial.map_mul,map_sum,map_mul,φ,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    aeval_C,Algebra.algebraMap_self_apply,aeval_X]
lemma nil_of_charpoly_coeff {x:Matrix ι ι K}
    (hx:∀ i:Fin (Fintype.card ι + 1),
      x.charpoly.coeff i.val = (0:Matrix ι ι K).charpoly.coeff i.val) :
    IsNilpotent x:=by
  have hc:x.charpoly = (0:Matrix ι ι K).charpoly:=by
    apply Polynomial.ext
    intro n
    by_cases h:n < Fintype.card ι + 1
    · exact hx ⟨n,h⟩
    · have high (M:Matrix ι ι K):M.charpoly.coeff n = 0:=by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Matrix.charpoly_natDegree_eq_dim]
        omega
      rw [high,high]
  refine ⟨Fintype.card ι,?_⟩
  have he:=Matrix.aeval_self_charpoly x
  rwa [hc,Matrix.charpoly_zero,map_pow,Polynomial.aeval_X] at he
variable [CharP K p] [Fact p.Prime] [Nonempty ι]
lemma nil_of_tests (G:Submodule K (Matrix ι ι K)) (hp:∀ x ∈ G,x ^ p ∈ G)
    (f:Module.Dual K (Matrix ι ι K)) (hf:∀ x ∈ G,x ^ p = 0 → f x = 0 → x = 0)
    {x:Matrix ι ι K} (hx:x ∈ G) (hn:x ^ p ^ h = 0)
    (hz:∀ i:Fin h,f (x ^ p ^ i.val) = 0):x = 0:=by
  induction h with
  | zero => simpa using hn
  | succ h ih =>
    rw [pow_succ,pow_mul] at hn
    exact ih (hf _ (series_le hp hx h (series_first _ _)) hn (hz (Fin.last h)))
      (fun i => hz i.castSucc)
set_option maxHeartbeats 800000 in
lemma generic_bound [IsAlgClosed K] (G:Submodule K (Matrix ι ι K))
    (hp:∀ x ∈ G,x ^ p ∈ G)
    (f:Module.Dual K (Matrix ι ι K)) (hf:∀ x ∈ G,x ^ p = 0 → f x = 0 → x = 0)
    (hr:∀ x ∈ G,Module.finrank K (sSpace K p x (Fintype.card ι)) ≤ r)
    (hh:∀ x ∈ G,IsNilpotent x → Module.finrank K (sSpace K p x 0) ≤ h) :
    Module.finrank K G ≤ r + h:=by
  classical
  let d:=Module.finrank K G
  let b:=Module.finBasis K G
  obtain ⟨Z,hZ⟩:=universal_matrix G b
  let P:=fun i:Fin (Fintype.card ι + 1) => Z.charpoly.coeff i.val
  letI:=fixed_finite K (Fact.out:p.Prime)
  let J:=ι → Fin r → Fixed K p
  letI:Fintype J:=Fintype.ofFinite J
  let B:=fun (c:J) (i:Fin (Fintype.card ι + 1)) =>
    (∏ t,(Polynomial.X -
      Polynomial.C (∑ l,C ((c t l).val) * X l):Polynomial (Affine K r))).coeff i.val
  choose F hF using fun i:Fin h => universal_form f (Z ^ p ^ i.val)
  have ev (x:Fin d → K) (i:Fin h) :
      aeval (R:=K) x (F i) = f ((b.equivFun.symm x).val ^ p ^ i.val):=by
    rw [hF,Matrix.map_pow,hZ]
  refine parameter_bound P B ?_ F ?_ ?_
  · intro x
    obtain ⟨c,y,hy⟩:=spectrum_parameters _ (hr _ (b.equivFun.symm x).property)
    refine ⟨c,y,fun i => ?_⟩
    dsimp only [P,B]
    rw [eval_charpoly,hZ,hy,eval_model_poly]
  · intro i
    rw [ev,map_zero,Submodule.coe_zero,zero_pow (pow_pos (Fact.out:p.Prime).pos _).ne',
      map_zero]
  · intro x hx hz
    have hn:IsNilpotent (b.equivFun.symm x).val:=by
      apply nil_of_charpoly_coeff
      intro i
      have he:=hx i
      dsimp only [P] at he
      rwa [eval_charpoly,eval_charpoly,hZ,hZ,map_zero,Submodule.coe_zero] at he
    have h0:=nil_height hn (hh _ (b.equivFun.symm x).property hn)
    apply b.equivFun.symm.injective
    rw [map_zero]
    exact Subtype.ext (nil_of_tests G hp f hf (b.equivFun.symm x).property h0
      (fun i => (ev x i).symm.trans (hz i)))
end GenericMatrix
section Decomposition
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι] {p:ℕ}
lemma largest_series (G:Submodule K (Matrix ι ι K)) (p i:ℕ)
    (q:Matrix ι ι K → Prop) (h0:q 0) :
    ∃ x ∈ G,q x ∧ ∀ y ∈ G,q y →
      Module.finrank K (sSpace K p y i) ≤ Module.finrank K (sSpace K p x i):=by
  let s:Set ℕ:={t | ∃ x ∈ G,q x ∧ Module.finrank K (sSpace K p x i) = t}
  have hs:s.Finite:=by
    apply (Set.finite_le_nat (Module.finrank K (Matrix ι ι K))).subset
    rintro _ ⟨x,_,_,rfl⟩
    exact Submodule.finrank_le _
  have hne:s.Nonempty:=⟨_,0,G.zero_mem,h0,rfl⟩
  obtain ⟨t,⟨x,hx,hq,rfl⟩,ht⟩:=Set.exists_max_image s id hs hne
  exact ⟨x,hx,hq,fun y hy hqy => ht _ ⟨y,hy,hqy,rfl⟩⟩
lemma decomposition [IsAlgClosed K] [CharP K p] [Fact p.Prime] [Nonempty ι]
    (G:Submodule K (Matrix ι ι K)) (hp:∀ x ∈ G,x ^ p ∈ G)
    (f:Module.Dual K (Matrix ι ι K)) (hf:∀ x ∈ G,x ^ p = 0 → f x = 0 → x = 0) :
    ∃ T U:Submodule K (Matrix ι ι K),commuting T ∧ commuting U ∧ T ⊔ U = G:=by
  obtain ⟨x,hx,_,hr⟩:=largest_series G p (Fintype.card ι) (fun _ => True) trivial
  obtain ⟨y,hy,hn,hh⟩:=largest_series G p 0 IsNilpotent ⟨1,pow_one _⟩
  let T:=sSpace K p x (Fintype.card ι)
  let U:=sSpace K p y 0
  have hb:Module.finrank K G ≤ Module.finrank K T + Module.finrank K U :=
    generic_bound G hp f hf (fun z hz => hr z hz trivial) hh
  have he:T ⊓ U = ⊥:=by
    apply eq_bot_iff.mpr
    intro z hz
    exact series_reduced x hz.1 (series_nil hn 0 hz.2)
  refine ⟨T,U,series_commuting _ _,series_commuting _ _,
    Submodule.eq_of_le_of_finrank_le (sup_le (series_le hp hx _) (series_le hp hy _)) ?_⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,he] at hb
  simpa using hb
end Decomposition
section Commutators
variable {K B:Type*} [Field K] [Ring B] [Algebra K B]
def br (x y:B):=x * y - y * x
lemma br_zero {x y:B}:br x y = 0 ↔ Commute x y:=sub_eq_zero
lemma br_add_left (x y z:B):br (x + y) z = br x z + br y z:=by
  unfold br
  noncomm_ring
lemma br_add_right (x y z:B):br x (y + z) = br x y + br x z:=by
  unfold br
  noncomm_ring
lemma br_jacobi (x y z:B):br x (br y z) = br (br x y) z + br y (br x z):=by
  unfold br
  noncomm_ring
lemma br_swap {x y z:B} (h:Commute x z):br (br x y) z = br (br z y) x:=by
  have he:br (br x y) z - br (br z y) x = br (br x z) y:=by
    unfold br
    noncomm_ring
  exact sub_eq_zero.mp (he.trans (by rw [br_zero.mpr h]; simp [br]))
lemma br_right {x y z:B} (h:Commute y z):br (br x y) z = br (br x z) y:=by
  have he:br (br x y) z - br (br x z) y = br x (br y z):=by
    unfold br
    noncomm_ring
  exact sub_eq_zero.mp (he.trans (by rw [br_zero.mpr h]; simp [br]))
lemma br_left {x y z:B} (h:Commute x y):br x (br y z) = br y (br x z):=by
  rw [br_jacobi,br_zero.mpr h]
  simp [br]
lemma two_terms {T U:Submodule K B} (ht:commuting T) (hu:commuting U)
    {a b c d:B} (ha:a ∈ T) (hb:b ∈ U) (hc:c ∈ T) (hd:d ∈ U)
    (hcb:br c b ∈ T ⊔ U) (had:br a d ∈ T ⊔ U) :
    Commute (br a b) (br c d):=by
  obtain ⟨m,hm,n,hn,he⟩:=Submodule.mem_sup.mp hcb
  obtain ⟨l,hl,o,ho,hf⟩:=Submodule.mem_sup.mp had
  have hnd:br n (br a d) = br (br n a) d:=by
    rw [br_jacobi,br_zero.mpr (hu n hn d hd)]
    simp [br]
  apply br_zero.mp
  rw [br_jacobi,br_swap (ht a ha c hc),br_right (hu b hb d hd),← he,← hf,
    br_add_left,br_zero.mpr (ht m hm a ha),zero_add,br_add_left l o,
    br_zero.mpr (hu o ho b hb),add_zero,← hnd]
  rw [br_left (ht c hc l hl),← he,← hf,br_add_right,br_add_right,
    br_zero.mpr (hu n hn o ho),br_zero.mpr (ht l hl m hm)]
  unfold br
  abel
lemma split_br {T U:Submodule K B} (ht:commuting T) (hu:commuting U)
    {a b c d:B} (ha:a ∈ T) (hb:b ∈ U) (hc:c ∈ T) (hd:d ∈ U) :
    br (a + b) (c + d) = br a d - br c b:=by
  rw [br_add_left,br_add_right,br_add_right,br_zero.mpr (ht a ha c hc),
    br_zero.mpr (hu b hb d hd)]
  unfold br
  abel
lemma derived_commuting {T U:Submodule K B} (ht:commuting T) (hu:commuting U)
    (h:∀ x ∈ T ⊔ U,∀ y ∈ T ⊔ U,br x y ∈ T ⊔ U) :
    ∀ x ∈ T ⊔ U,∀ y ∈ T ⊔ U,∀ z ∈ T ⊔ U,∀ w ∈ T ⊔ U,
      Commute (br x y) (br z w):=by
  have aux {a b c d:B} (ha:a ∈ T) (hb:b ∈ U) (hc:c ∈ T) (hd:d ∈ U) :
      Commute (br a b) (br c d) :=
    two_terms ht hu ha hb hc hd (h c (Submodule.mem_sup_left hc) b (Submodule.mem_sup_right hb))
      (h a (Submodule.mem_sup_left ha) d (Submodule.mem_sup_right hd))
  intro x hx y hy z hz w hw
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩:=Submodule.mem_sup.mp hy
  obtain ⟨i,hi,j,hj,rfl⟩:=Submodule.mem_sup.mp hz
  obtain ⟨l,hl,m,hm,rfl⟩:=Submodule.mem_sup.mp hw
  rw [split_br ht hu ha hb hc hd,split_br ht hu hi hj hl hm]
  exact ((aux ha hd hi hm).sub_right (aux ha hd hl hj)).sub_left
    ((aux hc hb hi hm).sub_right (aux hc hb hl hj))
lemma metabelian {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [IsAlgClosed K]
    {p:ℕ} [CharP K p] [Fact p.Prime] (G:Submodule K (Matrix ι ι K))
    (hp:∀ x ∈ G,x ^ p ∈ G) (hc:∀ x ∈ G,∀ y ∈ G,br x y ∈ G)
    (f:Module.Dual K (Matrix ι ι K)) (hf:∀ x ∈ G,x ^ p = 0 → f x = 0 → x = 0) :
    ∀ x ∈ G,∀ y ∈ G,∀ z ∈ G,∀ w ∈ G,Commute (br x y) (br z w):=by
  obtain ⟨T,U,ht,hu,he⟩:=decomposition G hp f hf
  subst G
  exact derived_commuting ht hu hc
end Commutators
end Geometry
section RelativeProducts
namespace Probe
variable {d:Probe k A} {D M N Y:Valid k A}
lemma part_model [Module.Finite k A] (d:Probe k A) (N:Valid k A) :
    ∃ (Y:Valid k A) (e:d.part N ≃ₗ[k] Vec Y),
      d.Supported (dAct Y) ∧ ∀ (f:Dist k A) (x:Vec Y),
        (e.symm (dAct Y f x)).val = dAct N f (e.symm x).val:=by
  obtain ⟨σ,hσ⟩:=restrict_action (dAct N) (d.part N) (fun f _ hx => part_stable f hx)
  obtain ⟨Y,e,he⟩:=dist_model σ
  refine ⟨Y,e,?_,?_⟩
  · intro f hf
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩:=e.surjective x
    have hz:σ f w = 0:=Subtype.ext ((hσ f w).trans (w.property f hf))
    rw [action_matrix,he,hz,map_zero,LinearMap.zero_apply]
  · intro f x
    obtain ⟨w,rfl⟩:=e.surjective x
    rw [action_matrix Y,he,e.symm_apply_apply,e.symm_apply_apply,hσ]
def assemble (M N:Valid k A) {V:Type*} [AddCommGroup V] [Module k V]
    (L:Ix M → V →ₗ[k] Vec N):V →ₗ[k] Vec (times M N) where
  toFun v i:=L ((tIdx M N).symm i).1 v ((tIdx M N).symm i).2
  map_add':=by
    intro v w
    funext i
    simp only [map_add,Pi.add_apply]
  map_smul':=by
    intro c v
    funext i
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
lemma row_assemble {V:Type*} [AddCommGroup V] [Module k V]
    (L:Ix M → V →ₗ[k] Vec N) (x:V) (i:Ix M) :
    rowSlice M N i (assemble M N L x) = L i x:=by
  funext a
  simp only [rowSlice_apply,assemble,LinearMap.coe_mk,AddHom.coe_mk,
    Equiv.symm_apply_apply]
lemma row_ext {v w:Vec (times M N)}
    (h:∀ i,rowSlice M N i v = rowSlice M N i w):v = w:=by
  apply sub_eq_zero.mp
  apply slice_zero (M:=M) (N:=N)
  intro i
  rw [map_sub,h,sub_self]
lemma row_embed (M:Valid k A) (u:Vec Y →ₗ[k] Vec N) (hu:Function.Injective u)
    (he:∀ (f:Dist k A) x,u (dAct Y f x) = dAct N f (u x)) :
    ∃ Q:Rect (times M Y) (times M N),Q ∈ arrows (times M Y) (times M N) ∧
      Function.Injective (Matrix.toLin' Q) ∧ ∀ x i,
        rowSlice M N i (Matrix.toLin' Q x) = u (rowSlice M Y i x):=by
  let L:=assemble M N (fun i => u.comp (rowSlice M Y i))
  have hL (v:Vec (times M Y)) (i:Ix M) :
      rowSlice M N i (L v) = u (rowSlice M Y i v):=row_assemble _ _ _
  refine ⟨LinearMap.toMatrix' L,
    matrix_of_morphism (M:=times M Y) (N:=times M N) L ?_,?_,?_⟩
  · intro f x
    apply row_ext (M:=M) (N:=N)
    intro i
    simp only [hL,action_slice,map_sum,he]
  · rw [Matrix.toLin'_toMatrix']
    intro x y h
    exact row_ext (M:=M) (N:=Y) fun i => hu ((hL x i).symm.trans
      ((congrArg (rowSlice M N i) h).trans (hL y i)))
  · rw [Matrix.toLin'_toMatrix']
    exact hL
lemma cancel_inclusion {D T R:Valid k A} {Q:Rect T R} {P:Rect D T}
    (hq:Q ∈ arrows T R) (hi:Function.Injective (Matrix.toLin' Q))
    (hp:Q * P ∈ arrows D R):P ∈ arrows D T:=by
  apply action_arrow.mpr
  intro f x
  apply hi
  rw [← Matrix.toLin'_mul_apply,action_arrow.mp hp,action_arrow.mp hq,
    Matrix.toLin'_mul_apply]
set_option maxHeartbeats 800000 in
lemma restrict_product [Module.Finite k A] (hd:d.Supported (dAct D))
    (hm:d.Supported (dAct M)) {U:Rect D (times M N)}
    (hu:U ∈ arrows D (times M N)) :
    ∃ Y:Valid k A,d.Supported (dAct Y) ∧
      ∃ (P:Rect D (times M Y)) (Q:Rect (times M Y) (times M N)),
        P ∈ arrows D (times M Y) ∧ Q ∈ arrows (times M Y) (times M N) ∧ Q * P = U:=by
  obtain ⟨Y,e,hy,he⟩:=part_model d N
  let u:=(d.part N).subtype.comp e.symm.toLinearMap
  have hi:Function.Injective u:=Subtype.val_injective.comp e.symm.injective
  obtain ⟨Q,hq,hqi,hQ⟩:=row_embed (N:=N) (Y:=Y) M u hi he
  have hv (i:Ix M) (x:Vec D) :
      rowSlice M N i (Matrix.toLin' U x) ∈ d.part N :=
    (part_tensor hm).mp (part_arrow hu (whole hd x)) i
  let L:=fun i => e.toLinearMap.comp
    (((rowSlice M N i).comp (Matrix.toLin' U)).codRestrict (d.part N) (hv i))
  let P:=LinearMap.toMatrix' (assemble M Y L)
  have heq:Q * P = U:=by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    dsimp only [P]
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_toMatrix']
    apply row_ext (M:=M) (N:=N)
    intro i
    rw [hQ,row_assemble]
    change (e.symm (e ⟨_,hv i x⟩)).val = _
    rw [e.symm_apply_apply]
  exact ⟨Y,hy,P,Q,cancel_inclusion hq hqi (by rw [heq]; exact hu),hq,heq⟩
def products (d:Probe k A) {ι:Type*} (x:ι → Valid k A) (s:Finset ι) :
    Set (Valid k A):={T | ∃ i ∈ s,∃ Y,d.Supported (dAct Y) ∧ times (x i) Y = T}
lemma finite_products [Module.Finite k A] {ι:Type*}
    (hft:TensorFinite k A) (x:ι → Valid k A)
    (hx:∀ i,d.Supported (dAct (x i))) :
    ∃ t:Finset ι,∀ i,(1:Rect (x i) (x i)) ∈ thru (d.products x t) (x i) (x i):=by
  obtain ⟨t,ht⟩:=hft.retracts x
  refine ⟨t,fun i => ?_⟩
  suffices h:thru (mults x t) (x i) (x i) ≤
      thru (d.products x t) (x i) (x i) from h (ht i)
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨j,hj,N,rfl⟩,U,V,hu,hv,rfl⟩
  obtain ⟨Y,hy,P,Q,hp,hq,he⟩:=restrict_product (hx i) (hx j) hu
  exact Submodule.subset_span ⟨_,⟨j,hj,Y,hy,rfl⟩,P,V * Q,hp,aComp hv hq,
    by rw [Matrix.mul_assoc,he]⟩
end Probe
end RelativeProducts
section RelativeDirections
open scoped Kronecker
variable {K:Type*} [Field K] [Algebra k K]
def Tangent (C:Subalgebra k A) (f:A →ₗ[k] K):Prop :=
  ∀ a ∈ C,∀ b ∈ C,f (a * b) =
    f a * algebraMap k K (Coalgebra.counit (R:=k) b) +
    algebraMap k K (Coalgebra.counit (R:=k) a) * f b
lemma Tangent.one {C:Subalgebra k A} {f:A →ₗ[k] K} (hf:Tangent C f) :
    f 1 = 0:=by
  have h:=hf 1 C.one_mem 1 C.one_mem
  rw [one_mul,Bialgebra.counit_one,map_one (algebraMap k K),mul_one,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
set_option maxHeartbeats 800000 in
lemma relative_slice {d:Probe k A} {f:A →ₗ[k] K} (hf:Tangent d.coords f)
    {M N:Valid k A} (hm:d.Supported (dAct M)) (hn:d.Supported (dAct N))
    (hs:HasSlice f M):HasSlice f (times M N):=by
  obtain ⟨H,hh⟩:=hs
  let I:Matrix (Ix N) (Ix N) K:=1
  let J:Matrix (Ix M) (Ix M) K:=1
  let F:=op f M ⊗ₖ I + J ⊗ₖ op f N
  let D:=H ⊗ₖ I
  let e:=(tIdx M N).symm
  have he:op f (times M N) = F.submatrix e e:=by
    ext i j
    obtain ⟨⟨a,b⟩,rfl⟩:=(tIdx M N).surjective i
    obtain ⟨⟨c,l⟩,rfl⟩:=(tIdx M N).surjective j
    have hab:=hf _ (Probe.supported_entries hm a c) _ (Probe.supported_entries hn b l)
    simp only [op,times,Matrix.map_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Matrix.kronecker_apply,tIdx,F,I,J,e,Matrix.add_apply,Matrix.one_apply,
      apply_ite (algebraMap k K),M.property.1,N.property.1,map_one,map_zero] at hab ⊢
    exact hab
  have h:F * D = D * F + 1:=by
    dsimp only [F,D,I,J]
    rw [Matrix.add_mul,Matrix.mul_add]
    simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      hh,Matrix.add_kronecker,Matrix.one_kronecker_one]
    exact add_right_comm _ _ _
  refine ⟨D.submatrix e e,?_⟩
  rw [he,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h,Matrix.submatrix_add,
    Pi.add_apply,Pi.add_apply,Matrix.submatrix_one_equiv]
lemma relative_directions [Module.Finite k A] {d:Probe k A} {ι:Type*}
    (hft:TensorFinite k A)
    (f:ι → A →ₗ[k] K) (hf:∀ i,Tangent d.coords (f i))
    (x:ι → Valid k A) (hx:∀ i,d.Supported (dAct (x i)))
    (hd:∀ i,¬ Passes ∅ (f i) 1 (x i)) :
    ∃ t:Finset ι,∀ i,∃ j ∈ t,¬ HasSlice (f i) (x j):=by
  obtain ⟨t,ht⟩:=Probe.finite_products hft x hx
  refine ⟨t,fun i => ?_⟩
  by_contra! he
  apply hd i
  refine through_transfer (killed_preserved _) (image_preserved _ _ _) (ht i) ?_
  rintro _ ⟨j,hj,Y,hy,rfl⟩
  exact slice_passes (relative_slice (hf i) (hx j) hy (he j hj))
end RelativeDirections
section Avoidance
variable {K V ι:Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
lemma finite_avoidance (P:ι → Module.Dual K V) (h:∀ i,∃ x,P i x ≠ 0)
    (s:Finset ι):∃ y,∀ i ∈ s,P i y ≠ 0:=by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩:=h i
    obtain ⟨y,hy⟩:=ih
    obtain ⟨c,hc⟩:=(insert (- P i x / P i y)
      (s.image fun j => - P j x / P j y)).exists_notMem
    refine ⟨x + c • y,fun j hj hz => ?_⟩
    rw [map_add,map_smul,smul_eq_mul] at hz
    have he (hjy:P j y ≠ 0):c = - P j x / P j y :=
      (eq_div_iff hjy).mpr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz))
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      by_cases hiy:P i y = 0
      · rw [hiy,mul_zero,add_zero] at hz
        exact hx hz
      · exact hc (Finset.mem_insert.mpr (Or.inl (he hiy)))
    · exact hc (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j,hj,(he (hy j hj)).symm⟩)))
lemma avoid_vectors (s:Finset V) :
    ∃ f:Module.Dual K V,∀ x ∈ s,f x = 0 → x = 0:=by
  classical
  let J:={x:V // x ∈ s ∧ x ≠ 0}
  haveI:Finite J:=Finite.of_injective (fun j:J => (⟨j.val,j.property.1⟩:s))
    (fun _ _ h => Subtype.ext (congrArg (fun z:s => z.val) h))
  letI:Fintype J:=Fintype.ofFinite J
  let P:J → Module.Dual K (Module.Dual K V):=fun x => Module.Dual.eval K V x.val
  obtain ⟨f,hf⟩:=finite_avoidance P
    (fun i => Module.Projective.exists_dual_ne_zero K i.property.2) Finset.univ
  exact ⟨f,fun x hx h => Classical.byContradiction fun hn => hf ⟨x,hx,hn⟩ (Finset.mem_univ _) h⟩
end Avoidance
section CoefficientAlgebras
open scoped TensorProduct
def cAlg (M:Valid k A):Subalgebra k A :=
  Algebra.adjoin k {x | ∃ i j,M.val.2 i j = x}
lemma entry_mem (M:Valid k A) (i j:Ix M):M.val.2 i j ∈ cAlg M :=
  Algebra.subset_adjoin ⟨i,j,rfl⟩
def cMat (M:Valid k A):Matrix (Ix M) (Ix M) (cAlg M) :=
  Matrix.of fun i j => ⟨_,entry_mem M i j⟩
lemma core_val (M:Valid k A) (i j:Ix M) :
    (cMat M i j).val = M.val.2 i j:=rfl
def ClosedCoords (C:Subalgebra k A):Prop :=
  ∀ a ∈ C,∃ (ι:Type) (d:Coalgebra.Repr k a ι),∀ i,d.left i ∈ C ∧ d.right i ∈ C
set_option maxHeartbeats 1000000 in
lemma coeff_closed (M:Valid k A):ClosedCoords (cAlg M):=by
  classical
  intro a ha
  unfold cAlg at ha
  refine Algebra.adjoin_induction (p:=fun x _ =>
    ∃ (ι:Type) (d:Coalgebra.Repr k x ι),∀ i,d.left i ∈ cAlg M ∧
      d.right i ∈ cAlg M) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,j,rfl⟩
    exact ⟨Ix M,⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,
      (M.property.2 i j).symm⟩,fun l => ⟨entry_mem M i l,entry_mem M l j⟩⟩
  · intro c
    refine ⟨Unit,⟨{()},fun _ => algebraMap k A c,fun _ => 1,?_⟩,
      fun _ => ⟨(cAlg M).algebraMap_mem c,(cAlg M).one_mem⟩⟩
    rw [Finset.sum_singleton,Bialgebra.comul_algebraMap,Algebra.TensorProduct.algebraMap_apply]
  · rintro x y _ _ ⟨ι,d,hd⟩ ⟨κ,e,he⟩
    refine ⟨ι ⊕ κ,⟨d.index.disjSum e.index,Sum.elim d.left e.left,
      Sum.elim d.right e.right,?_⟩,?_⟩
    · rewrite [Finset.sum_disjSum,map_add,← d.eq,← e.eq]
      rfl
    · rintro (i | j)
      · exact hd i
      · exact he j
  · rintro x y _ _ ⟨ι,d,hd⟩ ⟨κ,e,he⟩
    refine ⟨ι × κ,⟨d.index ×ˢ e.index,fun ij => d.left ij.1 * e.left ij.2,
      fun ij => d.right ij.1 * e.right ij.2,?_⟩,fun ij =>
        ⟨(cAlg M).mul_mem (hd ij.1).1 (he ij.2).1,
          (cAlg M).mul_mem (hd ij.1).2 (he ij.2).2⟩⟩
    rewrite [Bialgebra.comul_mul,← d.eq,← e.eq,Finset.sum_mul_sum,Finset.sum_product]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
variable {C:Subalgebra k A}
lemma ClosedCoords.vanish_left (hc:ClosedCoords C) {f:Dist k A}
    (hf:∀ a ∈ C,f a = 0) (g:Dist k A) {a:A} (ha:a ∈ C) :
    (f * g) a = 0:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  rw [d.convMul_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hf _ (hd i).1,zero_mul]
lemma ClosedCoords.vanish_right (hc:ClosedCoords C) {f:Dist k A}
    (hf:∀ a ∈ C,f a = 0) (g:Dist k A) {a:A} (ha:a ∈ C) :
    (g * f) a = 0:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  rw [d.convMul_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hf _ (hd i).2,mul_zero]
lemma ClosedCoords.regular_mem (hc:ClosedCoords C)
    {ρ:Dist k A →ₐ[k] Module.End k A} (hr:Regular ρ)
    (f:Dist k A) {a:A} (ha:a ∈ C):ρ f a ∈ C:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  rw [regular_sum hr f d]
  exact C.sum_mem fun i _ => C.smul_mem (hd i).1 _
lemma ClosedCoords.opposite_mem (hc:ClosedCoords C) {f:Dist k A}
    {E:Module.End k A} (he:OppositeAction f E)
    {a:A} (ha:a ∈ C):E a ∈ C:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  rw [opposite_sum he d]
  exact C.sum_mem fun i _ => C.smul_mem (hd i).2 _
set_option maxHeartbeats 800000 in
lemma ClosedCoords.regular_rule (hc:ClosedCoords C)
    {ρ:Dist k A →ₐ[k] Module.End k A} (h:Regular ρ)
    {f:Dist k A} (hf:Tangent C f.ofConv) {a b:A} (ha:a ∈ C) (hb:b ∈ C) :
    ρ f (a * b) = ρ f a * b + a * ρ f b:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  obtain ⟨κ,e,he⟩:=hc b hb
  let r:Coalgebra.Repr k (a * b) (ι × κ) :=
    ⟨d.index ×ˢ e.index,fun ij => d.left ij.1 * e.left ij.2,
      fun ij => d.right ij.1 * e.right ij.2,by
        rewrite [Bialgebra.comul_mul,← d.eq,← e.eq,Finset.sum_mul_sum,Finset.sum_product]
        simp only [Algebra.TensorProduct.tmul_mul_tmul]⟩
  have hf' (i:ι) (j:κ):f (d.right i * e.right j) =
      f (d.right i) * (1:Dist k A) (e.right j) + (1:Dist k A) (d.right i) * f (e.right j) :=
    hf _ (hd i).2 _ (he j).2
  calc
    _ = ρ f a * ρ 1 b + ρ 1 a * ρ f b:=by
      rw [regular_sum h f r,regular_sum h f d,regular_sum h 1 e,regular_sum h 1 d,
        regular_sum h f e,Finset.sum_mul_sum,Finset.sum_mul_sum]
      dsimp only [r]
      simp only [Finset.sum_product,hf',add_smul,smul_mul_smul_comm,Finset.sum_add_distrib]
    _ = _:=by rewrite [map_one]; rfl
set_option maxHeartbeats 800000 in
lemma ClosedCoords.opposite_rule (hc:ClosedCoords C) {f:Dist k A}
    {E:Module.End k A} (h:OppositeAction f E) (hf:Tangent C f.ofConv)
    {a b:A} (ha:a ∈ C) (hb:b ∈ C):E (a * b) = E a * b + a * E b:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  obtain ⟨κ,e,he⟩:=hc b hb
  let r:Coalgebra.Repr k (a * b) (ι × κ) :=
    ⟨d.index ×ˢ e.index,fun ij => d.left ij.1 * e.left ij.2,
      fun ij => d.right ij.1 * e.right ij.2,by
        rewrite [Bialgebra.comul_mul,← d.eq,← e.eq,Finset.sum_mul_sum,Finset.sum_product]
        simp only [Algebra.TensorProduct.tmul_mul_tmul]⟩
  have hf' (i:ι) (j:κ):f (d.left i * e.left j) =
      f (d.left i) * Coalgebra.counit (R:=k) (e.left j) +
        Coalgebra.counit (R:=k) (d.left i) * f (e.left j) :=
    hf _ (hd i).1 _ (he j).1
  rw [opposite_sum h r,opposite_sum h d,opposite_sum h e]
  calc
    _ = (∑ i ∈ d.index,f (d.left i) • d.right i) *
          (∑ j ∈ e.index,Coalgebra.counit (R:=k) (e.left j) • e.right j) +
        (∑ i ∈ d.index,Coalgebra.counit (R:=k) (d.left i) • d.right i) *
          (∑ j ∈ e.index,f (e.left j) • e.right j):=by
      rw [Finset.sum_mul_sum,Finset.sum_mul_sum]
      dsimp only [r]
      simp only [Finset.sum_product,hf',add_smul,smul_mul_smul_comm,Finset.sum_add_distrib]
    _ = _:=by rw [Coalgebra.sum_counit_smul d,Coalgebra.sum_counit_smul e]
end CoefficientAlgebras
section CoefficientInverse
variable [Module.Finite k A]
set_option maxHeartbeats 800000 in
lemma core_inverse (M:Valid k A) :
    ∃ Y:Matrix (Ix M) (Ix M) (cAlg M),Y.map (cAlg M).val =
      M.val.2.map (HopfAlgebra.antipode k):=by
  let B:=Matrix (Ix M) (Ix M) (cAlg M)
  let ι:=(cAlg M).val
  have hm:(cMat M).map ι = M.val.2:=rfl
  have hinj:Function.Injective (LinearMap.mulLeft k (cMat M)):=by
    intro x y h
    change cMat M * x = cMat M * y at h
    have he:=congrArg (fun v:B => v.map ι) h
    rw [Matrix.map_mul,Matrix.map_mul,hm] at he
    have hz:=congrArg (fun v => M.val.2.map (HopfAlgebra.antipode k) * v) he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left_inverse,Matrix.one_mul,Matrix.one_mul] at hz
    exact Matrix.ext (fun i j => Subtype.ext (Matrix.ext_iff.mpr hz i j))
  obtain ⟨Y,hY⟩:=LinearMap.injective_iff_surjective.mp hinj 1
  change cMat M * Y = 1 at hY
  have he:=congrArg (fun v:B => v.map ι) hY
  rw [Matrix.map_mul,hm,Matrix.map_one ι (map_zero _) (map_one _)] at he
  refine ⟨Y,?_⟩
  calc
    Y.map ι = (M.val.2.map (HopfAlgebra.antipode k) * M.val.2) * Y.map ι:=by
      rw [left_inverse,Matrix.one_mul]
    _ = _:=by rw [Matrix.mul_assoc,he,Matrix.mul_one]
lemma coeff_antipode (M:Valid k A) {a:A} (ha:a ∈ cAlg M) :
    HopfAlgebra.antipode k a ∈ cAlg M:=by
  obtain ⟨Y,hY⟩:=core_inverse M
  unfold cAlg at ha
  refine Algebra.adjoin_induction
    (p:=fun t _ => HopfAlgebra.antipode k t ∈ cAlg M) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,j,rfl⟩
    change (M.val.2.map (HopfAlgebra.antipode k)) i j ∈ cAlg M
    rw [← hY]
    exact (Y i j).property
  · intro c
    rw [Algebra.algebraMap_eq_smul_one,map_smul,HopfAlgebra.antipode_one]
    exact (cAlg M).smul_mem (cAlg M).one_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact (cAlg M).add_mem hx hy
  · intro x y _ _ hx hy
    rw [HopfAlgebra.antipode_mul_distrib]
    exact (cAlg M).mul_mem hx hy
noncomputable def coreProbe (M:Valid k A):Probe k A where
  coords:=cAlg M
  allowed:=fun b => b = 0
  f:=0
  g:=0
  af:=rfl
  ag:=rfl
  f1:=rfl
  g1:=rfl
  shift:=by
    rintro a _ rfl
    exact translate_zero a
  aug:=by
    rintro _ rfl
    change (0:Dist k A) - (0:k) • 1 = 0
    rw [zero_smul,sub_zero]
  antipode_mem:=coeff_antipode M
  vanish:=(coeff_closed M).vanish_left
  symmetric:=by
    rintro _ _ rfl rfl _ _
    rfl
  nil:=by
    rintro p _ hp _ rfl _ _ _
    rewrite [zero_pow hp.ne_zero]
    rfl
end CoefficientInverse
section PowerRule
variable {B:Type*} [CommRing B] [Algebra k B] {D E:Module.End k B}
lemma PR.commutator (h:PR D) (g:PR E) :
    PR (Geometry.br D E):=by
  intro a b
  unfold PR at h g
  simp only [Geometry.br,LinearMap.sub_apply,Module.End.mul_apply,h,g,map_add]
  ring
lemma PR.sum {ι:Type*} (s:Finset ι) (f:ι → Module.End k B)
    (hf:∀ i ∈ s,PR (f i)):PR (∑ i ∈ s,f i):=by
  intro a b
  rw [LinearMap.sum_apply,LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hf i hi a b
lemma PR.smul (h:PR D) (c:k):PR (c • D):=by
  intro a b
  simp only [LinearMap.smul_apply,h a b,smul_add,smul_mul_assoc,mul_smul_comm]
lemma PR.zero:PR (0:Module.End k B):=by
  intro a b
  simp
set_option maxHeartbeats 1000000 in
lemma PR.pth (h:PR D) {p:ℕ} [CharP k p] (hp:p.Prime) :
    PR (D ^ p):=by
  let L:Module.End k (Module.End k B):=LinearMap.mulLeft k D
  let R:Module.End k (Module.End k B):=LinearMap.mulRight k D
  have he:Commute L R:=by
    apply LinearMap.ext
    intro x
    exact (mul_assoc D x D).symm
  have hl (n:ℕ) (x:Module.End k B):(L ^ n) x = D ^ n * x:=by
    induction n with
    | zero => rw [pow_zero,pow_zero,Module.End.one_apply,one_mul]
    | succ n ih =>
      rewrite [pow_succ',pow_succ' D,Module.End.mul_apply,ih,mul_assoc]
      rfl
  have hr (n:ℕ) (x:Module.End k B):(R ^ n) x = x * D ^ n:=by
    induction n with
    | zero => rw [pow_zero,pow_zero,Module.End.one_apply,mul_one]
    | succ n ih =>
      rewrite [pow_succ',pow_succ D,Module.End.mul_apply,ih,← mul_assoc]
      rfl
  have ha (n:ℕ) (a:B) :
      ((L - R) ^ n) (LinearMap.mulLeft k a) = LinearMap.mulLeft k ((D ^ n) a):=by
    induction n with
    | zero => rw [pow_zero,pow_zero,Module.End.one_apply,Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ',pow_succ' D,Module.End.mul_apply,ih]
      apply LinearMap.ext
      intro b
      change D ((D ^ n) a * b) - (D ^ n) a * D b = D ((D ^ n) a) * b
      rw [h _ b,add_sub_cancel_right]
  intro a b
  rcases subsingleton_or_nontrivial B with ht | ht
  · exact Subsingleton.elim _ _
  haveI:Fact p.Prime:=⟨hp⟩
  haveI:CharP (Module.End k (Module.End k B)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k _) p hp.ne_zero
  have hh:=ha p a
  have hsub:(L - R) ^ p = L ^ p - R ^ p:=by
    convert sub_pow_char_of_commute (R:=Module.End k (Module.End k B))
      (x:=L) (y:=R) p he
  rw [hsub,LinearMap.sub_apply,hl,hr] at hh
  exact sub_eq_iff_eq_add.mp (DFunLike.congr_fun hh b)
end PowerRule
section CoreTranslations
structure CoreActions (M:Valid k A) where
  ρ:Dist k A →ₐ[k] Module.End k A
  regular:Regular ρ
  ε:Dist k A → Module.End k A
  opposite:∀ f,OppositeAction f (ε f)
  σ:Dist k A →ₐ[k] Module.End k (cAlg M)
  τ:Dist k A → Module.End k (cAlg M)
  right:∀ f x,(σ f x).val = ρ f x.val
  left:∀ f x,(τ f x).val = ε f x.val
lemma core_actions [Module.Finite k A] (M:Valid k A):Nonempty (CoreActions M):=by
  obtain ⟨ρ,hr⟩:=regular_exists k A
  choose ε he using (opposite_exists (k:=k) (A:=A))
  obtain ⟨σ,hσ⟩:=restrict_action ρ (cAlg M).toSubmodule
    (fun f _ hx => (coeff_closed M).regular_mem hr f hx)
  let T:Dist k A → Module.End k (cAlg M):=fun f =>
    (ε f).restrict (p:=(cAlg M).toSubmodule) (q:=(cAlg M).toSubmodule)
      (fun _ hx => (coeff_closed M).opposite_mem (he f) hx)
  exact ⟨⟨ρ,hr,ε,he,σ,T,hσ,fun _ _ => rfl⟩⟩
namespace CoreActions
variable {M:Valid k A} (t:CoreActions M)
lemma commute (f g:Dist k A):Commute (t.τ f) (t.σ g):=by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rw [Module.End.mul_apply,Module.End.mul_apply,t.left,t.right,t.right,t.left]
  exact DFunLike.congr_fun (translation_commute t.regular (t.opposite f) g).eq a.val
lemma regular_rule {f:Dist k A} (h:Tangent (cAlg M) f.ofConv) :
    PR (t.σ f):=by
  intro x y
  apply Subtype.ext
  change (t.σ f (x * y)).val = (t.σ f x).val * y.val + x.val * (t.σ f y).val
  rw [t.right,t.right,t.right]
  exact (coeff_closed M).regular_rule t.regular h x.property y.property
lemma opposite_rule {f:Dist k A} (h:Tangent (cAlg M) f.ofConv) :
    PR (t.τ f):=by
  intro x y
  apply Subtype.ext
  change (t.τ f (x * y)).val = (t.τ f x).val * y.val + x.val * (t.τ f y).val
  rw [t.left,t.left,t.left]
  exact (coeff_closed M).opposite_rule (t.opposite f) h x.property y.property
lemma supported [Module.Finite k A]:(coreProbe M).Supported t.σ:=by
  intro f hf
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply dist_ext (k:=k)
  intro g
  change g (t.σ f x).val = g.ofConv 0
  rw [t.right,t.regular f g x.val,(coeff_closed M).vanish_right hf _ x.property,map_zero]
lemma right_entry (f:Dist k A) (i j:Ix M) :
    t.σ f (cMat M i j) = ∑ l,f (M.val.2 l j) • cMat M i l:=by
  let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
    ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
  apply (show Function.Injective (cAlg M).val from Subtype.val_injective)
  rewrite [Subalgebra.val_apply,t.right,core_val,regular_sum t.regular f d,map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul (cAlg M).val (f (M.val.2 l j)) (cMat M i l)).symm
lemma left_entry (f:Dist k A) (i j:Ix M) :
    t.τ f (cMat M i j) = ∑ l,f (M.val.2 i l) • cMat M l j:=by
  let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
    ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
  apply (show Function.Injective (cAlg M).val from Subtype.val_injective)
  rewrite [Subalgebra.val_apply,t.left,core_val,opposite_sum (t.opposite f) d,map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul (cAlg M).val (f (M.val.2 i l)) (cMat M l j)).symm
lemma left_entries {N:Valid k A} (h:∀ i j,N.val.2 i j ∈ cAlg M)
    (f:Dist k A) (i j:Ix N) :
    t.τ f ⟨_,h i j⟩ = ∑ l,f (N.val.2 i l) • (⟨_,h l j⟩:cAlg M):=by
  let d:Coalgebra.Repr k (N.val.2 i j) (Ix N) :=
    ⟨Finset.univ,fun l => N.val.2 i l,fun l => N.val.2 l j,(N.property.2 i j).symm⟩
  apply (show Function.Injective (cAlg M).val from Subtype.val_injective)
  rewrite [Subalgebra.val_apply,t.left,opposite_sum (t.opposite f) d,map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul (cAlg M).val (f (N.val.2 i l)) (⟨_,h l j⟩:cAlg M)).symm
end CoreActions
end CoreTranslations
section TangentExtension
open scoped TensorProduct
variable {K:Type*} [Field K] [Algebra k K] {C:Subalgebra k A}
    {f:A →ₗ[k] K}
structure Dirs (C:Subalgebra k A) (f:A →ₗ[k] K) where
  n:ℕ
  c:Fin n → K
  b:Fin n → Dist k A
  tangent:∀ i,Tangent C (b i).ofConv
  eval:∀ a,f a = ∑ i,c i * algebraMap k K (b i a)
set_option maxHeartbeats 800000 in
lemma Tangent.directions [Module.Finite k A] (h:Tangent C f):Nonempty (Dirs C f):=by
  let V:=LinearMap.range f
  let b:=Module.finBasis k V
  let g:=f.rangeRestrict
  let φ:=fun i => WithConv.toConv ((b.coord i).comp g)
  refine ⟨⟨Module.finrank k V,fun i => (b i).val,φ,?_,?_⟩⟩
  · intro i a ha x hx
    have he:g (a * x) = Coalgebra.counit (R:=k) x • g a +
        Coalgebra.counit (R:=k) a • g x:=by
      apply Subtype.ext
      change f (a * x) = Coalgebra.counit (R:=k) x • f a +
        Coalgebra.counit (R:=k) a • f x
      rw [h a ha x hx,Algebra.smul_def,Algebra.smul_def,mul_comm (f a)]
    change b.coord i (g (a * x)) = b.coord i (g a) * _ + _ * b.coord i (g x)
    rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,mul_comm (b.coord i (g a))]
  · intro a
    have he:=congrArg V.subtype (b.sum_repr (g a))
    rw [map_sum] at he
    refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    change (b.repr (g a) i) • (b i).val =
      (b i).val * algebraMap k K (b.repr (g a) i)
    rw [Algebra.smul_def,mul_comm]
lemma PR.extend {B:Type*} [CommRing B] [Algebra k B]
    {D:Module.End k B} (h:PR D) (K:Type*) [Field K] [Algebra k K] :
    PR (D.baseChange K):=by
  intro a b
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul,map_add,hx,hy,map_add,add_mul,add_mul]
    abel
  | tmul c x =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      rw [mul_add,map_add,hy,hz,map_add,mul_add,mul_add]
      abel
    | tmul d y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.baseChange_tmul,h x y,
        TensorProduct.tmul_add]
namespace Dirs
variable (q:Dirs C f)
def action {V:Type*} [AddCommGroup V] [Module k V] (u:Dist k A → Module.End k V) :
    Module.End K (K ⊗[k] V):=∑ i,q.c i • (u (q.b i)).baseChange K
lemma action_tmul {V:Type*} [AddCommGroup V] [Module k V] (u:Dist k A → Module.End k V)
    (a:K) (x:V) :
    q.action u (a ⊗ₜ[k] x) = ∑ i,q.c i • (a ⊗ₜ[k] u (q.b i) x):=by
  simp only [action,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.baseChange_tmul]
lemma apply_sum {V:Type*} [AddCommGroup V] [Module k V] (u:Dist k A → Module.End k V)
    {ι:Type*} [Fintype ι] (a:ι → A) (v:ι → V) (x:V)
    (h:∀ b:Dist k A,u b x = ∑ i,b (a i) • v i) :
    q.action u (1 ⊗ₜ[k] x) = ∑ i,f (a i) • ((1:K) ⊗ₜ[k] v i):=by
  rw [action_tmul]
  simp only [h,q.eval,TensorProduct.tmul_sum,Finset.smul_sum,Finset.sum_smul,mul_smul,
    TensorProduct.tmul_smul,IsScalarTower.algebraMap_smul]
  exact Finset.sum_comm
lemma rule {B:Type*} [CommRing B] [Algebra k B] (u:Dist k A → Module.End k B)
    (h:∀ d:Dist k A,Tangent C d.ofConv → PR (u d)) :
    PR (q.action u) :=
  PR.sum _ _ fun i _ => ((h _ (q.tangent i)).extend K).smul _
lemma commute {V:Type*} [AddCommGroup V] [Module k V] (u:Dist k A → Module.End k V)
    (F:Module.End k V) (h:∀ b,Commute (u b) F) :
    Commute (q.action u) (F.baseChange K):=by
  change q.action u * F.baseChange K = F.baseChange K * q.action u
  unfold action
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← LinearMap.baseChange_mul,← LinearMap.baseChange_mul,
    (h _).eq]
end Dirs
end TangentExtension
section ColumnOperations
variable {K V ι:Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
def ColumnAction (D:Module.End K V) (X:Matrix ι ι K) (v:ι → V):Prop :=
  ∀ i,D (v i) = ∑ j,X i j • v j
namespace ColumnAction
variable {D E:Module.End K V} {X Y:Matrix ι ι K} {v:ι → V}
lemma mul (hx:ColumnAction D X v) (hy:ColumnAction E Y v) :
    ColumnAction (D * E) (Y * X) v:=by
  intro i
  have hx':∀ j,D (v j) = ∑ k,X j k • v k:=hx
  rw [Module.End.mul_apply,hy i,map_sum]
  simp only [map_smul,hx',Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]
lemma br [DecidableEq ι] (hx:ColumnAction D X v) (hy:ColumnAction E Y v) :
    ColumnAction (Geometry.br E D) (Geometry.br X Y) v:=by
  intro i
  rw [Geometry.br,LinearMap.sub_apply,hy.mul hx i,hx.mul hy i,Geometry.br]
  simp only [Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
lemma pow [DecidableEq ι] (hx:ColumnAction D X v) (n:ℕ) :
    ColumnAction (D ^ n) (X ^ n) v:=by
  induction n with
  | zero =>
    intro i
    rw [pow_zero,pow_zero]
    simp only [Module.End.one_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl,one_smul]
    · intro j _ hij
      have hij':i ≠ j:=Ne.symm hij
      rw [if_neg hij',zero_smul]
    · intro hi; simp at hi
  | succ n ih =>
    rw [pow_succ,pow_succ' X]
    exact ih.mul hx
lemma value [DecidableEq ι] (hx:ColumnAction D X v) (q:V →ₗ[K] K) (j:ι)
    (hq:∀ i,q (v i) = if i = j then 1 else 0) (i:ι) :
    q (D (v i)) = X i j:=by
  simp [hx i,map_sum,hq,smul_eq_mul]
end ColumnAction
end ColumnOperations
section GeometricLie
open scoped TensorProduct
variable {K:Type*} [Field K] [Algebra k K] {M:Valid k A}
def tSpace (K:Type*) [Field K] [Algebra k K] (M:Valid k A) :
    Submodule K (Matrix (Ix M) (Ix M) K) where
  carrier:={X | ∃ f:A →ₗ[k] K,Tangent (cAlg M) f ∧ op f M = X}
  zero_mem':=⟨0,by intro a ha b hb; simp,rfl⟩
  add_mem':=by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f + g,?_,rfl⟩
    intro a ha b hb
    simp only [LinearMap.add_apply,hf _ ha _ hb,hg _ ha _ hb,add_mul,mul_add]
    abel
  smul_mem':=by
    rintro c _ ⟨f,hf,rfl⟩
    refine ⟨c • f,?_,rfl⟩
    intro a ha b hb
    simp only [LinearMap.smul_apply,hf _ ha _ hb,smul_add,smul_mul_assoc,mul_smul_comm]
abbrev Fiber (K:Type*) [Field K] [Algebra k K] (M:Valid k A):=K ⊗[k] (cAlg M)
def chart (K:Type*) [Field K] [Algebra k K] (M:Valid k A) (i j:Ix M) :
    Fiber K M:=(1:K) ⊗ₜ[k] cMat M i j
def fiberPoint (K:Type*) [Field K] [Algebra k K] (M:Valid k A) :
    Fiber K M →ₐ[K] K :=
  AlgHom.liftEquiv k K (cAlg M) K ((Algebra.ofId k K).comp
    ((Bialgebra.counitAlgHom k A).comp (cAlg M).val))
lemma fiberPoint_apply (a:cAlg M) :
    fiberPoint K M (1 ⊗ₜ[k] a) = algebraMap k K (Coalgebra.counit (R:=k) a.val):=by
  rewrite [fiberPoint,AlgHom.liftEquiv_tmul,one_smul]
  rfl
lemma fiberPoint_chart (K:Type*) [Field K] [Algebra k K] (M:Valid k A) (i j:Ix M) :
    fiberPoint K M (chart K M i j) = if i = j then 1 else 0:=by
  rw [chart,fiberPoint_apply,core_val,M.property.1,apply_ite (algebraMap k K),
    map_one,map_zero]
set_option maxHeartbeats 800000 in
lemma tangent_of_derivative {D:Module.End K (Fiber K M)} (hd:PR D)
    {X:Matrix (Ix M) (Ix M) K}
    (h:∀ j,ColumnAction D X (fun i => chart K M i j)) :
    X ∈ tSpace K M:=by
  let φ:cAlg M →ₐ[k] Fiber K M:=Algebra.TensorProduct.includeRight
  let ε:=fiberPoint K M
  let L:(cAlg M).toSubmodule →ₗ[k] K :=
    (ε.toLinearMap.restrictScalars k).comp ((D.restrictScalars k).comp φ.toLinearMap)
  obtain ⟨f,hf⟩:=L.exists_extend
  have he (a:A) (ha:a ∈ cAlg M) :
      f a = ε (D (1 ⊗ₜ[k] (⟨a,ha⟩:cAlg M))) :=
    DFunLike.congr_fun hf ⟨a,ha⟩
  refine ⟨f,?_,?_⟩
  · intro a ha b hb
    rw [he _ ((cAlg M).mul_mem ha hb),he _ ha,he _ hb]
    let u:cAlg M:=⟨_,ha⟩
    let v:cAlg M:=⟨_,hb⟩
    have huv:(1:K) ⊗ₜ[k] (u * v) = (1 ⊗ₜ[k] u) * ((1:K) ⊗ₜ[k] v) :=
      map_mul φ u v
    change ε (D (1 ⊗ₜ[k] (u * v))) = _
    rw [huv,hd _ _,map_add,map_mul,map_mul,show ε = fiberPoint K M from rfl,
      fiberPoint_apply,fiberPoint_apply]
  · ext i j
    change f (M.val.2 i j) = _
    rw [he _ (entry_mem M i j)]
    exact (h j).value ε.toLinearMap j (fun l => fiberPoint_chart K M l j) i
set_option maxHeartbeats 1000000 in
lemma derivative_zero {D:Module.End K (Fiber K M)} (hd:PR D)
    (h:∀ i j,D (chart K M i j) = 0):D = 0:=by
  have hc (a:cAlg M):D (1 ⊗ₜ[k] a) = 0:=by
    obtain ⟨x,hx⟩:=a
    unfold cAlg at hx
    refine Algebra.adjoin_induction
      (p:=fun x hx => D (1 ⊗ₜ[k] (⟨x,hx⟩:cAlg M)) = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,j,rfl⟩
      exact h i j
    · intro c
      change D (1 ⊗ₜ[k] algebraMap k (cAlg M) c) = 0
      rw [← Algebra.TensorProduct.algebraMap_apply',
        Algebra.algebraMap_eq_smul_one,← IsScalarTower.algebraMap_smul K c,map_smul,
        hd.at_one,smul_zero]
    · intro a b ha hb ea eb
      change D (1 ⊗ₜ[k] ((⟨a,ha⟩:cAlg M) + ⟨b,hb⟩)) = 0
      rw [TensorProduct.tmul_add,map_add,ea,eb,add_zero]
    · intro a b ha hb ea eb
      let x:cAlg M:=⟨_,ha⟩
      let y:cAlg M:=⟨_,hb⟩
      change D (1 ⊗ₜ[k] (x * y)) = 0
      rw [show (1:K) ⊗ₜ[k] (x * y) = (1 ⊗ₜ[k] x) * ((1:K) ⊗ₜ[k] y) by
        rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul],hd _ _,ea,eb,
        zero_mul,mul_zero,add_zero]
  apply LinearMap.ext
  intro z
  change D z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | tmul c a =>
    rw [show c ⊗ₜ[k] a = c • ((1:K) ⊗ₜ[k] a) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,hc,smul_zero]
namespace CoreActions
variable (t:CoreActions M) {f:A →ₗ[k] K} (q:Dirs (cAlg M) f)
lemma column (j:Ix M) :
    ColumnAction (q.action t.τ) (op f M) (fun i => chart K M i j) :=
  fun i => q.apply_sum t.τ (fun l => M.val.2 i l) (fun l => cMat M l j)
    (cMat M i j) (fun b => t.left_entry b i j)
lemma column_other {N:Valid k A} (h:∀ i j,N.val.2 i j ∈ cAlg M) (j:Ix N) :
    ColumnAction (q.action t.τ) (op f N)
      (fun i => (1:K) ⊗ₜ[k] (⟨_,h i j⟩:cAlg M)) :=
  fun i => q.apply_sum t.τ (fun l => N.val.2 i l) (fun l => ⟨_,h l j⟩)
    ⟨_,h i j⟩ (fun b => t.left_entries (N:=N) h b i j)
lemma left_rule:PR (q.action t.τ) :=
  q.rule _ fun _ h => t.opposite_rule h
lemma left_nil {p:ℕ} [CharP K p] (hp:p.Prime) (hn:op f M ^ p = 0) :
    q.action t.τ ^ p = 0:=by
  apply derivative_zero ((t.left_rule q).pth hp)
  intro i j
  rw [(t.column q j).pow p i,hn]
  simp
lemma nil_other (t:CoreActions M) (q:Dirs (cAlg M) f)
    {p:ℕ} [CharP K p] (hp:p.Prime) (hn:op f M ^ p = 0)
    {N:Valid k A} (h:∀ i j,N.val.2 i j ∈ cAlg M):op f N ^ p = 0:=by
  ext i j
  have he:=((t.column_other q (N:=N) h j).pow p).value
    (fiberPoint K M).toLinearMap j (by
      intro l
      rw [AlgHom.toLinearMap_apply,fiberPoint_apply]
      change algebraMap k K (Coalgebra.counit (R:=k) (N.val.2 l j)) = _
      rw [N.property.1,apply_ite (algebraMap k K),map_one,map_zero]) i
  rw [t.left_nil q hp hn,LinearMap.zero_apply,map_zero] at he
  exact he.symm
end CoreActions
variable [Module.Finite k A]
lemma tangent_power {p:ℕ} [CharP K p] (hp:p.Prime) {X:Matrix (Ix M) (Ix M) K}
    (hx:X ∈ tSpace K M):X ^ p ∈ tSpace K M:=by
  obtain ⟨t⟩:=core_actions M
  obtain ⟨f,hf,rfl⟩:=hx
  obtain ⟨q⟩:=hf.directions
  exact tangent_of_derivative ((t.left_rule q).pth hp) fun j => (t.column q j).pow p
lemma tangent_bracket {X Y:Matrix (Ix M) (Ix M) K} (hx:X ∈ tSpace K M)
    (hy:Y ∈ tSpace K M):Geometry.br X Y ∈ tSpace K M:=by
  obtain ⟨t⟩:=core_actions M
  obtain ⟨f,hf,rfl⟩:=hx
  obtain ⟨g,hg,rfl⟩:=hy
  obtain ⟨q⟩:=hf.directions
  obtain ⟨r⟩:=hg.directions
  exact tangent_of_derivative ((t.left_rule r).commutator (t.left_rule q))
    fun j => (t.column q j).br (t.column r j)
end GeometricLie
section CharacterTests
variable {K B:Type*} [Field K] [CommRing B] [Algebra K B]
    {D:Module.End K B}
lemma unit_of_points [IsAlgClosed K] [Module.Finite K B] {x:B}
    (h:∀ q:B →ₐ[K] K,q x ≠ 0):IsUnit x:=by
  by_contra hn
  obtain ⟨I,hI,hx⟩:=exists_max_ideal_of_mem_nonunits (a:=x) hn
  letI:I.IsMaximal:=hI
  let q:B ⧸ I →ₐ[K] K:=IsAlgClosed.lift
  apply h (q.comp (Ideal.Quotient.mkₐ K I))
  change q (Ideal.Quotient.mk I x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
set_option maxHeartbeats 800000 in
lemma PR.slice [IsAlgClosed K] [Module.Finite K B] (hd:PR D)
    {p:ℕ} [CharP K p] (hp:p.Prime) (hn:D ^ p = 0)
    (h:∀ q:B →ₐ[K] K,∃ x,q (D x) ≠ 0):∃ b,D b = 1:=by
  classical
  letI:Fintype (B →ₐ[K] K):=Fintype.ofFinite _
  let n:=p - 1
  have hf:(n.factorial:K) ≠ 0:=by
    rw [Ne,CharP.cast_eq_zero_iff K p,hp.dvd_factorial,not_le]
    exact Nat.sub_lt hp.pos Nat.one_pos
  let P:=fun q:B →ₐ[K] K => q.toLinearMap.comp (D ^ n)
  have hP (q:B →ₐ[K] K):∃ y,P q y ≠ 0:=by
    obtain ⟨x,hx⟩:=h q
    let a:=x - algebraMap K B (q x)
    have ha:q a = 0:=by simp [a]
    have he:D a = D x:=by dsimp only [a]; rw [map_sub,hd.at_scalar,sub_zero]
    refine ⟨a ^ n * 1,?_⟩
    change q ((D ^ n) (a ^ n * 1)) ≠ 0
    rw [hd.leading q ha,he,map_one,mul_one]
    exact mul_ne_zero hf (pow_ne_zero n hx)
  obtain ⟨b,hb⟩:=finite_avoidance P hP Finset.univ
  have hu:IsUnit ((D ^ n) b):=unit_of_points (K:=K) fun q => hb q (Finset.mem_univ _)
  have hm:0 < n:=Nat.sub_pos_of_lt hp.one_lt
  have hn':D ^ (n + 1) = 0:=by rwa [show n + 1 = p from Nat.sub_add_cancel hp.pos]
  obtain ⟨b,_,he⟩:=slice_from_unit hd PR.zero (Commute.zero_left D) hm hn'
    (b:=b) rfl hu
  exact ⟨b,he⟩
lemma PR.restrict [Algebra k K] [Algebra k B] [IsScalarTower k K B]
    (hd:PR D):PR (D.restrictScalars k):=fun a b => hd a b
def PR.constants (hd:PR D):Subalgebra K B where
  carrier:={x | D x = 0}
  algebraMap_mem':=hd.at_scalar
  zero_mem':=map_zero _
  one_mem':=hd.at_one
  add_mem':=by
    intro x y hx hy
    change D (x + y) = 0
    rw [map_add,hx,hy,add_zero]
  mul_mem':=by
    intro x y hx hy
    change D (x * y) = 0
    rw [hd _ _,hx,hy,zero_mul,mul_zero,add_zero]
lemma PR.power_constant {p:ℕ} [CharP K p] (hp:p.Prime)
    (hd:PR D) (x:B):x ^ p ∈ hd.constants:=by
  change D (x ^ p) = 0
  have hz:(p:B) = 0:=by
    rw [← map_natCast (algebraMap K B),CharP.cast_eq_zero K p,map_zero]
  have h:=hd.power x (p - 1)
  rw [Nat.sub_add_cancel hp.pos,hz,zero_mul,zero_mul] at h
  exact h
end CharacterTests
lemma extend_character {K B:Type*} [Field K] [CommRing B]
    [IsAlgClosed K] [Algebra k K] [Algebra k B]
    {p:ℕ} [CharP K p] [CharP k p] (hp:p.Prime) (C:Subalgebra k B)
    (h:∀ x:B,x ^ p ∈ C) (q:C →ₐ[k] K) :
    ∃ σ:B →ₐ[k] K,∀ x:C,σ x.val = q x:=by
  haveI:Fact p.Prime:=⟨hp⟩
  haveI:Nontrivial C:=q.toRingHom.domain_nontrivial
  haveI:Nontrivial B:=Function.Injective.nontrivial (f:=C.val) Subtype.val_injective
  haveI:CharP B p:=CharP.of_ringHom_of_ne_zero (algebraMap k B) p hp.ne_zero
  let F:B →+* C:=(frobenius B p).codRestrict C h
  let σ:B →+* K:=(frobeniusEquiv K p).symm.toRingHom.comp (q.toRingHom.comp F)
  have he (x:C):σ x.val = q x:=by
    change (frobeniusEquiv K p).symm (q (F x.val)) = q x
    rw [show F x.val = x ^ p from Subtype.ext (by rfl),map_pow]
    exact (frobeniusEquiv K p).symm_apply_apply (q x)
  refine ⟨{ σ with commutes':=?_ },he⟩
  intro c
  exact (he (algebraMap k C c)).trans (q.commutes c)
section ExtendedModel
open scoped TensorProduct
variable {K:Type*} [Field K] [Algebra k K] {C:Subalgebra k A}
    {f:A →ₗ[k] K} {V:Type*} [AddCommGroup V] [Module k V]
    {N:Valid k A}
lemma extended_basis (K:Type*) [Field K] [Algebra k K] (e:V ≃ₗ[k] Vec N) :
    ∃ E:(K ⊗[k] V) ≃ₗ[K] (Ix N → K),∀ (c:K) x i,
      E (c ⊗ₜ[k] x) i = algebraMap k K (e x i) * c:=by
  let E:=(LinearEquiv.baseChange k K V (Vec N) e).trans
    (TensorProduct.piScalarRight k K K (Ix N))
  refine ⟨E,fun c x i => ?_⟩
  simp only [E,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul,Algebra.smul_def]
set_option maxHeartbeats 800000 in
lemma Dirs.model (q:Dirs C f) (ρ:Dist k A →ₐ[k] Module.End k V)
    (e:V ≃ₗ[k] Vec N)
    (he:∀ (b:Dist k A) x,Matrix.toLin' (op b.ofConv N) (e x) = e (ρ b x)) :
    ∃ E:(K ⊗[k] V) ≃ₗ[K] (Ix N → K),∀ x,
      Matrix.toLin' (op f N) (E x) = E (q.action ρ x):=by
  obtain ⟨E,hE⟩:=extended_basis (N:=N) K e
  refine ⟨E,fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    funext i
    have he' (b:Dist k A):e (ρ b x) i = ∑ j,b (N.val.2 i j) * e x j :=
      congrFun (he b x).symm i
    change (∑ j,f (N.val.2 i j) * E (c ⊗ₜ[k] x) j) = _
    rw [Dirs.action_tmul,map_sum,Finset.sum_apply]
    simp only [q.eval,Finset.sum_mul,map_smul,Pi.smul_apply,hE,he',smul_eq_mul,map_sum,
      map_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
set_option maxHeartbeats 800000 in
lemma Dirs.model_nil (q:Dirs C f) (ρ:Dist k A →ₐ[k] Module.End k V)
    (e:V ≃ₗ[k] Vec N)
    (he:∀ (b:Dist k A) x,Matrix.toLin' (op b.ofConv N) (e x) = e (ρ b x))
    {p:ℕ} (hn:op f N ^ p = 0) :
    q.action ρ ^ p = 0:=by
  obtain ⟨E,hE⟩:=q.model ρ e he
  have hv (x:K ⊗[k] V) (n:ℕ) :
      (Matrix.toLin' (op f N) ^ n) (E x) = E ((q.action ρ ^ n) x):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' (q.action ρ),Module.End.mul_apply,ih,
        Module.End.mul_apply,hE]
  apply LinearMap.ext
  intro x
  apply E.injective
  rw [← hv,← Matrix.toLin'_pow,hn,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
    map_zero]
variable {B:Type*} [CommRing B] [Algebra k B]
lemma Dirs.slice_of_model (q:Dirs C f) (ρ:Dist k A →ₐ[k] Module.End k B)
    (e:B ≃ₗ[k] Vec N)
    (he:∀ (b:Dist k A) x,Matrix.toLin' (op b.ofConv N) (e x) = e (ρ b x))
    (hd:PR (q.action ρ)) {u:K ⊗[k] B}
    (hu:q.action ρ u = 1):HasSlice f N:=by
  obtain ⟨E,hE⟩:=q.model ρ e he
  refine slice_of_linear _ E hE (LinearMap.mulLeft K u) ?_
  intro x
  rw [LinearMap.mulLeft_apply,hd u x,hu,one_mul,LinearMap.mulLeft_apply,add_comm]
lemma Dirs.failure (q:Dirs C f) (ρ:Dist k A →ₐ[k] Module.End k B)
    (e:B ≃ₗ[k] Vec N)
    (he:∀ (b:Dist k A) x,Matrix.toLin' (op b.ofConv N) (e x) = e (ρ b x))
    (hd:PR (q.action ρ))
    (σ:(K ⊗[k] B) →ₐ[K] K) (hσ:∀ x,σ (q.action ρ x) = 0) :
    ¬ Passes ∅ f 1 N:=by
  obtain ⟨E,hE⟩:=q.model ρ e he
  refine fails_of_linear _ E hE 1 hd.at_one ?_
  intro y hy
  have hz:=hσ y
  rw [hy,map_one] at hz
  exact one_ne_zero hz
lemma Dirs.detect [IsAlgClosed K] [Module.Finite k B] (q:Dirs C f)
    (ρ:Dist k A →ₐ[k] Module.End k B) (e:B ≃ₗ[k] Vec N)
    (he:∀ (b:Dist k A) x,Matrix.toLin' (op b.ofConv N) (e x) = e (ρ b x))
    (hd:PR (q.action ρ)) {p:ℕ} [CharP K p] (hp:p.Prime)
    (hn:op f N ^ p = 0) (h:¬ HasSlice f N) :
    ∃ σ:(K ⊗[k] B) →ₐ[K] K,∀ x,σ (q.action ρ x) = 0:=by
  by_contra! ha
  obtain ⟨u,hu⟩:=hd.slice hp (q.model_nil ρ e he hn) ha
  exact h (q.slice_of_model ρ e he hd hu)
end ExtendedModel
section Submodels
open scoped TensorProduct
variable {B:Type*} [CommRing B] [Algebra k B]
structure Submodel (ρ:Dist k A →ₐ[k] Module.End k B) (W:Subalgebra k B) where
  N:Valid k A
  σ:Dist k A →ₐ[k] Module.End k W
  included:∀ f x,(σ f x).val = ρ f x.val
  e:W ≃ₗ[k] Vec N
  intertwine:∀ (f:Dist k A) x,Matrix.toLin' (op f.ofConv N) (e x) = e (σ f x)
lemma submodel_exists [Module.Finite k A] [Module.Finite k B]
    (ρ:Dist k A →ₐ[k] Module.End k B) (W:Subalgebra k B)
    (h:∀ f:Dist k A,∀ x ∈ W,ρ f x ∈ W):Nonempty (Submodel ρ W):=by
  obtain ⟨σ,hs⟩:=restrict_action ρ W.toSubmodule h
  obtain ⟨N,e,he⟩:=dist_model σ
  exact ⟨⟨N,σ,hs,e,he⟩⟩
namespace Submodel
variable {ρ:Dist k A →ₐ[k] Module.End k B} {W:Subalgebra k B} (s:Submodel ρ W)
lemma supported {d:Probe k A} (h:d.Supported ρ):d.Supported (dAct s.N):=by
  intro f hf
  have hz:s.σ f = 0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rewrite [s.included,h f hf]
    rfl
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩:=s.e.surjective x
  rw [action_matrix,s.intertwine,hz,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
lemma rule {b:Dist k A} (hb:PR (ρ b)):PR (s.σ b):=by
  intro x y
  apply Subtype.ext
  change (s.σ b (x * y)).val = (s.σ b x).val * y.val + x.val * (s.σ b y).val
  rw [s.included,s.included,s.included]
  exact hb x.val y.val
variable {K:Type*} [Field K] [Algebra k K] {C:Subalgebra k A}
    {g:A →ₗ[k] K} (r:Dirs C g)
lemma value (χ:B →ₐ[k] K) (ξ:(K ⊗[k] W) →ₐ[K] K)
    (hx:∀ x:W,χ x.val = ξ (1 ⊗ₜ[k] x)) (x:W) :
    AlgHom.liftEquiv k K B K χ (r.action ρ (1 ⊗ₜ[k] x.val)) =
      ξ (r.action s.σ (1 ⊗ₜ[k] x)):=by
  rw [Dirs.action_tmul,Dirs.action_tmul,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,AlgHom.liftEquiv_tmul,one_smul,← s.included,hx]
lemma failure (h:∀ b:Dist k A,Tangent C b.ofConv → PR (ρ b))
    (χ:B →ₐ[k] K)
    (he:∀ x ∈ W,AlgHom.liftEquiv k K B K χ (r.action ρ (1 ⊗ₜ[k] x)) = 0) :
    ¬ Passes ∅ g 1 s.N:=by
  let ξ:=AlgHom.liftEquiv k K W K (χ.comp W.val)
  have hx (x:W):χ x.val = ξ (1 ⊗ₜ[k] x):=by
    rewrite [show ξ = AlgHom.liftEquiv k K W K (χ.comp W.val) from rfl,
      AlgHom.liftEquiv_tmul,one_smul]
    rfl
  refine r.failure s.σ s.e s.intertwine (r.rule _ fun b hb => s.rule (h b hb)) ξ ?_
  intro y
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | tmul c a =>
    rw [show c ⊗ₜ[k] a = c • ((1:K) ⊗ₜ[k] a) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul,
      ← s.value r χ ξ hx,he _ a.property,smul_zero]
lemma detect [Module.Finite k B] [IsAlgClosed K] {p:ℕ} [CharP K p] [CharP k p]
    (hp:p.Prime) (hw:∀ x:B,x ^ p ∈ W)
    (h:∀ b:Dist k A,Tangent C b.ofConv → PR (ρ b))
    (hn:op g s.N ^ p = 0) (hs:¬ HasSlice g s.N) :
    ∃ χ:B →ₐ[k] K,∀ x ∈ W,AlgHom.liftEquiv k K B K χ (r.action ρ (1 ⊗ₜ[k] x)) = 0:=by
  obtain ⟨ξ,hξ⟩:=r.detect s.σ s.e s.intertwine (r.rule _ fun b hb => s.rule (h b hb))
    hp hn hs
  obtain ⟨χ,hχ⟩:=extend_character hp W hw ((AlgHom.liftEquiv k K W K).symm ξ)
  exact ⟨χ,fun x hx => (s.value r χ ξ hχ ⟨x,hx⟩).trans (hξ _)⟩
end Submodel
end Submodels
section ResidualDerivations
open scoped TensorProduct
variable {K B:Type*} [Field K] [CommRing B] [Algebra K B]
    {D E:Module.End K B}
lemma PR.residual (he:PR E) (hd:PR D)
    (q:B →ₐ[K] K) {m:ℕ} (hm:(m.factorial:K) ≠ 0)
    (hk:∀ x,q (D ((E ^ m) x)) = 0) {a:B} (ha:q (E a) ≠ 0) :
    ∃ c:K,∀ b,q (D b) = c * q (E b):=by
  let z:=fun x:B => x - algebraMap K B (q x)
  have hz (x:B):q (z x) = 0:=by simp [z]
  have hE (x:B):E (z x) = E x:=by simp only [z,map_sub,he.at_scalar,sub_zero]
  have hD (x:B):D (z x) = D x:=by simp only [z,map_sub,hd.at_scalar,sub_zero]
  have hker (b:B) (hb:q (E b) = 0):q (D b) = 0:=by
    have h:=he.mixed hd q (hz a) (hz b) (by rw [hE,hb]) m
    rw [hk,hE,hD] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hm (pow_ne_zero m ha))
  refine ⟨q (D a) / q (E a),fun b => ?_⟩
  have h:=hker (q (E a) • b - q (E b) • a) (by
    rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,sub_eq_zero] at h
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm,h,mul_comm]
set_option maxHeartbeats 1000000 in
lemma PR.residual_after_extension {R:Type*} [CommRing R] [Algebra k R]
    [Algebra k K] {E:Module.End k R} (he:PR E)
    {D:Module.End K (K ⊗[k] R)} (hd:PR D)
    {p:ℕ} [CharP K p] (hp:p.Prime) (hn:E ^ p = 0)
    (χ:R →ₐ[k] K)
    (hk:∀ x:R,E x = 0 → AlgHom.liftEquiv k K R K χ (D (1 ⊗ₜ[k] x)) = 0)
    {a:R} (ha:χ (E a) ≠ 0) :
    ∃ c:K,∀ b:R,AlgHom.liftEquiv k K R K χ (D (1 ⊗ₜ[k] b)) = c * χ (E b):=by
  let q:=AlgHom.liftEquiv k K R K χ
  have hf:((p - 1).factorial:K) ≠ 0:=by
    rw [Ne,CharP.cast_eq_zero_iff K p,hp.dvd_factorial,not_le]
    exact Nat.sub_lt hp.pos Nat.one_pos
  have hu:q (E.baseChange K (1 ⊗ₜ[k] a)) ≠ 0:=by
    rw [show q = AlgHom.liftEquiv k K R K χ from rfl,LinearMap.baseChange_tmul,
      AlgHom.liftEquiv_tmul,one_smul]
    exact ha
  have hv (x:K ⊗[k] R):q (D ((E.baseChange K ^ (p - 1)) x)) = 0:=by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]
    | tmul c x =>
      have hx:E ((E ^ (p - 1)) x) = 0:=by
        rw [← Module.End.mul_apply,← pow_succ',Nat.sub_add_cancel hp.pos,hn,
          LinearMap.zero_apply]
      rw [← LinearMap.baseChange_pow,LinearMap.baseChange_tmul,
        show c ⊗ₜ[k] ((E ^ (p - 1)) x) = c • ((1:K) ⊗ₜ[k] ((E ^ (p - 1)) x)) by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        map_smul,map_smul,show q = AlgHom.liftEquiv k K R K χ from rfl,hk _ hx,smul_zero]
  obtain ⟨c,hc⟩:=(he.extend K).residual hd q hf hv hu
  refine ⟨c,fun b => ?_⟩
  have h:=hc (1 ⊗ₜ[k] b)
  rwa [show q = AlgHom.liftEquiv k K R K χ from rfl,LinearMap.baseChange_tmul,
    AlgHom.liftEquiv_tmul,one_smul] at h
end ResidualDerivations
section FiberActions
open scoped TensorProduct
variable {M:Valid k A} {L K:Type*} [Field L] [Field K] [Algebra k L] [Algebra k K]
    {f:A →ₗ[k] L} {g:A →ₗ[k] K}
def forgetEnd (k L V:Type*) [Field k] [Field L] [Algebra k L] [AddCommGroup V]
    [Module k V] [Module L V] [IsScalarTower k L V] :
    Module.End L V →ₐ[k] Module.End k V :=
  AlgHom.ofLinearMap (LinearMap.restrictScalarsₗ k L V V k) rfl (fun _ _ => rfl)
namespace CoreActions
variable (t:CoreActions M) (q:Dirs (cAlg M) f)
noncomputable def reg (L:Type*) [Field L] [Algebra k L] :
    Dist k A →ₐ[k] Module.End k (Fiber L M) :=
  (forgetEnd k L (Fiber L M)).comp
    ((Module.End.baseChangeHom k L (cAlg M)).comp t.σ)
lemma reg_tmul (b:Dist k A) (c:L) (a:cAlg M) :
    t.reg L b (c ⊗ₜ[k] a) = c ⊗ₜ[k] t.σ b a:=rfl
lemma reg_entry (L:Type*) [Field L] [Algebra k L] (b:Dist k A) (i j:Ix M) :
    t.reg L b (chart L M i j) = ∑ l,b (M.val.2 l j) • chart L M i l:=by
  simp only [chart,reg_tmul,t.right_entry,TensorProduct.tmul_sum,TensorProduct.tmul_smul]
lemma reg_supported [Module.Finite k A] (L:Type*) [Field L] [Algebra k L] :
    (coreProbe M).Supported (t.reg L):=by
  intro b hb
  change forgetEnd k L _ (Module.End.baseChangeHom k L _ (t.σ b)) = 0
  rw [t.supported b hb,map_zero,map_zero]
lemma reg_rule (L:Type*) [Field L] [Algebra k L]
    (b:Dist k A) (hb:Tangent (cAlg M) b.ofConv) :
    PR (t.reg L b):=((t.regular_rule hb).extend L).restrict
def vertical:Module.End k (Fiber L M):=forgetEnd k L _ (q.action t.τ)
lemma vertical_rule:PR (t.vertical q):=(t.left_rule q).restrict
lemma vertical_entry (i j:Ix M) :
    t.vertical q (chart L M i j) = ∑ l,f (M.val.2 i l) • chart L M l j :=
  t.column q j i
lemma vertical_nil {p:ℕ} [CharP L p] (hp:p.Prime) (hn:op f M ^ p = 0) :
    t.vertical q ^ p = 0:=by
  rw [vertical,← map_pow,t.left_nil q hp hn,map_zero]
abbrev invariants:=(t.vertical_rule q).constants
lemma invariant_stable (b:Dist k A) (x:Fiber L M) (hx:x ∈ t.invariants q) :
    t.reg L b x ∈ t.invariants q:=by
  have hc:=q.commute t.τ (t.σ b) (fun a => t.commute a b)
  change q.action t.τ x = 0 at hx
  change q.action t.τ ((t.σ b).baseChange L x) = 0
  rw [← Module.End.mul_apply,hc.eq,Module.End.mul_apply,hx,map_zero]
lemma invariant_model [Module.Finite k A] [Module.Finite k L] :
    Nonempty (Submodel (t.reg L) (t.invariants q)) :=
  submodel_exists _ _ (t.invariant_stable q)
lemma eval_regular (b:Dist k A) (x:cAlg M) :
    Coalgebra.counit (R:=k) (t.σ b x).val = b x.val:=by
  rw [t.right,regular_counit t.regular]
lemma eval_opposite (b:Dist k A) (x:cAlg M) :
    Coalgebra.counit (R:=k) (t.τ b x).val = b x.val:=by
  rw [t.left,opposite_counit (t.opposite b)]
lemma evaluated_vertical (c:L) (a:cAlg M) :
    fiberPoint L M (t.vertical q (c ⊗ₜ[k] a)) = c * f a.val:=by
  change fiberPoint L M (q.action t.τ (c ⊗ₜ[k] a)) = _
  have hv (v:cAlg M):fiberPoint L M (c ⊗ₜ[k] v) =
      c * algebraMap k L (Coalgebra.counit (R:=k) v.val):=rfl
  rw [Dirs.action_tmul,map_sum,q.eval,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,hv,t.eval_opposite,smul_eq_mul,mul_left_comm]
lemma diagonal (r:Dirs (cAlg M) g) (ι:L →ₐ[k] K)
    (h:∀ a,g a = ι (f a)) (x:Fiber L M) :
    AlgHom.liftEquiv k K (Fiber L M) K (ι.comp ((fiberPoint L M).restrictScalars k))
      (r.action (t.reg L) (1 ⊗ₜ[k] x)) = ι (fiberPoint L M (t.vertical q x)):=by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,map_add,map_add,map_add]
  | tmul c a =>
    have hv (v:cAlg M):(ι.comp ((fiberPoint L M).restrictScalars k)) (c ⊗ₜ[k] v) =
        ι c * algebraMap k K (Coalgebra.counit (R:=k) v.val):=by
      change ι (c * algebraMap k L (Coalgebra.counit (R:=k) v.val)) = _
      rw [map_mul,ι.commutes]
    rw [t.evaluated_vertical,map_mul,← h,r.eval,Finset.mul_sum,Dirs.action_tmul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,AlgHom.liftEquiv_tmul,one_smul,t.reg_tmul,hv,t.eval_regular,
      smul_eq_mul,mul_left_comm]
lemma diagonal_failure (r:Dirs (cAlg M) g) (ι:L →ₐ[k] K)
    (h:∀ a,g a = ι (f a)) (s:Submodel (t.reg L) (t.invariants q)) :
    ¬ Passes ∅ g 1 s.N:=by
  refine s.failure r (t.reg_rule L) (ι.comp ((fiberPoint L M).restrictScalars k)) ?_
  intro x hx
  change t.vertical q x = 0 at hx
  rw [t.diagonal q r ι h,hx,map_zero,map_zero]
end CoreActions
end FiberActions
section ConjugateDirections
open scoped TensorProduct
variable {M:Valid k A} {L K:Type*} [Field L] [Field K] [Algebra k L] [Algebra k K]
    {f:A →ₗ[k] L} {g:A →ₗ[k] K}
lemma map_matrix_nonzero {ι:Type*} (φ:L →+* K) {X:Matrix ι ι L} (hx:X ≠ 0) :
    X.map φ ≠ 0:=by
  intro he
  apply hx
  ext i j
  apply φ.injective
  rw [Matrix.zero_apply,map_zero]
  exact Matrix.ext_iff.mpr he i j
def pMat (χ:Fiber L M →ₐ[k] K):Matrix (Ix M) (Ix M) K :=
  Matrix.of fun i j => χ (chart L M i j)
def sMap (χ:Fiber L M →ₐ[k] K):L →+* K :=
  χ.toRingHom.comp (algebraMap L (Fiber L M))
lemma core_val_map (M:Valid k A):(cMat M).map (cAlg M).val = M.val.2:=rfl
set_option maxHeartbeats 800000 in
lemma point_inverse [Module.Finite k A] (χ:Fiber L M →ₐ[k] K) :
    ∃ Q:Matrix (Ix M) (Ix M) K,Q * pMat χ = 1 ∧ pMat χ * Q = 1:=by
  obtain ⟨Y,hY⟩:=core_inverse M
  have he:Y * cMat M = 1:=by
    have hm:(Y * cMat M).map (cAlg M).val = 1:=by
      rw [Matrix.map_mul,hY,core_val_map]
      exact left_inverse M
    ext i j
    have h:((1:Matrix (Ix M) (Ix M) (cAlg M)).map (cAlg M).val) = 1 :=
      Matrix.map_one (cAlg M).val (map_zero _) (map_one _)
    exact Matrix.ext_iff.mpr (hm.trans h.symm) i j
  let ψ:cAlg M →ₐ[k] K:=χ.comp Algebra.TensorProduct.includeRight
  have hq:Y.map ψ * pMat χ = 1:=by
    change Y.map ψ * (cMat M).map ψ = 1
    rw [← Matrix.map_mul,he,Matrix.map_one ψ (map_zero _) (map_one _)]
  exact ⟨_,hq,mul_eq_one_comm.mp hq⟩
namespace CoreActions
variable (t:CoreActions M) (q:Dirs (cAlg M) f)
    (r:Dirs (cAlg M) g)
lemma point_vertical (χ:Fiber L M →ₐ[k] K) (i j:Ix M) :
    χ (t.vertical q (chart L M i j)) =
      ((op f M).map (sMap χ) * pMat χ) i j:=by
  rw [t.vertical_entry,map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  let Mmat : Ix M → Ix M → A := fun i j => M.val.2 i j
  let Pmat : Ix M → Ix M → K := fun i l => sMap χ (f (M.val.2 i l))
  let Qmat : Ix M → Ix M → K := fun l j => χ (chart L M l j)
  change χ (f (Mmat i l) • chart L M l j) = Pmat i l * Qmat l j
  have hs:f (Mmat i l) • chart L M l j =
      algebraMap L (Fiber L M) (f (Mmat i l)) * chart L M l j:=by
    simp only [chart,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
      Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  rw [hs,map_mul]
  rfl
lemma point_horizontal (χ:Fiber L M →ₐ[k] K) (i j:Ix M) :
    AlgHom.liftEquiv k K (Fiber L M) K χ
      (r.action (t.reg L) (1 ⊗ₜ[k] chart L M i j)) =
    (pMat χ * op g M) i j:=by
  have h:=r.apply_sum (t.reg L) (fun l => M.val.2 l j) (fun l => chart L M i l)
    (chart L M i j) (fun b => t.reg_entry L b i j)
  rw [h,map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rewrite [map_smul,AlgHom.liftEquiv_tmul,one_smul,smul_eq_mul,mul_comm]
  rfl
lemma vertical_nonzero (hf:op f M ≠ 0)
    (χ:Fiber L M →ₐ[k] K) {Q:Matrix (Ix M) (Ix M) K}
    (hi:pMat χ * Q = 1):∃ a,χ (t.vertical q a) ≠ 0:=by
  by_contra! h
  have hz:(op f M).map (sMap χ) * pMat χ = 0 :=
    Matrix.ext fun i j => (t.point_vertical q χ i j).symm.trans (h _)
  apply map_matrix_nonzero (sMap χ) hf
  have he:=congrArg (fun x => x * Q) hz
  change (op f M).map (sMap χ) * pMat χ * Q = 0 * Q at he
  rwa [Matrix.mul_assoc,hi,Matrix.mul_one,Matrix.zero_mul] at he
lemma conjugate {p:ℕ} [CharP K p] [CharP L p] (hp:p.Prime)
    (hf:op f M ≠ 0) (hn:op f M ^ p = 0)
    (χ:Fiber L M →ₐ[k] K) {Q:Matrix (Ix M) (Ix M) K}
    (hi:Q * pMat χ = 1) (hj:pMat χ * Q = 1)
    (hk:∀ x ∈ t.invariants q,AlgHom.liftEquiv k K (Fiber L M) K χ
      (r.action (t.reg L) (1 ⊗ₜ[k] x)) = 0) :
    ∃ c:K,op g M = c • (Q * ((op f M).map (sMap χ) * pMat χ)):=by
  obtain ⟨a,ha⟩:=t.vertical_nonzero q hf χ hj
  obtain ⟨c,hc⟩:=(t.vertical_rule q).residual_after_extension
    (r.rule _ (t.reg_rule L)) hp (t.vertical_nil q hp hn) χ hk ha
  have he:pMat χ * op g M = c • ((op f M).map (sMap χ) * pMat χ):=by
    ext i j
    rw [← t.point_horizontal r χ,hc,t.point_vertical,Matrix.smul_apply,smul_eq_mul]
  exact ⟨c,by rw [← Matrix.mul_smul,← he,← Matrix.mul_assoc,hi,Matrix.one_mul]⟩
set_option maxHeartbeats 800000 in
lemma exceptional [IsAlgClosed K] [Module.Finite k A] [Module.Finite k L]
    {p:ℕ} [CharP k p] [CharP K p] [CharP L p] (hp:p.Prime)
    (hf:op f M ≠ 0) (hn:op f M ^ p = 0) (s:Submodel (t.reg L) (t.invariants q)) :
    ∃ u:Finset (Matrix (Ix M) (Ix M) K),∀ g:A →ₗ[k] K,
      Tangent (cAlg M) g → op g M ^ p = 0 → ¬ HasSlice g s.N →
        ∃ X ∈ u,∃ c:K,op g M = c • X:=by
  classical
  letI:Fintype (Fiber L M →ₐ[k] K):=Fintype.ofFinite _
  choose Q hQ using fun χ:Fiber L M →ₐ[k] K => point_inverse χ
  let F:=fun χ => Q χ * ((op f M).map (sMap χ) * pMat χ)
  refine ⟨Finset.univ.image F,fun g hg hz hs => ?_⟩
  obtain ⟨r⟩:=hg.directions
  have hN:op g s.N ^ p = 0:=t.nil_other (N:=s.N) r hp hz
    (Probe.supported_entries (s.supported (t.reg_supported L)))
  obtain ⟨χ,hχ⟩:=s.detect r hp ((t.vertical_rule q).power_constant hp)
    (t.reg_rule L) hN hs
  exact ⟨F χ,Finset.mem_image.mpr ⟨χ,Finset.mem_univ _,rfl⟩,
    t.conjugate q r hp hf hn χ (hQ χ).1 (hQ χ).2 hχ⟩
end CoreActions
end ConjugateDirections
section GeometricDirections
variable {K:Type*} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    {M:Valid k A} [Module.Finite k A]
lemma finite_field_of_definition (g:A →ₗ[k] K) :
    ∃ L:IntermediateField k K,Module.Finite k L ∧
      ∃ f:A →ₗ[k] L,∀ x,g x = L.val (f x):=by
  let b:=Module.finBasis k A
  let s:=Set.range fun i => g (b i)
  let L:=IntermediateField.adjoin k s
  have hs:s.Finite:=Set.finite_range _
  haveI:Finite s:=hs.to_subtype
  have hl:Module.Finite k L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hm (x:A):g x ∈ L:=by
    have he:=congrArg g (b.sum_repr x)
    rw [map_sum] at he
    rw [← he]
    refine L.toSubalgebra.sum_mem fun i _ => ?_
    rw [map_smul]
    exact L.toSubalgebra.smul_mem (IntermediateField.subset_adjoin k s (Set.mem_range_self i)) _
  exact ⟨L,hl,g.codRestrict L.toSubalgebra.toSubmodule hm,fun _ => rfl⟩
lemma descend_direction {L:Type*} [Field L] [Algebra k L] (ι:L →ₐ[k] K)
    {g:A →ₗ[k] K} {f:A →ₗ[k] L} (he:∀ x,g x = ι (f x))
    (hg:Tangent (cAlg M) g) (hz:op g M ≠ 0) {p:ℕ} (hn:op g M ^ p = 0) :
    Tangent (cAlg M) f ∧ op f M ≠ 0 ∧ op f M ^ p = 0:=by
  have hm:(op f M).map ι.toRingHom = op g M:=Matrix.ext fun i j => (he _).symm
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb
    apply ι.injective
    change ι (f (a * b)) = ι (f a * algebraMap k L (Coalgebra.counit (R:=k) b) + algebraMap k L (Coalgebra.counit (R:=k) a) * f b)
    rw [← he (a * b),hg a ha b hb]
    simp only [map_add,map_mul,ι.commutes,← he]
  · intro h
    apply hz
    rw [← hm,h,Matrix.map_zero ι.toRingHom (map_zero _)]
  · apply Matrix.map_injective ι.toRingHom.injective
    change (op f M ^ p).map ι.toRingHom = (0:Matrix (Ix M) (Ix M) L).map ι.toRingHom
    rw [Matrix.map_pow,hm,hn,Matrix.map_zero ι.toRingHom (map_zero _)]
variable [IsAlgClosed K] {p:ℕ} [CharP k p] [CharP K p]
set_option maxHeartbeats 800000 in
lemma direction_witness (hp:p.Prime)
    {g:A →ₗ[k] K} (hg:Tangent (cAlg M) g)
    (hz:op g M ≠ 0) (hn:op g M ^ p = 0) :
    ∃ (N:Valid k A) (u:Finset (Matrix (Ix M) (Ix M) K)),
      (coreProbe M).Supported (dAct N) ∧ ¬ Passes ∅ g 1 N ∧
      ∀ a:A →ₗ[k] K,Tangent (cAlg M) a → op a M ^ p = 0 → ¬ HasSlice a N →
        ∃ X ∈ u,∃ c:K,op a M = c • X:=by
  obtain ⟨L,hL,f,he⟩:=finite_field_of_definition g
  letI:Module.Finite k L:=hL
  letI:CharP L p:=CharP.of_ringHom_of_ne_zero (algebraMap k L) p hp.ne_zero
  obtain ⟨hf,hne,hpow⟩:=descend_direction L.val he hg hz hn
  obtain ⟨t⟩:=core_actions M
  obtain ⟨q⟩:=hf.directions
  obtain ⟨r⟩:=hg.directions
  obtain ⟨s⟩:=t.invariant_model q
  obtain ⟨u,hu⟩:=t.exceptional (K:=K) q hp hne hpow s
  exact ⟨s.N,u,s.supported (t.reg_supported L),t.diagonal_failure q r L.val he s,hu⟩
set_option maxHeartbeats 800000 in
theorem geometric_directions (M:Valid k A) (K:Type*) [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [CharP K p] (hp:p.Prime)
    (hft:TensorFinite k A) :
    ∃ u:Finset (Matrix (Ix M) (Ix M) K),∀ X ∈ tSpace K M,X ≠ 0 → X ^ p = 0 →
      ∃ Y ∈ u,∃ c:K,X = c • Y:=by
  classical
  let J:={g:A →ₗ[k] K // Tangent (cAlg M) g ∧ op g M ≠ 0 ∧ op g M ^ p = 0}
  choose N F hN using fun i:J =>
    direction_witness hp i.property.1 i.property.2.1 i.property.2.2
  obtain ⟨t,ht⟩:=relative_directions (d:=coreProbe M) hft
    (fun i:J => i.val) (fun i => i.property.1) N (fun i => (hN i).1)
      (fun i => (hN i).2.1)
  refine ⟨t.biUnion F,?_⟩
  rintro _ ⟨g,hg,rfl⟩ hz hn
  obtain ⟨j,hj,hs⟩:=ht ⟨g,hg,hz,hn⟩
  obtain ⟨Y,hy,c,hc⟩:=(hN j).2.2 g hg hn hs
  exact ⟨Y,Finset.mem_biUnion.mpr ⟨j,hj,hy⟩,c,hc⟩
lemma geometric_form (M:Valid k A) (K:Type*) [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [CharP K p] (hp:p.Prime)
    (hft:TensorFinite k A) :
    ∃ ℓ:Module.Dual K (Matrix (Ix M) (Ix M) K),
      ∀ X ∈ tSpace K M,X ^ p = 0 → ℓ X = 0 → X = 0:=by
  obtain ⟨u,hu⟩:=geometric_directions M K hp hft
  obtain ⟨ℓ,hℓ⟩:=avoid_vectors (K:=K) u
  refine ⟨ℓ,fun X hx hn hz => ?_⟩
  by_contra hne
  obtain ⟨Y,hy,c,rfl⟩:=hu X hx hne hn
  rw [map_smul,smul_eq_mul] at hz
  rcases mul_eq_zero.mp hz with hc | he
  · exact hne (by rw [hc,zero_smul])
  · exact hne (by rw [hℓ Y hy he,smul_zero])
lemma geometric_metabelian (M:Valid k A) (K:Type*) [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [CharP K p] (hp:p.Prime)
    (hft:TensorFinite k A) :
    ∀ x ∈ tSpace K M,∀ y ∈ tSpace K M,∀ z ∈ tSpace K M,
      ∀ w ∈ tSpace K M,Commute (Geometry.br x y) (Geometry.br z w):=by
  rcases isEmpty_or_nonempty (Ix M) with hi | hi
  · intro x _ y _ z _ w _
    exact Subsingleton.elim _ _
  haveI:Fact p.Prime:=⟨hp⟩
  obtain ⟨ℓ,hℓ⟩:=geometric_form M K hp hft
  exact Geometry.metabelian (tSpace K M) (fun _ => tangent_power hp)
    (fun _ hx _ hy => tangent_bracket hx hy) ℓ hℓ
end GeometricDirections
section TangentDescent
variable {K:Type*} [Field K] [Algebra k K] {M:Valid k A}
lemma tangent_base (K:Type*) [Field K] [Algebra k K]
    {X:Matrix (Ix M) (Ix M) k} (hx:X ∈ tSpace k M) :
    X.map (algebraMap k K) ∈ tSpace K M:=by
  obtain ⟨f,hf,rfl⟩:=hx
  refine ⟨(Algebra.ofId k K).toLinearMap.comp f,?_,rfl⟩
  intro a ha b hb
  change algebraMap k K (f (a * b)) = algebraMap k K (f a) * _ +
    _ * algebraMap k K (f b)
  rw [hf a ha b hb,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
    map_add,map_mul,map_mul]
lemma scalar_descent {ι:Type*} {X Y:Matrix ι ι k} (hx:X ≠ 0) {c:K}
    (he:Y.map (algebraMap k K) = c • X.map (algebraMap k K)) :
    ∃ a:k,Y = a • X:=by
  have hen:∃ i j,X i j ≠ 0:=by
    by_contra! h
    exact hx (Matrix.ext h)
  obtain ⟨i,j,hij⟩:=hen
  have hc:algebraMap k K (Y i j / X i j) = c:=by
    rw [map_div₀]
    apply (div_eq_iff (show algebraMap k K (X i j) ≠ 0 from
      fun h => hij ((algebraMap k K).injective (h.trans (map_zero _).symm)))).mpr
    exact Matrix.ext_iff.mpr he i j
  refine ⟨Y i j / X i j,?_⟩
  ext a b
  apply (algebraMap k K).injective
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,hc]
  exact Matrix.ext_iff.mpr he a b
variable [Module.Finite k A] {p:ℕ} [CharP k p]
lemma tangent_metabelian (M:Valid k A) (hp:p.Prime)
    (hft:TensorFinite k A) :
    ∀ x ∈ tSpace k M,∀ y ∈ tSpace k M,∀ z ∈ tSpace k M,
      ∀ w ∈ tSpace k M,Commute (Geometry.br x y) (Geometry.br z w):=by
  let K:=AlgebraicClosure k
  haveI:CharP K p:=CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.ne_zero
  intro x hx y hy z hz w hw
  have hc:=geometric_metabelian M K hp hft _ (tangent_base K hx) _ (tangent_base K hy)
    _ (tangent_base K hz) _ (tangent_base K hw)
  change Geometry.br x y * Geometry.br z w = Geometry.br z w * Geometry.br x y
  apply Matrix.map_injective (algebraMap k K).injective
  simp only [Geometry.br,Matrix.map_mul,Matrix.map_sub (algebraMap k K) (map_sub _)]
  exact hc.eq
set_option maxHeartbeats 800000 in
lemma tangent_proportional (hp:p.Prime) (hft:TensorFinite k A)
    {X Y:Matrix (Ix M) (Ix M) k} (hx:X ∈ tSpace k M)
    (hy:Y ∈ tSpace k M) (hne:X ≠ 0) (hn:X ^ p = 0) (hm:Y ^ p = 0)
    (hc:Commute X Y):∃ a:k,Y = a • X:=by
  rcases isEmpty_or_nonempty (Ix M) with hi | hi
  · exact (hne (Subsingleton.elim _ _)).elim
  let K:=AlgebraicClosure k
  haveI:CharP K p:=CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.ne_zero
  haveI:Fact p.Prime:=⟨hp⟩
  obtain ⟨ℓ,hℓ⟩:=geometric_form M K hp hft
  let x:=X.map (algebraMap k K)
  let y:=Y.map (algebraMap k K)
  have hnx:x ^ p = 0:=by
    unfold x
    rw [← Matrix.map_pow,hn,Matrix.map_zero (algebraMap k K) (map_zero _)]
  have hny:y ^ p = 0:=by
    unfold y
    rw [← Matrix.map_pow,hm,Matrix.map_zero (algebraMap k K) (map_zero _)]
  have he:ℓ x ≠ 0 :=
    fun h => map_matrix_nonzero (algebraMap k K) hne (hℓ _ (tangent_base K hx) hnx h)
  have hxy:Commute y x:=by
    change Y.map (algebraMap k K) * X.map (algebraMap k K) =
      X.map (algebraMap k K) * Y.map (algebraMap k K)
    rw [← Matrix.map_mul,← Matrix.map_mul,hc.eq]
  let c:=ℓ y / ℓ x
  apply scalar_descent (K:=K) (c:=c) hne
  apply sub_eq_zero.mp
  apply hℓ (y - c • x) ((tSpace K M).sub_mem (tangent_base K hy)
    ((tSpace K M).smul_mem c (tangent_base K hx)))
  · rw [sub_pow_char_of_commute p (hxy.smul_right c),smul_pow,hnx,hny,smul_zero,sub_zero]
  · rw [map_sub,map_smul,smul_eq_mul,show c * ℓ x = ℓ y from div_mul_cancel₀ _ he,sub_self]
end TangentDescent
section AdjointMatrices
open WithConv
def inverseMatrix (M:Valid k A):=M.val.2.map (HopfAlgebra.antipode k)
def coadj (M:Valid k A) (X:Matrix (Ix M) (Ix M) k) :=
  inverseMatrix M * X.map (algebraMap k A) * M.val.2
def NaturalSpace (M:Valid k A) (S:Submodule k (Matrix (Ix M) (Ix M) k)):Prop :=
  ∀ X ∈ S,∀ f:A →ₗ[k] k,(coadj M X).map f ∈ S
def logDerivative (E:Module.End k A):A →ₗ[k] A :=
  (LinearMap.mul' k A).comp
    ((TensorProduct.map (HopfAlgebra.antipode k) E).comp (Coalgebra.comul (R:=k)))
lemma logDerivative_sum (E:Module.End k A) {a:A} {ι:Type*}
    (d:Coalgebra.Repr k a ι) :
    logDerivative E a =
      ∑ i ∈ d.index,HopfAlgebra.antipode k (d.left i) * E (d.right i) :=
  d.convMul_apply (toConv (HopfAlgebra.antipode k)) (toConv E)
set_option maxHeartbeats 800000 in
lemma logDerivative_rule {C:Subalgebra k A} (hc:ClosedCoords C) {E:Module.End k A}
    (he:∀ a ∈ C,∀ b ∈ C,E (a * b) = E a * b + a * E b)
    {a b:A} (ha:a ∈ C) (hb:b ∈ C) :
    logDerivative E (a * b) = Coalgebra.counit (R:=k) b • logDerivative E a +
      Coalgebra.counit (R:=k) a • logDerivative E b:=by
  obtain ⟨ι,d,hd⟩:=hc a ha
  obtain ⟨κ,e,hg⟩:=hc b hb
  rw [logDerivative_sum E (d.mul e),logDerivative_sum E d,logDerivative_sum E e,
    Algebra.smul_def,Algebra.smul_def,← HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit e,
    ← HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit d]
  rw [mul_comm (∑ j ∈ e.index,HopfAlgebra.antipode k (e.left j) * e.right j),
    Finset.sum_mul_sum,Finset.sum_mul_sum]
  simp only [Coalgebra.Repr.mul_index,Coalgebra.Repr.mul_left,Coalgebra.Repr.mul_right,
    Finset.sum_product,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [HopfAlgebra.antipode_mul_distrib,he _ (hd i).2 _ (hg j).2]
  ring
lemma coadjoint_log {M:Valid k A} {f:Dist k A} {E:Module.End k A}
    (he:OppositeAction f E) :
    coadj M (op f.ofConv M) = M.val.2.map (logDerivative E):=by
  have hv:(op f.ofConv M).map (algebraMap k A) * M.val.2 = M.val.2.map E:=by
    ext i j
    let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
      ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
    rw [Matrix.mul_apply,Matrix.map_apply,opposite_sum he d]
    exact Finset.sum_congr rfl fun l _ => (Algebra.smul_def _ _).symm
  rw [coadj,Matrix.mul_assoc,hv]
  ext i j
  let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
    ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
  exact (logDerivative_sum E d).symm
lemma tangent_natural [Module.Finite k A] (M:Valid k A) :
    NaturalSpace M (tSpace k M):=by
  rintro _ ⟨f,hf,rfl⟩ g
  obtain ⟨E,he⟩:=opposite_exists (toConv f)
  have hv:coadj M (op f M) = M.val.2.map (logDerivative E):=coadjoint_log he
  rw [hv]
  refine ⟨g.comp (logDerivative E),?_,rfl⟩
  intro a ha b hb
  have he':∀ a ∈ cAlg M,∀ b ∈ cAlg M,E (a * b) = E a * b + a * E b :=
    fun _ ha _ hb => (coeff_closed M).opposite_rule he hf ha hb
  simp only [LinearMap.comp_apply,logDerivative_rule (coeff_closed M) he' ha hb,
    map_add,map_smul,smul_eq_mul,Algebra.algebraMap_self_apply]
  rw [mul_comm (Coalgebra.counit (R:=k) b)]
lemma expand_functional [Module.Finite k A] (f:A →ₗ[k] k) :
    ∃ (n:ℕ) (l r:Fin n → A →ₗ[k] k),∀ a b,f (a * b) = ∑ i,l i a * r i b:=by
  let e:=Module.finBasis k A
  refine ⟨Module.finrank k A,e.coord,fun i => f.comp (LinearMap.mulLeft k (e i)),
    fun a b => ?_⟩
  have h:=congrArg (fun x => f (x * b)) (e.sum_repr a)
  change f ((∑ i,e.repr a i • e i) * b) = f (a * b) at h
  rw [Finset.sum_mul,map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rewrite [smul_mul_assoc,map_smul]
  rfl
lemma expand_matrices {n:ℕ} {l r:Fin n → A →ₗ[k] k} {f:A →ₗ[k] k}
    (h:∀ a b,f (a * b) = ∑ i,l i a * r i b) {ι:Type*} [Fintype ι]
    (X Y:Matrix ι ι A) :
    (X * Y).map f = ∑ i,X.map (l i) * Y.map (r i):=by
  ext a b
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,h,Matrix.sum_apply]
  exact Finset.sum_comm
lemma expand_bracket [Module.Finite k A] {ι:Type*} [Fintype ι] [DecidableEq ι] (f:A →ₗ[k] k)
    (X Y:Matrix ι ι A) :
    ∃ (n:ℕ) (l r:Fin n → A →ₗ[k] k),
      (Geometry.br X Y).map f = ∑ i,Geometry.br (X.map (l i)) (Y.map (r i)):=by
  obtain ⟨n,l,r,h⟩:=expand_functional f
  have he (a b:A):f (a * b) = ∑ i,r i a * l i b:=by
    rw [mul_comm,h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨n,l,r,?_⟩
  simp only [Geometry.br,Matrix.map_sub f (map_sub _),expand_matrices h X Y,
    expand_matrices he Y X,Finset.sum_sub_distrib]
end AdjointMatrices
section AbelianPart
variable {M:Valid k A} {S:Submodule k (Matrix (Ix M) (Ix M) k)}
lemma inverseMatrix_right (M:Valid k A):M.val.2 * inverseMatrix M = 1:=right_inverse M
lemma inverseMatrix_left (M:Valid k A):inverseMatrix M * M.val.2 = 1:=left_inverse M
lemma inverseMatrix_map (M:Valid k A) :
    (inverseMatrix M).map (HopfAlgebra.antipodeAlgHom k A) = M.val.2:=by
  let a:=HopfAlgebra.antipodeAlgHom k A
  have he:(inverseMatrix M).map a * inverseMatrix M = 1:=by
    change (inverseMatrix M).map a * M.val.2.map a = 1
    rw [← Matrix.map_mul,inverseMatrix_left,Matrix.map_one a (map_zero _) (map_one _)]
  exact left_inv_eq_right_inv he (inverseMatrix_left M)
lemma NaturalSpace.forward (h:NaturalSpace M S) {X:Matrix (Ix M) (Ix M) k}
    (hx:X ∈ S) (f:A →ₗ[k] k) :
    (M.val.2 * X.map (algebraMap k A) * inverseMatrix M).map f ∈ S:=by
  let a:=HopfAlgebra.antipodeAlgHom k A
  have he:(X.map (algebraMap k A)).map a = X.map (algebraMap k A) :=
    Matrix.ext fun _ _ => a.commutes _
  have hv:=h _ hx (f.comp (HopfAlgebra.antipode k))
  change ((coadj M X).map a).map f ∈ S at hv
  rw [coadj,Matrix.map_mul (f:=a),Matrix.map_mul (f:=a),inverseMatrix_map,he] at hv
  exact hv
lemma coadjoint_add (X Y:Matrix (Ix M) (Ix M) k) :
    coadj M (X + Y) = coadj M X + coadj M Y:=by
  simp only [coadj,Matrix.map_add (algebraMap k A) (map_add _),Matrix.mul_add,Matrix.add_mul]
lemma coadjoint_scale (X:Matrix (Ix M) (Ix M) k) (c:k) :
    coadj M (c • X) = c • coadj M X:=by
  have h (b:k):algebraMap k A (c • b) = c • algebraMap k A b:=by
    rw [smul_eq_mul,map_mul,Algebra.smul_def]
  simp only [coadj,Matrix.map_smul (algebraMap k A) _ h,Matrix.mul_smul,Matrix.smul_mul]
lemma coadjoint_mul (X Y:Matrix (Ix M) (Ix M) k) :
    coadj M (X * Y) = coadj M X * coadj M Y:=by
  unfold coadj
  rw [Matrix.map_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M.val.2 (inverseMatrix M),inverseMatrix_right,Matrix.one_mul]
lemma coadjoint_br (X Y:Matrix (Ix M) (Ix M) k) :
    coadj M (Geometry.br X Y) = Geometry.br (coadj M X) (coadj M Y):=by
  have hs (x y:Matrix (Ix M) (Ix M) k) :
      coadj M (x - y) = coadj M x - coadj M y:=by
    simp only [coadj,Matrix.map_sub (algebraMap k A) (map_sub _),
      Matrix.mul_sub,Matrix.sub_mul]
  rewrite [Geometry.br,hs,coadjoint_mul,coadjoint_mul]
  rfl
def bracketSet (S:Submodule k (Matrix (Ix M) (Ix M) k)) :
    Set (Matrix (Ix M) (Ix M) k) :=
  {x | ∃ y ∈ S,∃ z ∈ S,Geometry.br y z = x}
set_option maxHeartbeats 800000 in
lemma NaturalSpace.derived [Module.Finite k A] (h:NaturalSpace M S) :
    NaturalSpace M (Submodule.span k (bracketSet (M:=M) S)):=by
  intro X hx f
  let D:=Submodule.span k (bracketSet (M:=M) S)
  refine Submodule.span_induction (p:=fun x _ => (coadj M x).map f ∈ D)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨n,l,r,he⟩:=expand_bracket f (coadj M x) (coadj M y)
    rw [coadjoint_br,he]
    exact D.sum_mem fun i _ =>
      Submodule.subset_span ⟨_,h _ hx (l i),_,h _ hy (r i),rfl⟩
  · rw [coadj,Matrix.map_zero (algebraMap k A) (map_zero _),Matrix.mul_zero,
      Matrix.zero_mul,Matrix.map_zero f (map_zero _)]
    exact D.zero_mem
  · intro x y _ _ hu hv
    rw [coadjoint_add,Matrix.map_add f (map_add _)]
    exact D.add_mem hu hv
  · intro c x _ hu
    rw [coadjoint_scale,Matrix.map_smul f c (map_smul f c)]
    exact D.smul_mem c hu
set_option maxHeartbeats 800000 in
lemma natural_abelian [Module.Finite k A] {p:ℕ} [CharP k p] (hp:p.Prime)
    (hft:TensorFinite k A) (hne:tSpace k M ≠ ⊥) :
    ∃ S:Submodule k (Matrix (Ix M) (Ix M) k),S ≠ ⊥ ∧ S ≤ tSpace k M ∧
      NaturalSpace M S ∧ Geometry.commuting S:=by
  let G:=tSpace k M
  by_cases hc:Geometry.commuting G
  · exact ⟨G,hne,le_rfl,tangent_natural M,hc⟩
  let D:=Submodule.span k (bracketSet (M:=M) G)
  have hd:D ≠ ⊥:=by
    intro he
    apply hc
    intro x hx y hy
    have hm:Geometry.br x y ∈ D:=Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
    rw [he,Submodule.mem_bot] at hm
    exact Geometry.br_zero.mp hm
  refine ⟨D,hd,Submodule.span_le.mpr ?_,(tangent_natural M).derived,
    Geometry.commute_span ?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact tangent_bracket hx hy
  · rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨z,hz,w,hw,rfl⟩
    exact tangent_metabelian M hp hft x hx y hy z hz w hw
end AbelianPart
section MovingOperators
variable {M:Valid k A} {S:Submodule k (Matrix (Ix M) (Ix M) k)}
lemma extract_left (M:Valid k A) (X:Matrix (Ix M) (Ix M) k) (f:Dist k A) :
    (X.map (algebraMap k A) * M.val.2).map f.ofConv = X * op f.ofConv M:=by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,← Algebra.smul_def,map_smul,
    smul_eq_mul,op]
lemma extract_right (M:Valid k A) (X:Matrix (Ix M) (Ix M) k) (f:Dist k A) :
    (M.val.2 * X.map (algebraMap k A)).map f.ofConv = op f.ofConv M * X:=by
  ext i j
  rw [Matrix.map_apply,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rewrite [Matrix.map_apply,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rfl
lemma NaturalSpace.move_left [Module.Finite k A] (h:NaturalSpace M S)
    {X:Matrix (Ix M) (Ix M) k} (hx:X ∈ S) (f:Dist k A) :
    ∃ (n:ℕ) (b:Fin n → Dist k A) (Z:Fin n → Matrix (Ix M) (Ix M) k),
      (∀ i,Z i ∈ S) ∧ X * op f.ofConv M = ∑ i,op (b i).ofConv M * Z i:=by
  obtain ⟨n,l,r,he⟩:=expand_functional f.ofConv
  refine ⟨n,fun i => WithConv.toConv (l i),fun i => (coadj M X).map (r i),
    fun i => h X hx (r i),?_⟩
  have heq:X.map (algebraMap k A) * M.val.2 = M.val.2 * coadj M X:=by
    rw [coadj,← Matrix.mul_assoc,← Matrix.mul_assoc,inverseMatrix_right,Matrix.one_mul]
  rewrite [← extract_left,heq,expand_matrices he]
  rfl
lemma NaturalSpace.move_right [Module.Finite k A] (h:NaturalSpace M S)
    {X:Matrix (Ix M) (Ix M) k} (hx:X ∈ S) (f:Dist k A) :
    ∃ (n:ℕ) (b:Fin n → Dist k A) (Z:Fin n → Matrix (Ix M) (Ix M) k),
      (∀ i,Z i ∈ S) ∧ op f.ofConv M * X = ∑ i,Z i * op (b i).ofConv M:=by
  let V:=M.val.2 * X.map (algebraMap k A) * inverseMatrix M
  obtain ⟨n,l,r,he⟩:=expand_functional f.ofConv
  refine ⟨n,fun i => WithConv.toConv (r i),fun i => V.map (l i),
    fun i => h.forward hx (l i),?_⟩
  have heq:M.val.2 * X.map (algebraMap k A) = V * M.val.2:=by
    unfold V
    rw [Matrix.mul_assoc,inverseMatrix_left,Matrix.mul_one]
  rewrite [← extract_right,heq,expand_matrices he]
  rfl
end MovingOperators
section CocycleActions
variable {T:Type*} [AddCommGroup T] [Module k T] [Module (Dist k A) T]
    [IsScalarTower k (Dist k A) T] {d:Dist k A →ₗ[k] T}
noncomputable def extOp (d:Dist k A →ₗ[k] T) (b:Dist k A):Module.End k (T × k) where
  toFun x:=(b • x.1 + x.2 • d b,b 1 * x.2)
  map_add':=by
    intro x y
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,smul_add,add_smul]
      abel
    · simp only [Prod.snd_add,mul_add]
  map_smul':=by
    intro c x
    apply Prod.ext
    · change b • c • x.1 + (c * x.2) • d b = c • (b • x.1 + x.2 • d b)
      rw [smul_comm b,smul_add,mul_smul]
    · exact mul_left_comm _ _ _
lemma extension_apply (b:Dist k A) (x:T × k) :
    extOp d b x = (b • x.1 + x.2 • d b,b 1 * x.2):=rfl
lemma cocycle_zero (hd:cocycle d):d 1 = 0:=by
  have h:=hd 1 1
  rw [one_mul,one_smul,dist_one,Bialgebra.counit_one,one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
set_option maxHeartbeats 1000000 in
lemma extension_action (hd:cocycle d) :
    ∃ ρ:Dist k A →ₐ[k] Module.End k (T × k),∀ b,ρ b = extOp d b:=by
  let F:Dist k A →ₗ[k] Module.End k (T × k) :=
    { toFun:=extOp d
      map_add':=by
        intro a b
        apply LinearMap.ext
        intro x
        rw [LinearMap.add_apply,extension_apply,extension_apply,extension_apply,
          add_smul,map_add,smul_add,dist_add_at,add_mul]
        apply Prod.ext
        · simp only [Prod.fst_add]
          abel
        · rfl
      map_smul':=by
        intro c b
        apply LinearMap.ext
        intro x
        change extOp d (c • b) x = c • extOp d b x
        rw [extension_apply,extension_apply,dist_scale_at,map_smul,smul_assoc]
        apply Prod.ext
        · change c • b • x.1 + x.2 • c • d b = c • (b • x.1 + x.2 • d b)
          rw [smul_comm x.2,smul_add]
        · exact mul_assoc _ _ _ }
  refine ⟨AlgHom.ofLinearMap F ?_ ?_,fun _ => rfl⟩
  · apply LinearMap.ext
    intro x
    change extOp d 1 x = x
    rw [extension_apply,one_smul,cocycle_zero hd,smul_zero,add_zero,
      dist_one,Bialgebra.counit_one,one_mul]
  · intro f g
    apply LinearMap.ext
    intro x
    change extOp d (f * g) x = extOp d f (extOp d g x)
    have he:(f * g) 1 = f 1 * g 1:=map_mul (augmentation k A) f g
    rw [extension_apply,extension_apply,extension_apply,hd f g,he]
    apply Prod.ext
    · change (f * g) • x.1 + x.2 • (f • d g + g 1 • d f) =
        f • (g • x.1 + x.2 • d g) + (g 1 * x.2) • d f
      rw [mul_smul,smul_add,smul_add,smul_comm f x.2,mul_smul,smul_comm (g 1) x.2]
      abel
    · exact mul_assoc _ _ _
structure ExtensionModel (d:Dist k A →ₗ[k] T) where
  M:Valid k A
  act:Matrix (Ix M) (Ix M) k ≃ₐ[k] Module.End k (T × k)
  apply:∀ b:Dist k A,act (op b.ofConv M) = extOp d b
  basis:(T × k) ≃ₗ[k] Vec M
  basis_eq:∀ b x,dAct M b (basis x) = basis (extOp d b x)
lemma extension_model [Module.Finite k T] [Module.Finite k A] (hd:cocycle d) :
    Nonempty (ExtensionModel d):=by
  obtain ⟨ρ,hρ⟩:=extension_action hd
  obtain ⟨M,e,he⟩:=dist_model ρ
  let θ:Matrix (Ix M) (Ix M) k ≃ₐ[k] Module.End k (T × k) :=
    Matrix.toLinAlgEquiv'.trans (e.symm.conjAlgEquiv k)
  refine ⟨⟨M,θ,?_,e,fun b x => (he b x).trans (by rw [hρ])⟩⟩
  intro b
  apply LinearMap.ext
  intro x
  change e.symm (Matrix.toLin' (op b.ofConv M) (e x)) = extOp d b x
  rw [he,LinearEquiv.symm_apply_apply,hρ]
lemma principal_of_vector {x:T × k} (hx:x.2 ≠ 0)
    (h:∀ b:Dist k A,extOp d b x = b 1 • x) :
    principalCocycle d:=by
  refine ⟨x.2⁻¹ • x.1,fun b => ?_⟩
  have he:b • x.1 + x.2 • d b = b 1 • x.1:=congrArg Prod.fst (h b)
  have hh:=eq_sub_of_add_eq' he
  calc
    d b = x.2⁻¹ • (x.2 • d b):=(inv_smul_smul₀ hx _).symm
    _ = _:=by rw [hh,smul_sub,smul_comm x.2⁻¹ (b 1),smul_comm b x.2⁻¹]
namespace ExtensionModel
variable (m:ExtensionModel d)
lemma entry (b:Dist k A) (x:T × k) :
    m.act (op b.ofConv m.M) x = (b • x.1 + x.2 • d b,b 1 * x.2):=by
  rewrite [m.apply]
  rfl
lemma image {X:Matrix (Ix m.M) (Ix m.M) k} (hx:X ∈ tSpace k m.M)
    (x:T × k):(m.act X x).2 = 0:=by
  obtain ⟨f,hf,rfl⟩:=hx
  have h:=m.entry (WithConv.toConv f) x
  change m.act (op f m.M) x = (_,f 1 * x.2) at h
  rw [h,hf.one,zero_mul]
lemma nontrivial (hn:¬ principalCocycle d) :
    ∃ i j,m.M.val.2 i j ≠ algebraMap k A (Coalgebra.counit (R:=k) (m.M.val.2 i j)):=by
  by_contra! he
  apply hn
  refine ⟨0,fun f => ?_⟩
  have hop:op f.ofConv m.M = f 1 • (1:Matrix (Ix m.M) (Ix m.M) k):=by
    ext i j
    change f.ofConv (m.M.val.2 i j) = _
    rw [he i j,Algebra.algebraMap_eq_smul_one,map_smul,m.M.property.1,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  have hv:=m.entry f (0,1)
  rw [hop,map_smul m.act,map_one m.act,LinearMap.smul_apply,Module.End.one_apply] at hv
  have hh:f 1 • (0:T) = f • (0:T) + (1:k) • d f:=congrArg Prod.fst hv
  rw [smul_zero,smul_zero,one_smul,zero_add] at hh
  rw [smul_zero,smul_zero,sub_zero,hh]
end ExtensionModel
end CocycleActions
section ExtensionKernels
namespace ExtensionModel
variable {T:Type*} [AddCommGroup T] [Module k T] [Module (Dist k A) T]
    [IsScalarTower k (Dist k A) T] {d:Dist k A →ₗ[k] T} (m:ExtensionModel d)
def fixed (S:Submodule k (Matrix (Ix m.M) (Ix m.M) k)) (x:T × k):Prop :=
  ∀ X ∈ S,m.act X x = 0
variable {S:Submodule k (Matrix (Ix m.M) (Ix m.M) k)}
lemma fixed_exists [Module.Finite k T] (hs:S ≤ tSpace k m.M)
    (hc:Geometry.commuting S):∃ x:T × k,x ≠ 0 ∧ m.fixed S x:=by
  let U:=LinearMap.ker (LinearMap.snd k T k)
  have hu:U ≠ ⊤:=by
    intro h
    have hm:((0,1):T × k) ∈ U:=h.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1:k) = 0 from hm)
  let R:={F:Module.End k (T × k) | ∃ X ∈ S,m.act X = F}
  have hr:∀ F ∈ R,∀ G ∈ R,Commute F G:=by
    rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
    change m.act X * m.act Y = m.act Y * m.act X
    rw [← map_mul,← map_mul,(hc X hx Y hy).eq]
  have hi:∀ F ∈ R,∀ x,F x ∈ U:=by
    rintro _ ⟨X,hx,rfl⟩ x
    exact m.image (hs hx) x
  obtain ⟨x,hx,he⟩:=kernel_of_proper_range U hu hr hi
  exact ⟨x,hx,fun X hX => he _ ⟨X,hX,rfl⟩⟩
lemma fixed_stable [Module.Finite k A] (hs:NaturalSpace m.M S)
    {x:T × k} (hx:m.fixed S x) (f:Dist k A) :
    m.fixed S (extOp d f x):=by
  intro X hX
  obtain ⟨n,b,Z,hZ,he⟩:=hs.move_left hX f
  rw [← m.apply f,← Module.End.mul_apply,← map_mul,he,map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul,Module.End.mul_apply,hx _ (hZ i),map_zero]
lemma fixed_target [Module.Finite k A] [Module.Finite k T] (hn:¬ principalCocycle d)
    (hs:S ≤ tSpace k m.M) (h:NaturalSpace m.M S) (hc:Geometry.commuting S) :
    ∃ z:T,z ≠ 0 ∧ m.fixed S (z,0):=by
  obtain ⟨x,hne,hx⟩:=m.fixed_exists hs hc
  have aux (y:T × k) (hy:y ≠ 0) (hy':m.fixed S y) (hz:y.2 = 0) :
      ∃ z:T,z ≠ 0 ∧ m.fixed S (z,0):=by
    have he:(y.1,0) = y:=Prod.ext rfl hz.symm
    exact ⟨y.1,fun h => hy (Prod.ext h hz),he.symm ▸ hy'⟩
  by_cases hz:x.2 = 0
  · exact aux x hne hx hz
  have hdiff:∃ b:Dist k A,extOp d b x ≠ b 1 • x:=by
    by_contra! he
    exact hn (principal_of_vector hz he)
  obtain ⟨b,hb⟩:=hdiff
  refine aux _ (sub_ne_zero.mpr hb) ?_ ?_
  · intro X hX
    rw [map_sub,m.fixed_stable h hx b X hX,map_smul,hx X hX,smul_zero,sub_zero]
  · change b 1 * x.2 - b 1 * x.2 = 0
    exact sub_self _
lemma fixed_all [Module.Finite k A] [Module.Finite k T] [IsSimpleModule (Dist k A) T]
    (hn:¬ principalCocycle d) (hs:S ≤ tSpace k m.M)
    (h:NaturalSpace m.M S) (hc:Geometry.commuting S) (x:T × k) (hx:x.2 = 0) :
    m.fixed S x:=by
  obtain ⟨z,hz,he⟩:=m.fixed_target hn hs h hc
  obtain ⟨f,hf⟩:=IsSimpleModule.toSpanSingleton_surjective (Dist k A) hz x.1
  change f • z = x.1 at hf
  have hv:extOp d f (z,0) = x:=by
    rw [extension_apply]
    apply Prod.ext
    · change f • z + (0:k) • d f = x.1
      rw [zero_smul,add_zero,hf]
    · exact (mul_zero _).trans hx.symm
  exact hv ▸ m.fixed_stable h he f
lemma factor {X:Matrix (Ix m.M) (Ix m.M) k}
    (h:∀ x:T × k,x.2 = 0 → m.act X x = 0) (y:T × k) :
    m.act X y = y.2 • m.act X (0,1):=by
  have he:=h (y - y.2 • (0,1)) (by
    change y.2 - y.2 * 1 = 0
    rw [mul_one,sub_self])
  rwa [map_sub,map_smul,sub_eq_zero] at he
set_option maxHeartbeats 1000000 in
lemma scalar_target [Module.Finite k A] [IsSimpleModule (Dist k A) T]
    (hs:S ≤ tSpace k m.M) (h:NaturalSpace m.M S)
    (hz:∀ x:T × k,x.2 = 0 → m.fixed S x)
    {X:Matrix (Ix m.M) (Ix m.M) k} (hx:X ∈ S) (hne:X ≠ 0)
    (hline:∀ Y ∈ S,∃ a:k,Y = a • X):Module.finrank k T = 1:=by
  let e:T × k:=(0,1)
  let z:=m.act X e
  have hz0:z.2 = 0:=m.image (hs hx) _
  have hz1:z.1 ≠ 0:=by
    intro he
    have hzero:m.act X e = 0:=Prod.ext he hz0
    apply hne
    apply m.act.injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    rw [m.factor (fun v hv => hz v hv X hx),hzero,smul_zero,LinearMap.zero_apply]
  apply (finrank_eq_one_iff_of_nonzero' z.1 hz1).mpr
  intro y
  obtain ⟨f,hf⟩:=IsSimpleModule.toSpanSingleton_surjective (Dist k A) hz1 y
  change f • z.1 = y at hf
  obtain ⟨n,b,Z,hZ,he⟩:=h.move_right hx f
  choose c hc using fun i => hline (Z i) (hZ i)
  let a:=∑ i,c i * b i 1
  have hsum:m.act (op f.ofConv m.M) z = a • z:=by
    change m.act (op f.ofConv m.M) (m.act X e) = _
    rw [← Module.End.mul_apply,← map_mul,he,map_sum,LinearMap.sum_apply]
    unfold a
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,Module.End.mul_apply,hc i,map_smul,LinearMap.smul_apply,
      m.factor (fun v hv => hz v hv X hx),m.entry (b i)]
    change c i • ((b i 1 * 1) • z) = (c i * b i 1) • z
    rw [mul_one,mul_smul]
  have hfirst:f • z.1 + z.2 • d f = a • z.1:=by
    rw [m.entry] at hsum
    exact congrArg Prod.fst hsum
  rw [hz0,zero_smul,add_zero,hf] at hfirst
  exact ⟨a,hfirst.symm⟩
set_option maxHeartbeats 800000 in
lemma dimension_one [Module.Finite k A] [Module.Finite k T] [IsSimpleModule (Dist k A) T]
    {p:ℕ} [CharP k p] (hp:p.Prime)
    (hft:TensorFinite k A) (hn:¬ principalCocycle d)
    (hg:tSpace k m.M ≠ ⊥):Module.finrank k T = 1:=by
  obtain ⟨S,hs,hle,h,hc⟩:=natural_abelian hp hft hg
  have hz:=m.fixed_all hn hle h hc
  have hn' (X) (hx:X ∈ S):X ^ p = 0:=by
    apply pow_eq_zero_of_le hp.two_le
    rw [pow_two]
    apply m.act.injective
    rw [map_mul,map_zero]
    apply LinearMap.ext
    intro x
    exact hz _ (m.image (hle hx) x) X hx
  obtain ⟨X,hx,hne⟩:=(Submodule.ne_bot_iff S).mp hs
  exact m.scalar_target hle h hz hx hne fun Y hy =>
    tangent_proportional hp hft (hle hx) (hle hy) hne (hn' _ hx) (hn' _ hy) (hc X hx Y hy)
end ExtensionModel
end ExtensionKernels
section ConnectedTangent
variable {M:Valid k A}
def origin (M:Valid k A):cAlg M →ₐ[k] k :=
  (Bialgebra.counitAlgHom k A).comp (cAlg M).val
lemma origin_sub (M:Valid k A) (x:cAlg M) :
    x - origin M x • (1:cAlg M) ∈ RingHom.ker (origin M):=by
  rw [RingHom.mem_ker,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
lemma tangent_ext {f:A →ₗ[k] k} (hf:Tangent (cAlg M) f) (hz:op f M = 0)
    {a:A} (ha:a ∈ cAlg M):f a = 0:=by
  unfold cAlg at ha
  refine Algebra.adjoin_induction (p:=fun t _ => f t = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,j,rfl⟩
    exact Matrix.ext_iff.mpr hz i j
  · intro c
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hf.one,smul_zero]
  · intro a b _ _ ha hb
    rw [map_add,ha,hb,add_zero]
  · intro a b ha hb ea eb
    rw [hf a ha b hb,ea,eb,zero_mul,mul_zero,add_zero]
set_option maxHeartbeats 1000000 in
lemma cotangent (M:Valid k A) (h:tSpace k M = ⊥) :
    RingHom.ker (origin M) ≤ RingHom.ker (origin M) * RingHom.ker (origin M):=by
  let J:=RingHom.ker (origin M)
  let L:=(J * J).restrictScalars k
  by_contra hne
  obtain ⟨x,hx,hx'⟩:=SetLike.not_le_iff_exists.mp hne
  obtain ⟨φ,hφ,hL⟩:=Submodule.exists_dual_map_eq_bot_of_notMem
    (p:=L) (x:=x) hx' inferInstance
  have hzero (y:cAlg M) (hy:y ∈ J * J):φ y = 0:=by
    have hm:φ y ∈ L.map φ:=⟨y,hy,rfl⟩
    rw [hL] at hm
    exact hm
  let θ:(cAlg M).toSubmodule →ₗ[k] k :=
    φ - φ 1 • (origin M).toLinearMap
  obtain ⟨f,hf⟩:=θ.exists_extend
  have he (a:cAlg M):f a.val = φ a - φ 1 * origin M a :=
    DFunLike.congr_fun hf a
  have ht:Tangent (cAlg M) f:=by
    intro a ha b hb
    let u:cAlg M:=⟨a,ha⟩
    let v:cAlg M:=⟨b,hb⟩
    have hp:=hzero _ (Ideal.mul_mem_mul (origin_sub M u) (origin_sub M v))
    rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      smul_mul_assoc,one_mul,map_sub,map_sub,map_sub,map_smul,map_smul,
      map_smul,map_smul] at hp
    simp only [smul_eq_mul] at hp
    change f (u * v).val = f u.val * algebraMap k k (origin M v) +
      algebraMap k k (origin M u) * f v.val
    rw [he,he,he,map_mul (origin M),Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply]
    linear_combination hp
  have hop:op f M = 0:=by
    have hm:op f M ∈ tSpace k M:=⟨f,ht,rfl⟩
    rwa [h,Submodule.mem_bot] at hm
  have hh:=he x
  rw [tangent_ext ht hop x.property,show origin M x = 0 from hx,mul_zero,sub_zero] at hh
  exact hφ hh.symm
variable [Module.Finite k A]
lemma etale_origin (M:Valid k A) (h:tSpace k M = ⊥) :
    ∃ e ∈ cAlg M,Coalgebra.counit (R:=k) e = 1 ∧
      ∀ a ∈ cAlg M,e * a = Coalgebra.counit (R:=k) a • e:=by
  let J:=RingHom.ker (origin M)
  letI:IsNoetherianRing (cAlg M):=IsNoetherianRing.of_finite k _
  obtain ⟨e,he,hv⟩:=Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    J J (IsNoetherian.noetherian J) (cotangent M h)
  have hq:origin M e = 1:=by
    change e - 1 ∈ RingHom.ker (origin M) at he
    rwa [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at he
  refine ⟨e.val,e.property,hq,fun a ha => ?_⟩
  have hz:=hv _ (origin_sub M ⟨a,ha⟩)
  rw [smul_eq_mul,mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at hz
  exact congrArg Subtype.val hz
end ConnectedTangent
section GroupValuedPoints
open WithConv
abbrev Maps (k:Type*) [Field k] (A:Type*) [CommRing A] [Algebra k A]
    (B:Type*) [CommRing B] [Algebra k B]:=WithConv (A →ₐ[k] B)
abbrev Points (k:Type*) [Field k] (A:Type*) [CommRing A] [HopfAlgebra k A]
    (B:Type*) [CommRing B] [Algebra k B]:=(Maps k A B)ˣ
variable {B D:Type*} [CommRing B] [CommRing D] [Algebra k B] [Algebra k D]
lemma point_unit_eval (a:A) :
    (1:Maps k A B) a = algebraMap k B (Coalgebra.counit (R:=k) a):=rfl
lemma point_mul_eval (f g:Maps k A B) {a:A} {ι:Type*} (d:Coalgebra.Repr k a ι) :
    (f * g) a = ∑ i ∈ d.index,f (d.left i) * g (d.right i) :=
  d.convMul_apply (toConv f.ofConv.toLinearMap) (toConv g.ofConv.toLinearMap)
set_option maxHeartbeats 800000 in
lemma point_unit (f:A →ₐ[k] B):IsUnit (toConv f):=by
  let g:=toConv (f.comp (HopfAlgebra.antipodeAlgHom k A))
  refine isUnit_iff_exists.mpr ⟨g,?_,?_⟩
  · apply WithConv.ext
    apply AlgHom.ext
    intro a
    let d:=Coalgebra.Repr.arbitrary k a
    have he:=congrArg f (HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit d)
    rw [map_sum,f.commutes] at he
    change (toConv f * g) a = (1:Maps k A B) a
    rw [point_mul_eval _ _ d,point_unit_eval,← he]
    exact Finset.sum_congr rfl fun i _ => (map_mul f _ _).symm
  · apply WithConv.ext
    apply AlgHom.ext
    intro a
    let d:=Coalgebra.Repr.arbitrary k a
    have he:=congrArg f (HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit d)
    rw [map_sum,f.commutes] at he
    change (g * toConv f) a = (1:Maps k A B) a
    rw [point_mul_eval _ _ d,point_unit_eval,← he]
    exact Finset.sum_congr rfl fun i _ => (map_mul f _ _).symm
lemma point_surj (f:A →ₐ[k] B):∃ g:Points k A B,g.val.ofConv = f:=by
  obtain ⟨g,hg⟩:=point_unit f
  exact ⟨g,congrArg WithConv.ofConv hg⟩
instance points_finite [Module.Finite k A] [IsDomain B]:Finite (Points k A B) :=
  Finite.of_injective (fun g:Points k A B => g.val.ofConv)
    (fun _ _ h => Units.ext (WithConv.ext h))
def pointsPost (A:Type*) [CommRing A] [HopfAlgebra k A] (φ:B →ₐ[k] D) :
    Maps k A B →* Maps k A D where
  toFun f:=toConv (φ.comp f.ofConv)
  map_one':=by
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    exact φ.commutes _
  map_mul' f g:=WithConv.ext (AlgHom.comp_convMul_distrib φ f g)
def atPoint (M:Valid k A) (g:Maps k A B):=M.val.2.map g.ofConv
lemma atPoint_one (M:Valid k A):atPoint M (1:Maps k A B) = 1:=by
  ext i j
  change (1:Maps k A B) (M.val.2 i j) = _
  rw [point_unit_eval,M.property.1,apply_ite (algebraMap k B),map_one,
    map_zero,Matrix.one_apply]
lemma atPoint_mul (M:Valid k A) (g h:Maps k A B) :
    atPoint M (g * h) = atPoint M g * atPoint M h:=by
  ext i j
  let d:Coalgebra.Repr k (M.val.2 i j) (Ix M) :=
    ⟨Finset.univ,fun l => M.val.2 i l,fun l => M.val.2 l j,(M.property.2 i j).symm⟩
  exact point_mul_eval g h d
def pointRep (M:Valid k A) (B:Type*) [CommRing B] [Algebra k B] :
    Points k A B →* Matrix (Ix M) (Ix M) B where
  toFun g:=atPoint M g.val
  map_one':=atPoint_one M
  map_mul' g h:=atPoint_mul M g.val h.val
lemma point_nil [Module.Finite k A] {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    {a:A} (h:∀ g:Points k A K,g.val a = 0):IsNilpotent a:=by
  apply nilpotent_iff_mem_prime.mpr
  intro I hi
  letI:I.IsPrime:=hi
  haveI:IsArtinianRing A:=IsArtinianRing.of_finite k A
  letI:I.IsMaximal:=hi.isMaximal'
  letI:=Ideal.Quotient.field I
  let q:A ⧸ I →ₐ[k] K:=IsAlgClosed.lift
  obtain ⟨g,hg⟩:=point_surj (q.comp (Ideal.Quotient.mkₐ k I))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply q.injective
  rw [map_zero]
  have he:=h g
  rw [hg] at he
  exact he
set_option maxHeartbeats 800000 in
lemma nil_group_char [Module.Finite k A] {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    {p:ℕ} [CharP K p] (hp:p.Prime) (hg:IsPGroup p (Points k A K))
    {a:A} (ha:IsGroupLikeElem k a):IsNilpotent (a - 1):=by
  haveI:Fact p.Prime:=⟨hp⟩
  apply point_nil (k:=k) (A:=A) (K:=K)
  intro g
  have h (n:ℕ):(g ^ n).val a = g.val a ^ n:=by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      change (1:Maps k A K) a = _
      rw [point_unit_eval,ha.counit_eq_one,map_one]
    | succ n ih =>
      rw [pow_succ,Units.val_mul,AlgHom.convMul_apply,ha.comul_eq_tmul_self,
        Algebra.TensorProduct.lift_tmul,ih,pow_succ]
  obtain ⟨m,hm⟩:=hg g
  have he:=h (p ^ m)
  rw [hm] at he
  change (1:Maps k A K) a = _ at he
  rw [point_unit_eval,ha.counit_eq_one,map_one] at he
  apply iterateFrobenius_inj K p m
  rw [iterateFrobenius_def,iterateFrobenius_def,map_sub,map_one,sub_pow_char_pow,
    ← he,one_pow,sub_self,zero_pow (pow_pos hp.pos _).ne']
end GroupValuedPoints
section FixedVectors
variable {G K V:Type*} [Group G] [Finite G] [Field K] [AddCommGroup V] [Module K V]
    {p:ℕ}
lemma central_operator (hp:p.Prime) (hg:IsPGroup p G) (ρ:G →* Module.End K V)
    (hne:∃ g,ρ g ≠ 1):∃ g,ρ g ≠ 1 ∧ ∀ h,Commute (ρ h) (ρ g):=by
  haveI:Fact p.Prime:=⟨hp⟩
  let π:=ρ.toHomUnits
  haveI:Finite π.range:=Finite.of_surjective π.rangeRestrict π.rangeRestrict_surjective
  haveI:Nontrivial π.range:=by
    obtain ⟨g,h⟩:=hne
    exact ⟨π.rangeRestrict g,1,fun e => h (congrArg (fun z:π.range => z.val.val) e)⟩
  haveI:=(hg.of_surjective π.rangeRestrict π.rangeRestrict_surjective).center_nontrivial
  obtain ⟨z,hz⟩:=exists_ne (1:Subgroup.center π.range)
  obtain ⟨g,h⟩:=π.rangeRestrict_surjective z.val
  refine ⟨g,?_,fun a => ?_⟩
  · intro he
    apply hz
    apply Subtype.ext
    change z.val = 1
    rw [← h]
    exact Subtype.ext (Units.ext he)
  · have hx:=Subgroup.mem_center_iff.mp z.property (π.rangeRestrict a)
    rw [← h] at hx
    exact congrArg (fun y:π.range => y.val.val) hx
set_option maxHeartbeats 1200000 in
lemma p_fixed [CharP K p] [Module.Finite K V] [Nontrivial V]
    (hp:p.Prime) (hg:IsPGroup p G) (ρ:G →* Module.End K V) :
    ∃ x:V,x ≠ 0 ∧ ∀ g,ρ g x = x:=by
  classical
  haveI:Fact p.Prime:=⟨hp⟩
  let s:Set (Submodule K V):={W | W ≠ ⊥ ∧ ∀ g,∀ x ∈ W,ρ g x ∈ W}
  have hs:s.Nonempty:=⟨⊤,top_ne_bot,fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨W,⟨hw,hW⟩,hm⟩:=wellFounded_lt.has_min s hs
  let σ:G →* Module.End K W :=
    { toFun:=fun g => (ρ g).restrict (hW g)
      map_one':=by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ 1 x.val = x.val
        rw [map_one,Module.End.one_apply]
      map_mul':=by
        intro g h
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ (g * h) x.val = ρ g (ρ h x.val)
        rw [map_mul,Module.End.mul_apply] }
  obtain ⟨v,hv,hv0⟩:=(Submodule.ne_bot_iff W).mp hw
  haveI:Nontrivial W:=⟨⟨⟨v,hv⟩,0,fun h => hv0 (congrArg Subtype.val h)⟩⟩
  by_cases ht:∀ g,σ g = 1
  · refine ⟨v,hv0,fun g => ?_⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (ht g) ⟨v,hv⟩)
  push Not at ht
  obtain ⟨g,hne,hc⟩:=central_operator hp hg σ ht
  obtain ⟨m,hm'⟩:=hg g
  let L:=σ g - 1
  haveI:CharP (Module.End K W) p:=CharP.of_ringHom_of_ne_zero (algebraMap K _) p hp.ne_zero
  have hn:IsNilpotent L:=by
    refine ⟨p ^ m,?_⟩
    unfold L
    rw [sub_pow_char_pow_of_commute p m (Commute.one_right _),one_pow,← map_pow,
      hm',map_one,sub_self]
  have hr:NilFamily ({L}:Set (Module.End K W)):=by
    constructor
    · rintro _ rfl
      exact hn
    · rintro _ rfl _ rfl
      exact Commute.refl _
  obtain ⟨x,_,hx,hz⟩:=common_kernel hr ⊤ top_ne_bot (fun _ _ _ _ => Submodule.mem_top)
  let U:=W ⊓ LinearMap.ker (ρ g - 1)
  have hu:U ∈ s:=by
    constructor
    · apply (Submodule.ne_bot_iff U).mpr
      refine ⟨x.val,⟨x.property,?_⟩,fun h => hx (Subtype.ext h)⟩
      exact congrArg Subtype.val (hz L rfl)
    · intro a y hy
      refine ⟨hW a y hy.1,?_⟩
      have e:ρ g y = y:=sub_eq_zero.mp hy.2
      have he:=congrArg Subtype.val (DFunLike.congr_fun (hc a).eq ⟨y,hy.1⟩)
      change ρ a (ρ g y) = ρ g (ρ a y) at he
      rw [e] at he
      exact sub_eq_zero.mpr he.symm
  exfalso
  apply hm U hu
  apply lt_of_le_not_ge inf_le_left
  intro h
  apply hne
  apply LinearMap.ext
  intro x
  exact Subtype.ext (sub_eq_zero.mp (h x.property).2)
end FixedVectors
section PointsAndActions
open scoped TensorProduct
variable {K:Type*} [Field K] [Algebra k K] {M:Valid k A}
lemma eq_of_locally_killed {R:Type*} [CommRing R] [Algebra K R] [Module.Finite K R]
    [IsAlgClosed K] {x y:R} (h:∀ q:R →ₐ[K] K,∃ e:R,q e = 1 ∧ e * x = e * y) :
    x = y:=by
  by_contra hne
  let I:Ideal R:=LinearMap.ker (LinearMap.mulRight R (x - y))
  have hi:I ≠ ⊤:=by
    intro he
    have hm:(1:R) ∈ I:=he.symm ▸ Submodule.mem_top
    change 1 * (x - y) = 0 at hm
    rw [one_mul,sub_eq_zero] at hm
    exact hne hm
  obtain ⟨J,hj,hle⟩:=Ideal.exists_le_maximal I hi
  letI:J.IsMaximal:=hj
  let q:R ⧸ J →ₐ[K] K:=IsAlgClosed.lift
  obtain ⟨e,he,hv⟩:=h (q.comp (Ideal.Quotient.mkₐ K J))
  have hm:e ∈ I:=by
    change e * (x - y) = 0
    rw [mul_sub,hv,sub_self]
  change q (Ideal.Quotient.mk J e) = 1 at he
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hm),map_zero] at he
  exact zero_ne_one he
lemma local_matrix {B:Type*} [CommRing B] [Algebra k B]
    {e:A} (hm:∀ i j,e * M.val.2 i j = Coalgebra.counit (R:=k) (M.val.2 i j) • e)
    (h:Maps k A B) :
    h e • atPoint M h = h e • (1:Matrix (Ix M) (Ix M) B):=by
  ext i j
  change h.ofConv e * h.ofConv (M.val.2 i j) = h.ofConv e * (1:Matrix (Ix M) (Ix M) B) i j
  rw [← map_mul,hm,map_smul,M.property.1,Matrix.one_apply,Algebra.smul_def,
    apply_ite (algebraMap k B),map_one,map_zero,mul_comm]
set_option maxHeartbeats 800000 in
lemma local_point_translation {R:Type*} [CommRing R] [Algebra k R] [Algebra K R]
    [IsScalarTower k K R] {e:A} (he:Coalgebra.counit (R:=k) e = 1)
    (hm:∀ i j,e * M.val.2 i j = Coalgebra.counit (R:=k) (M.val.2 i j) • e)
    (u:Maps k A R) (χ:R →ₐ[K] K) :
    ∃ (g:Points k A K) (z:R),χ z = 1 ∧
      z • atPoint M u = z • (pointRep M K g).map (algebraMap K R):=by
  let a:=IsScalarTower.toAlgHom k K R
  let q:=χ.restrictScalars k
  obtain ⟨g,hg⟩:=point_surj (q.comp u.ofConv)
  let h:=u * pointsPost A a g.inv
  have hq:pointsPost A q h = 1:=by
    have h₁:pointsPost A q u = g.val:=WithConv.ext hg.symm
    have h₂:pointsPost A q (pointsPost A a g.inv) = g.inv:=by
      apply WithConv.ext
      apply AlgHom.ext
      intro x
      exact χ.commutes _
    unfold h
    rw [map_mul,h₁,h₂,g.val_inv]
  have hh:h * pointsPost A a g.val = u:=by
    unfold h
    rw [mul_assoc,← map_mul,g.inv_val,map_one,mul_one]
  refine ⟨g,h e,?_,?_⟩
  · change pointsPost A q h e = 1
    rw [hq,point_unit_eval,he,map_one]
  · calc
      h e • atPoint M u =
          h e • atPoint M (h * pointsPost A a g.val):=by rw [hh]
      _ = _:=by
        rewrite [atPoint_mul,← Matrix.smul_mul,local_matrix (M:=M) hm,
          Matrix.smul_mul,Matrix.one_mul]
        rfl
set_option maxHeartbeats 800000 in
lemma lift_fixed [Module.Finite k A] [IsAlgClosed K] {e:A}
    (he:Coalgebra.counit (R:=k) e = 1)
    (hm:∀ i j,e * M.val.2 i j = Coalgebra.counit (R:=k) (M.val.2 i j) • e)
    (x:Ix M → K) (hx:∀ g:Points k A K,(pointRep M K g).mulVec x = x) :
    ∀ i,(∑ j,x j ⊗ₜ[k] M.val.2 i j) = x i ⊗ₜ[k] 1:=by
  let R:=K ⊗[k] A
  let u:Maps k A R:=WithConv.toConv Algebra.TensorProduct.includeRight
  let a:=algebraMap K R
  let y:=a ∘ x
  have h (i:Ix M):(atPoint M u).mulVec y i = y i:=by
    apply eq_of_locally_killed (K:=K)
    intro χ
    obtain ⟨g,z,hz,hv⟩:=local_point_translation (M:=M) he hm u χ
    refine ⟨z,hz,?_⟩
    change (z • (atPoint M u).mulVec y) i = (z • y) i
    rw [← Matrix.smul_mulVec,hv,Matrix.smul_mulVec]
    have hxy:((pointRep M K g).map a).mulVec y = y:=by
      funext j
      rewrite [show y = a ∘ x from rfl,← RingHom.map_mulVec,hx]
      rfl
    rw [hxy]
  intro i
  refine Eq.trans ?_ (h i)
  change _ = ∑ j,((1:K) ⊗ₜ[k] M.val.2 i j) * (algebraMap K R (x j))
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = _ * ((x j) ⊗ₜ[k] (1:A))
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
lemma descend_fixed (x:Ix M → K) (hx:x ≠ 0)
    (h:∀ i,(∑ j,x j ⊗ₜ[k] M.val.2 i j) = x i ⊗ₜ[k] 1) :
    ∃ v:Vec M,v ≠ 0 ∧ ∀ b:Dist k A,dAct M b v = b 1 • v:=by
  have hne:∃ i,x i ≠ 0:=by
    by_contra! hh
    exact hx (funext hh)
  obtain ⟨i,hi⟩:=hne
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_ne_zero k hi
  let v:Vec M:=φ ∘ x
  refine ⟨v,fun he => hφ (congrFun he i),fun b => ?_⟩
  funext j
  let F:=TensorProduct.dualDistrib k K A (φ ⊗ₜ[k] b.ofConv)
  have he:=congrArg F (h j)
  rw [map_sum] at he
  rw [action_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) he
  exact mul_comm _ _
lemma fixed_of_etale_origin [Module.Finite k A] [IsAlgClosed K] {p:ℕ} [CharP K p]
    [Nonempty (Ix M)] (hp:p.Prime) (h:IsPGroup p (Points k A K))
    (ht:tSpace k M = ⊥) :
    ∃ v:Vec M,v ≠ 0 ∧ ∀ b:Dist k A,dAct M b v = b 1 • v:=by
  obtain ⟨e,_,he,hm⟩:=etale_origin M ht
  let ρ:Points k A K →* Module.End K (Ix M → K) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp (pointRep M K)
  obtain ⟨x,hx,hv⟩:=p_fixed hp h ρ
  exact descend_fixed (M:=M) x hx
    (lift_fixed (M:=M) he (fun i j => hm _ (entry_mem M i j)) x hv)
end PointsAndActions
section PComponentCase
variable {T:Type*} [AddCommGroup T] [Module k T] [Module (Dist k A) T]
    [IsScalarTower k (Dist k A) T] {d:Dist k A →ₗ[k] T}
lemma ExtensionModel.dimension_of_fixed [IsSimpleModule (Dist k A) T]
    (m:ExtensionModel d) (hn:¬ principalCocycle d)
    (v:Vec m.M) (hv:v ≠ 0) (he:∀ b:Dist k A,dAct m.M b v = b 1 • v) :
    Module.finrank k T = 1:=by
  obtain ⟨x,rfl⟩:=m.basis.surjective v
  have h (b:Dist k A):extOp d b x = b 1 • x:=by
    apply m.basis.injective
    rw [← m.basis_eq,he,map_smul]
  have hx:x.2 = 0:=by
    by_contra hz
    exact hn (principal_of_vector hz h)
  have hx':x.1 ≠ 0:=fun hz => hv (by
    rw [show x = 0 from Prod.ext hz hx,map_zero])
  apply (finrank_eq_one_iff_of_nonzero' x.1 hx').mpr
  intro y
  obtain ⟨b,hb⟩:=IsSimpleModule.toSpanSingleton_surjective (Dist k A) hx' y
  change b • x.1 = y at hb
  have hh:b • x.1 + x.2 • d b = b 1 • x.1:=congrArg Prod.fst (h b)
  rw [hx,zero_smul,add_zero,hb] at hh
  exact ⟨b 1,hh.symm⟩
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    {p:ℕ} [CharP k p] [Module.Finite k A]
lemma scalar_of_p_components (hp:p.Prime) (hg:IsPGroup p (Points k A K))
    (ht:TensorFinite k A):ScalarCocycles k A:=by
  haveI:CharP K p:=CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.ne_zero
  intro S _ _ _ _ _ _ d hd hn
  obtain ⟨m⟩:=extension_model hd
  by_cases he:tSpace k m.M = ⊥
  · obtain ⟨i,_⟩:=m.nontrivial hn
    haveI:Nonempty (Ix m.M):=⟨i⟩
    obtain ⟨v,hv,h⟩:=fixed_of_etale_origin hp hg he
    exact m.dimension_of_fixed hn v hv h
  · exact m.dimension_one hp ht hn he
theorem finite_of_p_components (hp:p.Prime) (hg:IsPGroup p (Points k A K))
    (ht:TensorFinite k A):HasFiniteRepresentationType k A:=by
  haveI:CharP K p:=CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.ne_zero
  exact finite_of_scalar_cocycles (scalar_of_p_components hp hg ht)
    (one_extension_nil (fun _ ha => nil_group_char hp hg ha) hp ht)
end PComponentCase
section TensorSummands
open scoped Kronecker
variable {B C:Type*} [CommRing B] [CommRing C] {m n l a b c:ℕ}
def grid (P:Matrix (Fin n) (Fin m) B) (Q:Matrix (Fin b) (Fin a) B) :
    Matrix (Fin (n * b)) (Fin (m * a)) B :=
  (P ⊗ₖ Q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
lemma grid_apply (P:Matrix (Fin n) (Fin m) B) (Q:Matrix (Fin b) (Fin a) B)
    (i:Fin n) (j:Fin m) (s:Fin b) (t:Fin a) :
    grid P Q (finProdFinEquiv (i,s)) (finProdFinEquiv (j,t)) = P i j * Q s t:=by
  unfold grid
  rewrite [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl
lemma grid_one (m a:ℕ) :
    grid (1:Matrix (Fin m) (Fin m) B) (1:Matrix (Fin a) (Fin a) B) = 1:=by
  rw [grid,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
lemma grid_mul (P:Matrix (Fin l) (Fin n) B) (Q:Matrix (Fin c) (Fin b) B)
    (U:Matrix (Fin n) (Fin m) B) (V:Matrix (Fin b) (Fin a) B) :
    grid P Q * grid U V = grid (P * U) (Q * V):=by
  unfold grid
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_kronecker_mul]
lemma grid_map (P:Matrix (Fin n) (Fin m) B) (Q:Matrix (Fin b) (Fin a) B)
    {F:Type*} [FunLike F B C] [RingHomClass F B C] (f:F) :
    (grid P Q).map f = grid (P.map f) (Q.map f):=by
  apply Matrix.ext
  intro i j
  obtain ⟨⟨i,s⟩,rfl⟩:=(finProdFinEquiv (m:=n) (n:=b)).surjective i
  obtain ⟨⟨j,t⟩,rfl⟩:=(finProdFinEquiv (m:=m) (n:=a)).surjective j
  simp only [Matrix.map_apply,grid_apply,map_mul]
variable {D M N T:Valid k A}
lemma tensor_arrow {P:Rect M N} {Q:Rect D T}
    (hp:P ∈ arrows M N) (hq:Q ∈ arrows D T) :
    grid P Q ∈ arrows (times M D) (times N T):=by
  rw [arrow_iff] at hp hq ⊢
  change (grid P Q).map (algebraMap k A) * grid M.val.2 D.val.2 =
    grid N.val.2 T.val.2 * (grid P Q).map (algebraMap k A)
  rw [grid_map,grid_mul,grid_mul,hp,hq]
lemma retract_self (M:Valid k A):Rts M M :=
  ⟨1,1,arrow_id M,arrow_id M,Matrix.one_mul _⟩
lemma retract_tensor (h:Rts M N) (g:Rts D T) :
    Rts (times M D) (times N T):=by
  obtain ⟨P,U,hp,hu,hpu⟩:=h
  obtain ⟨Q,V,hq,hv,hqv⟩:=g
  exact ⟨grid P Q,grid U V,tensor_arrow hp hq,tensor_arrow hu hv,by
    rw [grid_mul,hpu,hqv,grid_one]⟩
def Generates (M N:Valid k A):Prop:=∃ Y,Rts N (times M Y)
lemma Generates.trans (h:Generates M N) (g:Generates N T):Generates M T:=by
  obtain ⟨Y,hy⟩:=h
  obtain ⟨Z,hz⟩:=g
  refine ⟨times Y Z,retract_trans (retract_trans hz (retract_tensor hy (retract_self Z))) ?_⟩
  exact retract_of_iso (M:=times (times M Y) Z) (N:=times M (times Y Z))
    (iso_assoc M.val Y.val Z.val)
end TensorSummands
section CompositionOfFactorizations
variable {S T:Set (Valid k A)} {D X Y M:Valid k A}
lemma through_pre {P:Rect X M} {Q:Rect D X}
    (hp:P ∈ thru S X M) (hq:Q ∈ arrows D X) :
    P * Q ∈ thru S D M:=by
  unfold thru at hp
  refine Submodule.span_induction (p:=fun v _ => v * Q ∈ thru S D M) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨Y,hy,U,V,hu,hv,rfl⟩
    exact Submodule.subset_span ⟨Y,hy,U * Q,V,aComp hu hq,hv,
      (Matrix.mul_assoc _ _ _).symm⟩
  · rw [Matrix.zero_mul]
    exact (thru S D M).zero_mem
  · intro U V _ _ hu hv
    rw [Matrix.add_mul]
    exact (thru S D M).add_mem hu hv
  · intro c U _ hu
    rw [Matrix.smul_mul]
    exact (thru S D M).smul_mem c hu
lemma through_splice (hx:(1:Rect X X) ∈ thru S X X)
    {P:Rect X M} {Q:Rect D X} (hp:P ∈ arrows X M) (hq:Q ∈ arrows D X) :
    P * Q ∈ thru S D M:=by
  have h:=through_stable S D X M P hp _ (through_pre hx hq)
  rwa [Matrix.one_mul] at h
lemma through_retracts (h:Rts D X) (hx:X ∈ S) :
    (1:Rect D D) ∈ thru S D D:=by
  obtain ⟨U,V,hu,hv,he⟩:=h
  exact Submodule.subset_span ⟨X,hx,U,V,hu,hv,he⟩
set_option maxHeartbeats 1000000 in
lemma through_indecomp (M:Valid k A)
    (hh:∀ X:Valid k A,IsIndecomposable k X.val → Rts X M →
      (1:Rect X X) ∈ thru S X X):(1:Rect M M) ∈ thru S M M:=by
  let mk (B:MatrixModel A) (h:IsRepresentation k B):Valid k A:=⟨B,h⟩
  let P:MatrixModel A → Prop:=fun B => ∀ h:IsRepresentation k B,
    Rts (mk B h) M → (1:Rect (mk B h) (mk B h)) ∈ thru S (mk B h) (mk B h)
  refine induction_rep (P:=P) ?_ ?_ ?_ M.val M.property M.property (retract_self M)
  · intro B _ hz h _
    let X:Valid k A:=⟨B,h⟩
    have he:(1:Rect X X) = 0:=by
      apply Matrix.ext
      intro i _
      exact (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hz)).elim
    rw [he]
    exact (thru S X X).zero_mem
  · intro B hb h hr
    exact hh ⟨B,h⟩ hb hr
  · intro B U V _ hu hv hi hU hV h hr
    let X:Valid k A:=⟨B,h⟩
    let Y:Valid k A:=⟨U,hu⟩
    let Z:Valid k A:=⟨V,hv⟩
    obtain ⟨i,r,hI,hR,hir,hri⟩:=iso_arrows (M:=X) (N:=plus Y Z) hi
    obtain ⟨a,b,c,d,ha,hb,hc,hd,hac,_,_,hbd,he⟩:=sum_arrows Y Z
    have ir:Rts (plus Y Z) M:=retract_trans ⟨r,i,hR,hI,hri⟩ hr
    have hy:=hU hu (retract_trans ⟨a,c,ha,hc,hac⟩ ir)
    have hz:=hV hv (retract_trans ⟨b,d,hb,hd,hbd⟩ ir)
    have ht:=(thru S (plus Y Z) (plus Y Z)).add_mem
      (through_splice hy ha hc) (through_splice hz hb hd)
    rw [he] at ht
    have h':=through_splice ht hR hI
    rwa [hir] at h'
end CompositionOfFactorizations
section FiniteLabels
lemma finite_basis_of_pairs {ι:Type*} {r:ι → ι → Prop} (h:WellQuasiOrdered r) :
    ∃ t:Finset ι,∀ i,∃ j ∈ t,r j i:=by
  classical
  by_contra! hn
  choose f hf using hn
  let s:ℕ → Finset ι:=Nat.rec ∅ (fun _ t => insert (f t) t)
  have hs (i:ℕ):s (i + 1) = insert (f (s i)) (s i):=rfl
  have hm:Monotone s:=monotone_nat_of_le_succ fun i => by
    rw [hs]
    exact Finset.subset_insert _ _
  obtain ⟨i,j,hij,hr⟩:=h (fun i => f (s i))
  exact hf (s j) (f (s i)) (hm (Nat.succ_le_of_lt hij)
    (show f (s i) ∈ s (i + 1) by rw [hs]; exact Finset.mem_insert_self _ _)) hr
lemma constant_subsequence {ι:Type*} [Finite ι] (x:ℕ → ι) :
    ∃ f:ℕ → ℕ,StrictMono f ∧ ∀ i j,x (f i) = x (f j):=by
  obtain ⟨y,hy⟩:=Finite.exists_infinite_fiber x
  letI:Infinite (x ⁻¹' {y}):=hy
  let f:=Nat.Subtype.orderIsoOfNat (x ⁻¹' {y})
  refine ⟨fun n => (f n).val,fun _ _ h => f.strictMono h,fun i j => ?_⟩
  exact (show x (f i).val = y from (f i).property).trans
    (show x (f j).val = y from (f j).property).symm
lemma remove_labels {G:Type*} [Group G] [Finite G] (r:G → ℕ → ℕ → Prop)
    (hc:∀ {g h i j l},r g i j → r h j l → r (h * g) i l)
    (hp:∀ f:ℕ → ℕ,StrictMono f → ∃ i j,i < j ∧ ∃ g,r g (f i) (f j)) :
    ∃ i j,i < j ∧ r 1 i j:=by
  let F:ℕ → Set G:=fun j => {g | ∃ i,i < j ∧ r g i j}
  obtain ⟨f,hf,he⟩:=constant_subsequence F
  obtain ⟨i,j,hij,g,hg⟩:=hp f hf
  have hmem:g ∈ F (f i):=by
    rw [he i j]
    exact ⟨f i,hf hij,hg⟩
  have hclosed:∀ u ∈ F (f i),g * u ∈ F (f i):=by
    rintro u ⟨a,ha,hu⟩
    rw [he i j]
    exact ⟨a,lt_trans ha (hf hij),hc hu hg⟩
  let L:F (f i) → F (f i):=fun u => ⟨g * u.val,hclosed u.val u.property⟩
  have hinj:Function.Injective L:=by
    intro u v h
    exact Subtype.ext (mul_left_cancel (show g * u.val = g * v.val from congrArg Subtype.val h))
  obtain ⟨u,hu⟩:=Finite.surjective_of_injective hinj ⟨g,hmem⟩
  have h1:u.val = 1:=mul_left_cancel
    ((show g * u.val = g from congrArg Subtype.val hu).trans (mul_one g).symm)
  have h:(1:G) ∈ F (f i):=h1 ▸ u.property
  obtain ⟨a,ha,hr⟩:=h
  exact ⟨a,f i,ha,hr⟩
end FiniteLabels
section TensorOrder
lemma tensor_finite_of_pairs
    (h:∀ x:ℕ → Valid k A,(∀ i,IsIndecomposable k (x i).val) →
      ∃ i j,i < j ∧ Generates (x i) (x j)):TensorFinite k A:=by
  classical
  intro s
  let I:={X:Valid k A // IsIndecomposable k X.val ∧ ∃ M:s,Rts X M.val}
  choose m hm using fun i:I => i.property.2
  have hw:WellQuasiOrdered (fun i j:I => Generates i.val j.val):=by
    intro x
    exact h (fun i => (x i).val) (fun i => (x i).property.1)
  obtain ⟨t,ht⟩:=finite_basis_of_pairs hw
  refine ⟨t.image m,fun M => through_indecomp M.val ?_⟩
  intro X hx hr
  obtain ⟨i,hi,Y,hy⟩:=ht ⟨X,hx,M,hr⟩
  exact through_retracts (retract_trans hy (retract_tensor (hm i) (retract_self Y)))
    ⟨m i,Finset.mem_image_of_mem _ hi,Y,rfl⟩
end TensorOrder
section ExtendingCoefficients
open scoped TensorProduct
variable (L:Type*) [Field L] [Algebra k L]
lemma lifted_comul {a:A} {ι:Type*} (s:Finset ι) (u v:ι → A)
    (h:Coalgebra.comul (R:=k) a = ∑ i ∈ s,u i ⊗ₜ[k] v i) :
    Coalgebra.comul (R:=L) ((1:L) ⊗ₜ[k] a) =
      ∑ i ∈ s,((1:L) ⊗ₜ[k] u i) ⊗ₜ[L] ((1:L) ⊗ₜ[k] v i):=by
  rewrite [TensorProduct.comul_tmul,CommSemiring.comul_apply,h,TensorProduct.tmul_sum,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => rfl)
abbrev raised (M:Valid k A):Valid L (L ⊗[k] A) :=
  ⟨⟨M.val.1,M.val.2.map (Algebra.TensorProduct.includeRight:A →ₐ[k] L ⊗[k] A)⟩,by
    constructor
    · intro i j
      change Coalgebra.counit (R:=L) ((1:L) ⊗ₜ[k] M.val.2 i j) = _
      rw [TensorProduct.counit_tmul,CommSemiring.counit_apply,M.property.1]
      split_ifs <;> simp
    · intro i j
      exact lifted_comul L Finset.univ (fun l => M.val.2 i l) (fun l => M.val.2 l j)
        (M.property.2 i j)⟩
lemma raised_times (M N:Valid k A) :
    raised L (times M N) = times (raised L M) (raised L N):=by
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (grid_map M.val.2 N.val.2
    (Algebra.TensorProduct.includeRight:A →ₐ[k] L ⊗[k] A)))
lemma raised_arrow {M N:Valid k A} {P:Rect M N} (hp:P ∈ arrows M N) :
    P.map (algebraMap k L) ∈ arrows (raised L M) (raised L N):=by
  let f:A →ₐ[k] L ⊗[k] A:=Algebra.TensorProduct.includeRight
  have h:=congrArg (fun U:Matrix (Ix N) (Ix M) A => U.map f) (arrow_iff.mp hp)
  rw [Matrix.map_mul,Matrix.map_mul,map_scalars] at h
  rw [arrow_iff]
  have he:(P.map (algebraMap k L)).map (algebraMap L (L ⊗[k] A)) =
      P.map (algebraMap k (L ⊗[k] A)):=by
    ext i j
    exact (IsScalarTower.algebraMap_apply k L _ _).symm
  rw [he]
  exact h
lemma raised_through {M N:Valid k A} {P:Rect M N} {S:Set (Valid k A)}
    {T:Set (Valid L (L ⊗[k] A))} (hp:P ∈ thru S M N)
    (h:∀ X ∈ S,(1:Rect (raised L X) (raised L X)) ∈
      thru T (raised L X) (raised L X)) :
    P.map (algebraMap k L) ∈ thru T (raised L M) (raised L N):=by
  let W:=thru T (raised L M) (raised L N)
  unfold thru at hp
  refine Submodule.span_induction
    (p:=fun v _ => v.map (algebraMap k L) ∈ W) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨X,hx,U,V,hu,hv,rfl⟩
    rw [Matrix.map_mul]
    exact through_splice (h X hx) (raised_arrow L hv) (raised_arrow L hu)
  · rw [Matrix.map_zero (algebraMap k L) (map_zero _)]
    exact W.zero_mem
  · intro U V _ _ hu hv
    rw [Matrix.map_add (algebraMap k L) (map_add _)]
    exact W.add_mem hu hv
  · intro c U _ hu
    have he:(c • U).map (algebraMap k L) = algebraMap k L c • U.map (algebraMap k L):=by
      ext i j
      exact map_mul (algebraMap k L) _ _
    rw [he]
    exact W.smul_mem _ hu
open WithConv
def rDual (f:Dist k A):Dist L (L ⊗[k] A) :=
  toConv (((Algebra.linearMap k L).comp f.ofConv).liftBaseChange L)
lemma raisedDual_apply (f:Dist k A) (x:L) (a:A) :
    rDual L f (x ⊗ₜ[k] a) = x * algebraMap k L (f a):=rfl
lemma raisedDual_basic (f:Dist k A) (a:A) :
    rDual L f ((1:L) ⊗ₜ[k] a) = algebraMap k L (f a):=by
  rw [raisedDual_apply,one_mul]
lemma dual_basic_ext {f g:Dist L (L ⊗[k] A)}
    (h:∀ a:A,f ((1:L) ⊗ₜ[k] a) = g ((1:L) ⊗ₜ[k] a)):f = g:=by
  apply (WithConv.linearEquiv L ((L ⊗[k] A) →ₗ[L] L)).injective
  apply (LinearMap.liftBaseChangeEquiv L (R:=k) (M:=A) (N:=L)).symm.injective
  exact LinearMap.ext h
lemma raisedDual_mul (f g:Dist k A) :
    rDual L (f * g) = rDual L f * rDual L g:=by
  apply dual_basic_ext L
  intro a
  let d:=Coalgebra.Repr.arbitrary k a
  rw [raisedDual_basic,d.convMul_apply,map_sum,dist_mul,
    lifted_comul L d.index d.left d.right d.eq.symm,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change algebraMap k L (f (d.left i) * g (d.right i)) =
    rDual L f ((1:L) ⊗ₜ[k] d.left i) * rDual L g ((1:L) ⊗ₜ[k] d.right i)
  rw [raisedDual_basic,raisedDual_basic,map_mul]
lemma raisedDual_one:rDual L (1:Dist k A) = 1:=by
  apply dual_basic_ext L
  intro a
  rw [raisedDual_basic,dist_one,dist_one,TensorProduct.counit_tmul,
    CommSemiring.counit_apply,Algebra.smul_def,mul_one]
set_option maxHeartbeats 800000 in
lemma raisedDual_hom :
    ∃ E:Dist k A →ₐ[k] Dist L (L ⊗[k] A),∀ f,E f = rDual L f:=by
  let F:Dist k A →ₗ[k] Dist L (L ⊗[k] A) :=
    { toFun:=rDual L
      map_add':=by
        intro f g
        apply dual_basic_ext L
        intro a
        change rDual L (f + g) ((1:L) ⊗ₜ[k] a) =
          rDual L f ((1:L) ⊗ₜ[k] a) + rDual L g ((1:L) ⊗ₜ[k] a)
        simp only [raisedDual_basic]
        exact map_add (algebraMap k L) (f a) (g a)
      map_smul':=by
        intro c f
        apply dual_basic_ext L
        intro a
        change rDual L (c • f) ((1:L) ⊗ₜ[k] a) =
          c • rDual L f ((1:L) ⊗ₜ[k] a)
        rw [raisedDual_basic,raisedDual_basic,Algebra.smul_def c (algebraMap k L (f a))]
        exact map_mul (algebraMap k L) c (f a) }
  exact ⟨AlgHom.ofLinearMap F (raisedDual_one L) (raisedDual_mul L),fun _ => rfl⟩
end ExtendingCoefficients
section AdditiveTransfer
variable {L:Type*} [Field L] {B:Type*} [CommRing B] [HopfAlgebra L B]
structure AdditiveMaps (F:Valid k A → Valid L B) where
  hom:∀ {X Y:Valid k A},Rect X Y → Rect (F X) (F Y)
  ident:∀ X,hom (X:=X) (Y:=X) 1 = 1
  add:∀ {X Y:Valid k A} (P Q:Rect X Y),hom (X:=X) (Y:=Y) (P + Q) = hom P + hom Q
  comp:∀ {X Y Z:Valid k A} (P:Rect Y Z) (Q:Rect X Y),
    hom (X:=X) (Y:=Z) (P * Q) = hom P * hom Q
  arrow:∀ {X Y:Valid k A} {P:Rect X Y},P ∈ arrows X Y → hom P ∈ arrows (F X) (F Y)
namespace AdditiveMaps
variable {F:Valid k A → Valid L B} (a:AdditiveMaps F) {X Y:Valid k A}
lemma zero:a.hom (0:Rect X Y) = 0:=by
  have h:=a.add (0:Rect X Y) 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma transport {S:Set (Valid k A)} {T:Set (Valid L B)}
    {P:Rect X Y} (hp:P ∈ thru S X Y)
    (ht:∀ Z ∈ S,(1:Rect (F Z) (F Z)) ∈ thru T (F Z) (F Z)) :
    a.hom P ∈ thru T (F X) (F Y):=by
  let W:=thru T (F X) (F Y)
  have h:∀ c:k,a.hom (c • P) ∈ W:=by
    unfold thru at hp
    refine Submodule.span_induction
      (p:=fun v _ => ∀ c:k,a.hom (c • v) ∈ W) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨Z,hz,U,V,hu,hv,rfl⟩ c
      rw [← Matrix.smul_mul,a.comp]
      exact through_splice (ht Z hz) (a.arrow ((arrows Z Y).smul_mem c hv)) (a.arrow hu)
    · intro c
      rw [smul_zero,a.zero]
      exact W.zero_mem
    · intro U V _ _ hu hv c
      rw [smul_add,a.add]
      exact W.add_mem (hu c) (hv c)
    · intro b U _ hu c
      rw [smul_smul]
      exact hu (c * b)
  simpa only [one_smul] using h 1
end AdditiveMaps
lemma finite_generator_list (hf:HasFiniteRepresentationType k A) :
    ∃ s:Finset (Valid k A),∀ X:Valid k A,
      (1:Rect X X) ∈ thru (s:Set (Valid k A)) X X:=by
  classical
  obtain ⟨s,hs,hc⟩:=hf
  let g:s → Valid k A:=fun M => ⟨M.val,(hs M.val M.property).1⟩
  refine ⟨Finset.univ.image g,fun X => through_indecomp X ?_⟩
  intro Y hy _
  obtain ⟨M,hm,hi⟩:=hc Y.val hy
  exact through_retracts (X:=g ⟨M,hm⟩) (retract_of_iso (M:=Y) (N:=g ⟨M,hm⟩) hi)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
lemma finite_of_dominant (F:Valid k A → Valid L B) (a:AdditiveMaps F)
    (hd:∀ Y,∃ X,Rts Y (F X)) (hf:HasFiniteRepresentationType k A) :
    HasFiniteRepresentationType L B:=by
  classical
  obtain ⟨s,hs⟩:=finite_generator_list hf
  apply finite_of_generator_list (s.image F)
  intro Y
  obtain ⟨X,U,V,hu,hv,he⟩:=hd Y
  let T:Set (Valid L B):=↑(s.image F)
  have h:(1:Rect (F X) (F X)) ∈ thru T (F X) (F X):=by
    rw [← a.ident]
    apply a.transport (hs X)
    intro Z hz
    rw [through_eq _ (show F Z ∈ T from Finset.mem_image_of_mem F hz)]
    exact arrow_id _
  have h':=through_splice h hv hu
  rwa [he] at h'
end AdditiveTransfer
section ScalarRestriction
open scoped TensorProduct
open WithConv
variable {L:Type*} [Field L] [Algebra k L]
lemma raisedDual_ext [Module.Finite k A] {x y:L ⊗[k] A}
    (h:∀ f:Dist k A,rDual L f x = rDual L f y):x = y:=by
  let b:=Module.finBasis k A
  let f:=fun i => toConv (b.coord i)
  have aux:∀ z:L ⊗[k] A,(∑ i,rDual L (f i) z ⊗ₜ[k] b i) = z:=by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hx,hy]
    | tmul c a =>
      have he (i):rDual L (f i) (c ⊗ₜ[k] a) = b.repr a i • c:=by
        rewrite [raisedDual_apply,Algebra.smul_def,mul_comm]
        rfl
      simp only [he,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,b.sum_repr]
  exact (aux x).symm.trans ((Finset.sum_congr rfl (fun i _ => by rw [h])).trans (aux y))
lemma raised_op (L:Type*) [Field L] [Algebra k L] (X:Valid k A) (f:Dist k A) :
    op (rDual L f).ofConv (raised L X) = (op f.ofConv X).map (algebraMap k L):=by
  ext i j
  exact raisedDual_basic L f (X.val.2 i j)
set_option maxHeartbeats 800000 in
lemma arrow_of_raisedDual [Module.Finite k A]
    {M N:Valid L (L ⊗[k] A)} {P:Rect M N}
    (hp:∀ f:Dist k A,
      P * op (rDual L f).ofConv M = op (rDual L f).ofConv N * P) :
    P ∈ arrows M N:=by
  rw [arrow_iff]
  ext i j
  apply raisedDual_ext
  intro f
  let d:=(rDual L f).ofConv
  have hl (c:L) (a:L ⊗[k] A):d (algebraMap L _ c * a) = c * d a:=by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have hr (c:L) (a:L ⊗[k] A):d (a * algebraMap L _ c) = d a * c:=by
    rw [mul_comm,hl,mul_comm]
  change d _ = d _
  have he:P * op d M = op d N * P:=hp f
  simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,hl,hr,op] using
    Matrix.ext_iff.mpr he i j
structure ScalarModel (X:Valid L (L ⊗[k] A)) where
  M:Valid k A
  e:Vec X ≃ₗ[k] Vec M
  act:∀ (f:Dist k A) v,dAct M f (e v) = e (dAct X (rDual L f) v)
set_option maxHeartbeats 800000 in
lemma scalar_model [Module.Finite k A] [Module.Finite k L]
    (X:Valid L (L ⊗[k] A)):Nonempty (ScalarModel X):=by
  obtain ⟨E,he⟩:=raisedDual_hom (k:=k) (A:=A) L
  letI:IsScalarTower k L (Dist L (L ⊗[k] A)) :=
    ⟨fun c b f => WithConv.ext (LinearMap.ext fun a => smul_assoc c b (f a))⟩
  let ρ:=(forgetEnd k L (Vec X)).comp (((dAct X).restrictScalars k).comp E)
  obtain ⟨M,e,hm⟩:=dist_model ρ
  refine ⟨M,e,fun f v => ?_⟩
  rw [← he]
  exact hm f v
namespace ScalarModel
variable {X Y Z:Valid L (L ⊗[k] A)} (m:ScalarModel X)
    (n:ScalarModel Y) (s:ScalarModel Z)
lemma act_symm (f:Dist k A) (v:Vec m.M) :
    m.e.symm (dAct m.M f v) = dAct X (rDual L f) (m.e.symm v):=by
  apply m.e.injective
  rw [LinearEquiv.apply_symm_apply,← m.act,LinearEquiv.apply_symm_apply]
def convertMap (P:Rect X Y):Vec m.M →ₗ[k] Vec n.M :=
  n.e.toLinearMap.comp (((Matrix.mulVecLin P).restrictScalars k).comp m.e.symm.toLinearMap)
lemma hom_action {P:Rect X Y} (hp:P ∈ arrows X Y) :
    LinearMap.toMatrix' (m.convertMap n P) ∈ arrows m.M n.M:=by
  apply matrix_of_morphism (M:=m.M) (N:=n.M)
  intro f v
  change n.e (Matrix.toLin' P (m.e.symm (dAct m.M f v))) =
    dAct n.M f (n.e (Matrix.toLin' P (m.e.symm v)))
  rw [m.act_symm,n.act,action_arrow.mp hp]
set_option maxHeartbeats 800000 in
lemma additive (g:∀ X:Valid L (L ⊗[k] A),ScalarModel X) :
    Nonempty (AdditiveMaps (fun X => (g X).M)):=by
  refine ⟨{ hom:=fun {X Y} P => LinearMap.toMatrix' ((g X).convertMap (g Y) P)
            ident:=?_
            add:=?_
            comp:=?_
            arrow:=fun {X Y _} h => (g X).hom_action (g Y) h }⟩
  · intro X
    have he:(g X).convertMap (g X) 1 = LinearMap.id:=by
      apply LinearMap.ext
      intro v
      change (g X).e (Matrix.toLin' (1:Rect X X) ((g X).e.symm v)) = v
      rw [Matrix.toLin'_one]
      exact LinearEquiv.apply_symm_apply _ _
    rw [he,LinearMap.toMatrix'_id]
  · intro X Y P Q
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro v
    change (g Y).e (Matrix.toLin' (P + Q) ((g X).e.symm v)) =
      (g Y).e (Matrix.toLin' P ((g X).e.symm v)) + (g Y).e (Matrix.toLin' Q ((g X).e.symm v))
    rw [map_add,LinearMap.add_apply,map_add]
  · intro X Y Z P Q
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro v
    change (g Z).e (Matrix.toLin' (P * Q) ((g X).e.symm v)) =
      (g Z).e (Matrix.toLin' P ((g Y).e.symm ((g Y).e (Matrix.toLin' Q ((g X).e.symm v)))))
    rw [Matrix.toLin'_mul_apply,LinearEquiv.symm_apply_apply]
end ScalarModel
end ScalarRestriction
section ReturningScalars
open scoped TensorProduct
variable {L:Type*} [Field L] [Algebra k L]
lemma raised_action (L:Type*) [Field L] [Algebra k L] (M:Valid k A)
    (f:Dist k A) (v:Vec M) :
    dAct (raised L M) (rDual L f) (algebraMap k L ∘ v) =
      algebraMap k L ∘ dAct M f v:=by
  rw [action_matrix,raised_op,action_matrix]
  exact funext fun i => (RingHom.map_mulVec (algebraMap k L) (op f.ofConv M) v i).symm
lemma raised_contraction (M:Valid k A) (f:Dist k A)
    (φ:L →ₗ[k] k) (v:Vec (raised L M)) :
    φ ∘ dAct (raised L M) (rDual L f) v = dAct M f (φ ∘ v):=by
  funext i
  change φ (dAct (raised L M) (rDual L f) v i) = _
  rw [action_apply,action_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change φ (rDual L f ((1:L) ⊗ₜ[k] M.val.2 i j) * v j) = _
  rewrite [raisedDual_basic,← Algebra.smul_def,map_smul]
  rfl
lemma retract_linear {M N:Valid k A} (U:Vec M →ₗ[k] Vec N) (V:Vec N →ₗ[k] Vec M)
    (hu:∀ f x,U (dAct M f x) = dAct N f (U x))
    (hv:∀ f x,V (dAct N f x) = dAct M f (V x))
    (he:∀ x,V (U x) = x):Rts M N:=by
  refine ⟨_,_,matrix_of_morphism (M:=M) (N:=N) U hu,
    matrix_of_morphism (M:=N) (N:=M) V hv,?_⟩
  rw [← LinearMap.toMatrix'_comp,show V.comp U = LinearMap.id from LinearMap.ext he,
    LinearMap.toMatrix'_id]
set_option maxHeartbeats 800000 in
lemma retract_raised (M:Valid k A) (m:ScalarModel (raised L M)):Rts M m.M:=by
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one k (one_ne_zero (α:=L))
  let i:=(Algebra.linearMap k L).compLeft (Ix M)
  let r:=φ.compLeft (Ix M)
  apply retract_linear (m.e.toLinearMap.comp i) (r.comp m.e.symm.toLinearMap)
  · intro f v
    change m.e (algebraMap k L ∘ dAct M f v) =
      dAct m.M f (m.e (algebraMap k L ∘ v))
    rw [m.act,raised_action]
  · intro f v
    change φ ∘ m.e.symm (dAct m.M f v) = dAct M f (φ ∘ m.e.symm v)
    rw [m.act_symm,raised_contraction]
  · intro v
    change r (m.e.symm (m.e (i v))) = v
    rw [LinearEquiv.symm_apply_apply]
    funext j
    change φ (algebraMap k L (v j)) = v j
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hφ,smul_eq_mul,mul_one]
theorem finite_descends [Module.Finite k A] [Module.Finite k L]
    (hf:HasFiniteRepresentationType L (L ⊗[k] A)):HasFiniteRepresentationType k A:=by
  let g:∀ X:Valid L (L ⊗[k] A),ScalarModel X:=fun X => Classical.choice (scalar_model X)
  obtain ⟨a⟩:=ScalarModel.additive g
  exact finite_of_dominant _ a (fun M => ⟨raised L M,retract_raised M (g (raised L M))⟩) hf
end ReturningScalars
section GaloisProjections
variable {L:Type*} [Field L] [Algebra k L]
    {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
lemma complete_blocks {G:Type*} [Fintype G]
    (hcard:Fintype.card G * Fintype.card κ = Fintype.card ι)
    (P:G → Matrix κ ι L) (Q:G → Matrix ι κ L)
    (h:∀ g,P g * Q g = 1) (hz:∀ g t,g ≠ t → P g * Q t = 0) :
    ∑ g,Q g * P g = 1:=by
  classical
  let e:G × κ ≃ ι:=Fintype.equivOfCardEq (by rw [Fintype.card_prod,hcard])
  let U:Matrix (G × κ) ι L:=Matrix.of fun i j => P i.1 i.2 j
  let V:Matrix ι (G × κ) L:=Matrix.of fun i j => Q j.1 i j.2
  have he:U * V = 1:=by
    apply Matrix.ext
    rintro ⟨g,i⟩ ⟨t,j⟩
    change (P g * Q t) i j = (1:Matrix (G × κ) (G × κ) L) (g,i) (t,j)
    by_cases hg:g = t
    · subst t
      simp [h,Matrix.one_apply]
    · simp only [hz _ _ hg,Matrix.zero_apply,Matrix.one_apply,Prod.mk.injEq,hg,
        false_and,if_false]
  rw [← (Matrix.mul_eq_one_comm_of_equiv e).mp he]
  ext i j
  rewrite [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl
set_option maxHeartbeats 800000 in
lemma conjugate_separation [Module.Finite k L] (τ:L ≃ₐ[k] L)
    [DecidableEq (L ≃ₐ[k] L)] :
    ∃ c:Fin (Module.finrank k L) → L,∀ σ:L ≃ₐ[k] L,
      (∑ i,c i * σ (Module.finBasis k L i)) = if σ = τ then 1 else 0:=by
  let e:=Module.finBasis k L
  have hq:Submodule.span L (Set.range fun i (σ:L ≃ₐ[k] L) => σ (e i)) = ⊤:=by
    apply (span_flip_eq_top_iff_linearIndependent
      (f:=fun (σ:L ≃ₐ[k] L) i => σ (e i))).mpr
    exact ((linearIndependent_algHom_toLinearMap k L L).comp _
      (Algebra.IsAlgebraic.algEquivEquivAlgHom k L).injective).map' _
        (e.constr (M':=L) L).symm.ker
  have hm:(fun σ => if σ = τ then (1:L) else 0) ∈
      Submodule.span L (Set.range fun i (σ:L ≃ₐ[k] L) => σ (e i)):=by
    rw [hq]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun _).mp hm
  refine ⟨c,fun σ => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc σ
lemma extended_matrix (e:(ι → k) →ₗ[k] (κ → L)) :
    ∃ P:Matrix κ ι L,∀ x,P.mulVec (algebraMap k L ∘ x) = e x:=by
  let P:=Matrix.of (fun (i:κ) (j:ι) => e (Pi.single j 1) i)
  refine ⟨P,fun x => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' x,map_sum]
  funext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change e (Pi.single j 1) i * algebraMap k L (x j) = e (x j • Pi.single j 1) i
  rw [map_smul,Pi.smul_apply,Algebra.smul_def,mul_comm]
lemma conjugate_of_matrix {P:Matrix κ ι L} {v:ι → k} {x:κ → L}
    (h:P.mulVec (algebraMap k L ∘ v) = x) (σ:L ≃ₐ[k] L) (i:κ) :
    (∑ j,σ (P i j) * algebraMap k L (v j)) = σ (x i):=by
  rw [← h]
  change _ = σ (∑ j,P i j * algebraMap k L (v j))
  simp only [map_sum,map_mul,AlgEquiv.commutes]
set_option maxHeartbeats 1000000 in
lemma conjugate_blocks [Module.Finite k L] [IsGalois k L]
    (e:(κ → L) ≃ₗ[k] (ι → k)) (P:Matrix κ ι L)
    (hp:∀ x,P.mulVec (algebraMap k L ∘ e x) = x) :
    ∃ Q:(L ≃ₐ[k] L) → Matrix ι κ L,(∀ σ:L ≃ₐ[k] L,P.map σ * Q σ = 1) ∧
      (∀ σ τ:L ≃ₐ[k] L,σ ≠ τ → P.map σ * Q τ = 0) ∧
      ∑ σ:L ≃ₐ[k] L,Q σ * P.map σ = 1:=by
  classical
  let b:=Module.finBasis k L
  choose c hc using fun τ:L ≃ₐ[k] L => conjugate_separation τ
  let Q (τ:L ≃ₐ[k] L):Matrix ι κ L :=
    Matrix.of fun i j => ∑ a,c τ a * algebraMap k L (e (Pi.single j (b a)) i)
  have h (σ τ:L ≃ₐ[k] L) :
      P.map σ * Q τ = if σ = τ then (1:Matrix κ κ L) else 0:=by
    apply Matrix.ext
    intro i j
    change (∑ l,σ (P i l) * ∑ a,c τ a * algebraMap k L (e (Pi.single j (b a)) l)) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hs (a):(∑ l,σ (P i l) * (c τ a * algebraMap k L (e (Pi.single j (b a)) l))) =
        c τ a * σ ((Pi.single j (b a):κ → L) i):=by
      rw [← conjugate_of_matrix (hp (Pi.single j (b a))) σ i,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    simp only [hs]
    by_cases hij:i = j
    · subst j
      simp only [Pi.single_eq_same,hc,b]
      split_ifs <;> simp
    · split <;> simp [Pi.single_eq_of_ne hij,Matrix.one_apply_ne hij]
  have hs (σ:L ≃ₐ[k] L):P.map σ * Q σ = 1:=by rw [h,if_pos rfl]
  have hz (σ τ:L ≃ₐ[k] L) (he:σ ≠ τ):P.map σ * Q τ = 0:=by rw [h,if_neg he]
  refine ⟨Q,hs,hz,complete_blocks (G:=L ≃ₐ[k] L) ?_ (fun σ:L ≃ₐ[k] L => P.map σ) Q hs hz⟩
  have hd:=e.finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at hd
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,mul_comm]
  exact hd
end GaloisProjections
section ScalarConjugation
open scoped TensorProduct
variable {L:Type*} [Field L] [Algebra k L]
def scalarTwist (A:Type*) [CommRing A] [Algebra k A] (σ:L ≃ₐ[k] L) :
    L ⊗[k] A →ₐ[k] L ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)
lemma scalarTwist_pure (σ:L ≃ₐ[k] L) (x:L) (a:A) :
    scalarTwist A σ (x ⊗ₜ[k] a) = σ x ⊗ₜ[k] a:=rfl
lemma scalarTwist_one (z:L ⊗[k] A):scalarTwist A (1:L ≃ₐ[k] L) z = z:=by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y h g => rw [map_add,h,g]
  | tmul c a => rfl
lemma scalarTwist_mul (σ τ:L ≃ₐ[k] L) (z:L ⊗[k] A) :
    scalarTwist A σ (scalarTwist A τ z) = scalarTwist A (σ * τ) z:=by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y h g => rw [map_add,map_add,h,g,map_add]
  | tmul c a => rfl
lemma scalarTwist_scalars (σ:L ≃ₐ[k] L) {ι ι':Type*} (P:Matrix ι ι' L) :
    (P.map (algebraMap L (L ⊗[k] A))).map (scalarTwist A σ) =
      (P.map σ).map (algebraMap L (L ⊗[k] A)):=by
  ext i j
  exact scalarTwist_pure σ (P i j) (1:A)
lemma scalarTwist_raised (σ:L ≃ₐ[k] L) (M:Valid k A) :
    (raised L M).val.2.map (scalarTwist A σ) = (raised L M).val.2:=by
  ext i j
  change scalarTwist A σ ((1:L) ⊗ₜ[k] M.val.2 i j) = (1:L) ⊗ₜ[k] M.val.2 i j
  rw [scalarTwist_pure,map_one]
variable {X Y:Valid L (L ⊗[k] A)}
lemma scalarTwist_equation (σ:L ≃ₐ[k] L) {P:Rect X Y} (hp:P ∈ arrows X Y) :
    (P.map σ).map (algebraMap L (L ⊗[k] A)) * X.val.2.map (scalarTwist A σ) =
      Y.val.2.map (scalarTwist A σ) * (P.map σ).map (algebraMap L (L ⊗[k] A)):=by
  have h:=congrArg (fun U:Matrix (Ix Y) (Ix X) (L ⊗[k] A) =>
    U.map (scalarTwist A σ)) (arrow_iff.mp hp)
  rwa [Matrix.map_mul,Matrix.map_mul,scalarTwist_scalars] at h
set_option maxHeartbeats 800000 in
lemma scalar_projection [Module.Finite k A] (m:ScalarModel X) :
    ∃ P:Rect (raised L m.M) X,P ∈ arrows (raised L m.M) X ∧
      ∀ x,P.mulVec (algebraMap k L ∘ m.e x) = x:=by
  obtain ⟨P,hp⟩:=extended_matrix m.e.symm.toLinearMap
  refine ⟨P,arrow_of_raisedDual ?_,fun x => (hp (m.e x)).trans (m.e.symm_apply_apply x)⟩
  intro f
  have he (v:Vec m.M) :
      Matrix.toLin' P (dAct (raised L m.M) (rDual L f) (algebraMap k L ∘ v)) =
        dAct X (rDual L f) (Matrix.toLin' P (algebraMap k L ∘ v)):=by
    rw [raised_action]
    change P.mulVec (algebraMap k L ∘ dAct m.M f v) =
      dAct X (rDual L f) (P.mulVec (algebraMap k L ∘ v))
    rw [hp,hp]
    exact m.act_symm f v
  apply Matrix.ext_of_mulVec_single
  intro i
  have hs:(Pi.single i 1:Vec (raised L m.M)) =
      algebraMap k L ∘ (Pi.single i 1:Vec m.M):=by
    funext j
    by_cases h:i = j
    · subst j
      simp only [Function.comp_apply]
      rw [Pi.single_eq_same,Pi.single_eq_same,map_one]
    · simp only [Function.comp_apply]
      rw [Pi.single_eq_of_ne (Ne.symm h),Pi.single_eq_of_ne (Ne.symm h),map_zero]
  rw [hs,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact he (Pi.single i 1)
variable [Module.Finite k A] [Module.Finite k L] [IsGalois k L]
lemma conjugate_representation (σ:L ≃ₐ[k] L) (X:Valid L (L ⊗[k] A)) :
    IsRepresentation L ⟨X.val.1,X.val.2.map (scalarTwist A σ)⟩:=by
  obtain ⟨m⟩:=scalar_model X
  obtain ⟨P,hp,he⟩:=scalar_projection m
  obtain ⟨Q,hq,_⟩:=conjugate_blocks m.e P he
  have h:=scalarTwist_equation σ hp
  rw [scalarTwist_raised] at h
  exact rep_of_projection (raised L m.M).property (P.map σ) (Q σ) h (hq σ)
abbrev cRep (σ:L ≃ₐ[k] L) (X:Valid L (L ⊗[k] A)):Valid L (L ⊗[k] A) :=
  ⟨⟨X.val.1,X.val.2.map (scalarTwist A σ)⟩,conjugate_representation σ X⟩
lemma conjugate_one (X:Valid L (L ⊗[k] A)):cRep (1:L ≃ₐ[k] L) X = X:=by
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (Matrix.ext (fun i j => scalarTwist_one (X.val.2 i j))))
lemma conjugate_mul (σ τ:L ≃ₐ[k] L) (X:Valid L (L ⊗[k] A)) :
    cRep σ (cRep τ X) = cRep (σ * τ) X:=by
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (Matrix.ext (fun i j => scalarTwist_mul σ τ (X.val.2 i j))))
lemma conjugate_times (σ:L ≃ₐ[k] L) (X Y:Valid L (L ⊗[k] A)) :
    cRep σ (times X Y) = times (cRep σ X) (cRep σ Y):=by
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (grid_map X.val.2 Y.val.2 (scalarTwist A σ)))
lemma conjugate_arrow (σ:L ≃ₐ[k] L) {P:Rect X Y} (hp:P ∈ arrows X Y) :
    P.map σ ∈ arrows (cRep σ X) (cRep σ Y) :=
  scalarTwist_equation σ hp
lemma conjugate_retract (σ:L ≃ₐ[k] L) (hr:Rts X Y) :
    Rts (cRep σ X) (cRep σ Y):=by
  obtain ⟨U,V,hu,hv,he⟩:=hr
  exact ⟨U.map σ,V.map σ,conjugate_arrow σ hu,conjugate_arrow σ hv,by
    rw [← Matrix.map_mul,he,Matrix.map_one σ (map_zero _) (map_one _)]⟩
end ScalarConjugation
section SumsOfRetracts
lemma complete_arrow {G:Type*} [Fintype G] (M:Valid k A) (N:G → Valid k A)
    (P:∀ g,Rect M (N g)) (Q:∀ g,Rect (N g) M)
    (hp:∀ g,P g ∈ arrows M (N g)) (h:∀ g,P g * Q g = 1)
    (hz:∀ g t,g ≠ t → P g * Q t = 0) (ht:∑ g,Q g * P g = 1) (t:G) :
    Q t ∈ arrows (N t) M:=by
  rw [dist_arrow]
  intro f
  have hs (g:G):P g * (Q t * op f.ofConv (N t)) = P g * (op f.ofConv M * Q t):=by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dist_arrow.mp (hp g) f,
      Matrix.mul_assoc (op f.ofConv (N g))]
    by_cases he:g = t
    · subst g
      rw [h,Matrix.one_mul,Matrix.mul_one]
    · rw [hz g t he,Matrix.zero_mul,Matrix.mul_zero]
  have hu:=congrArg (fun X => X * (Q t * op f.ofConv (N t))) ht
  have hv:=congrArg (fun X => X * (op f.ofConv M * Q t)) ht
  simp only [Matrix.sum_mul,Matrix.mul_assoc,Matrix.one_mul] at hu hv
  exact hu.symm.trans ((Finset.sum_congr rfl (fun g _ => by rw [hs])).trans hv)
lemma grid_sum_left {G:Type*} {m n a b:ℕ}
    (s:Finset G) (P:G → Matrix (Fin m) (Fin n) k) (Q:Matrix (Fin a) (Fin b) k) :
    grid (∑ g ∈ s,P g) Q = ∑ g ∈ s,grid (P g) Q:=by
  ext i j
  obtain ⟨⟨i,u⟩,rfl⟩:=(finProdFinEquiv (m:=m) (n:=a)).surjective i
  obtain ⟨⟨j,v⟩,rfl⟩:=(finProdFinEquiv (m:=n) (n:=b)).surjective j
  simp only [grid_apply,Matrix.sum_apply,Finset.sum_mul]
lemma through_tensor_sum {G:Type*} [Fintype G] (M:Valid k A) (N:G → Valid k A)
    (P:∀ g,Rect M (N g)) (Q:∀ g,Rect (N g) M)
    (hp:∀ g,P g ∈ arrows M (N g)) (hq:∀ g,Q g ∈ arrows (N g) M)
    (he:∑ g,Q g * P g = 1) (Y:Valid k A) {S:Set (Valid k A)}
    (hh:∀ g,times (N g) Y ∈ S) :
    (1:Rect (times M Y) (times M Y)) ∈ thru S (times M Y) (times M Y):=by
  have h:(∑ g,grid (Q g) (1:Rect Y Y) * grid (P g) (1:Rect Y Y)) = 1:=by
    simp only [grid_mul,Matrix.one_mul,← grid_sum_left,he,grid_one]
  rw [← h]
  apply (thru S (times M Y) (times M Y)).sum_mem
  intro g _
  exact Submodule.subset_span ⟨_,hh g,_,_,tensor_arrow (hp g) (arrow_id Y),
    tensor_arrow (hq g) (arrow_id Y),rfl⟩
end SumsOfRetracts
section GaloisTransfer
open scoped TensorProduct
variable {L:Type*} [Field L] [Algebra k L] [Module.Finite k A] [Module.Finite k L]
    [IsGalois k L]
set_option maxHeartbeats 800000 in
lemma ScalarModel.galois {X:Valid L (L ⊗[k] A)} (m:ScalarModel X) :
    Rts X (raised L m.M) ∧
      ∀ (Y:Valid L (L ⊗[k] A)) (S:Set (Valid L (L ⊗[k] A))),
        (∀ σ:L ≃ₐ[k] L,times (cRep σ X) Y ∈ S) →
        (1:Rect (times (raised L m.M) Y) (times (raised L m.M) Y)) ∈
          thru S (times (raised L m.M) Y) (times (raised L m.M) Y):=by
  obtain ⟨U,hu,he⟩:=scalar_projection m
  obtain ⟨Q,hq,hz,ht⟩:=conjugate_blocks m.e U he
  let N:=fun σ:L ≃ₐ[k] L => cRep σ X
  let P:∀ σ,Rect (raised L m.M) (N σ):=fun σ => U.map σ
  have hp (σ):P σ ∈ arrows (raised L m.M) (N σ):=by
    have h:=scalarTwist_equation σ hu
    rw [scalarTwist_raised] at h
    exact h
  have hv:=complete_arrow (raised L m.M) N P Q hp hq hz ht
  constructor
  · have h:Rts (N 1) (raised L m.M):=⟨Q 1,P 1,hv 1,hp 1,hq 1⟩
    rwa [show N 1 = X from conjugate_one X] at h
  · exact fun Y S hs => through_tensor_sum _ N P Q hp hv ht Y hs
set_option maxHeartbeats 800000 in
lemma galois_pair (ht:TensorFinite k A) (x:ℕ → Valid L (L ⊗[k] A))
    (hx:∀ i,IsIndecomposable L (x i).val) :
    ∃ i j,i < j ∧ ∃ σ:L ≃ₐ[k] L,Generates (cRep σ (x i)) (x j):=by
  let m:=fun i => Classical.choice (scalar_model (x i))
  obtain ⟨t,h⟩:=ht.retracts (fun i => (m i).M)
  let j:=t.sup id + 1
  let S:Set (Valid L (L ⊗[k] A)) :=
    {Z | ∃ i ∈ t,∃ (σ:L ≃ₐ[k] L) (Y:Valid L (L ⊗[k] A)),times (cRep σ (x i)) Y = Z}
  have hu:(1:Rect (raised L (m j).M) (raised L (m j).M)) ∈
      thru S (raised L (m j).M) (raised L (m j).M):=by
    have hh:=raised_through L (T:=S) (h j)
    rw [Matrix.map_one (algebraMap k L) (map_zero _) (map_one _)] at hh
    apply hh
    rintro _ ⟨i,hi,Y,rfl⟩
    rw [raised_times]
    exact (m i).galois.2 (raised L Y) S (fun σ => ⟨i,hi,σ,raised L Y,rfl⟩)
  obtain ⟨P,Q,hp,hq,he⟩:=(m j).galois.1
  have hv:=through_splice hu hq hp
  rw [he] at hv
  obtain ⟨_,⟨i,hi,σ,Y,rfl⟩,hr⟩:=thRet (hx j) hv
  exact ⟨i,j,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi),σ,Y,hr⟩
theorem tensor_finite_galois (ht:TensorFinite k A) :
    TensorFinite L (L ⊗[k] A):=by
  apply tensor_finite_of_pairs
  intro x hx
  let r:=fun (σ:L ≃ₐ[k] L) (i j:ℕ) => Generates (cRep σ (x i)) (x j)
  have hc:∀ {σ τ i j l},r σ i j → r τ j l → r (τ * σ) i l:=by
    rintro σ τ i j l ⟨Y,h⟩ ht'
    have h':=conjugate_retract τ h
    rw [conjugate_times,conjugate_mul] at h'
    exact Generates.trans ⟨cRep τ Y,h'⟩ ht'
  obtain ⟨i,j,hij,hr⟩:=remove_labels r hc (fun f _ =>
    galois_pair ht (fun i => x (f i)) (fun i => hx (f i)))
  refine ⟨i,j,hij,?_⟩
  change Generates (cRep (1:L ≃ₐ[k] L) (x i)) (x j) at hr
  rwa [conjugate_one] at hr
end GaloisTransfer
section SeparatingComponents
open scoped TensorProduct
variable {K:Type*} [Field K] [Algebra k K] {p:ℕ} [CharP k p]
lemma separable_power [Algebra.IsAlgebraic k K] (hp:p.Prime) (z:K) :
    ∃ n:ℕ,z ^ p ^ n ∈ separableClosure k K:=by
  haveI:Fact p.Prime:=⟨hp⟩
  obtain ⟨n,y,he⟩:=IsPurelyInseparable.pow_mem (separableClosure k K) p z
  refine ⟨n,?_⟩
  rw [← he]
  exact y.property
lemma separable_separator [Algebra.IsAlgebraic k K] (hp:p.Prime)
    (g h:Points k A K) :
    ∃ a:A,g.val a ∈ separableClosure k K ∧ h.val a ∈ separableClosure k K ∧
      (g ≠ h → g.val a ≠ h.val a):=by
  by_cases he:g = h
  · exact ⟨0,by rw [map_zero]; exact zero_mem _,by rw [map_zero]; exact zero_mem _,
      fun hn => (hn he).elim⟩
  have hne:∃ a:A,g.val a ≠ h.val a:=by
    by_contra! hh
    exact he (Units.ext (WithConv.ext (AlgHom.ext hh)))
  obtain ⟨a,ha⟩:=hne
  obtain ⟨m,hm⟩:=separable_power (k:=k) hp (g.val a)
  obtain ⟨n,hn⟩:=separable_power (k:=k) hp (h.val a)
  refine ⟨a ^ p ^ (m + n),?_,?_,fun _ h' => ha ?_⟩
  · rw [map_pow,pow_add,pow_mul]
    exact pow_mem hm _
  · rw [map_pow,add_comm m n,pow_add,pow_mul]
    exact pow_mem hn _
  · haveI:Fact p.Prime:=⟨hp⟩
    haveI:CharP K p:=CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.ne_zero
    rw [map_pow,map_pow] at h'
    exact iterateFrobenius_inj K p (m + n) h'
lemma finite_separable_set [Algebra.IsAlgebraic k K] [Normal k K] (S:Set K)
    (hs:S.Finite) (hl:S ⊆ separableClosure k K) :
    ∃ L:IntermediateField k K,Module.Finite k L ∧ IsGalois k L ∧ S ⊆ L:=by
  let M:=IntermediateField.adjoin k S
  haveI:Finite S:=hs.to_subtype
  haveI:FiniteDimensional k M:=IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let L:=IntermediateField.normalClosure k M K
  have hm:M ≤ separableClosure k K:=IntermediateField.adjoin_le_iff.mpr hl
  have hle:L ≤ separableClosure k K :=
    (IntermediateField.normalClosure_mono M (separableClosure k K) hm).trans_eq
      (separableClosure.normalClosure_eq_self k K)
  refine ⟨L,inferInstance,isGalois_iff.mpr ⟨(le_separableClosure_iff k K L).mp hle,
    inferInstance⟩,?_⟩
  exact Set.Subset.trans (IntermediateField.subset_adjoin k S)
    (IntermediateField.le_normalClosure M)
lemma separating_field [Module.Finite k A] [Algebra.IsAlgebraic k K] [Normal k K]
    (hp:p.Prime) :
    ∃ L:IntermediateField k K,Module.Finite k L ∧ IsGalois k L ∧
      ∀ g h:Points k A K,g ≠ h → ∃ a:A,g.val a ∈ L ∧ h.val a ∈ L ∧ g.val a ≠ h.val a:=by
  choose a hg hh hn using separable_separator (k:=k) (A:=A) (K:=K) hp
  let f:=fun t:Points k A K × Points k A K => t.1.val (a t.1 t.2)
  let u:=fun t:Points k A K × Points k A K => t.2.val (a t.1 t.2)
  let S:=Set.range f ∪ Set.range u
  have hs:S.Finite:=(Set.finite_range f).union (Set.finite_range u)
  have hl:S ⊆ separableClosure k K:=by
    rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact hg _ _
    · exact hh _ _
  obtain ⟨L,hL,hgal,he⟩:=finite_separable_set S hs hl
  exact ⟨L,hL,hgal,fun g h hgh => ⟨a g h,he (Or.inl ⟨(g,h),rfl⟩),
    he (Or.inr ⟨(g,h),rfl⟩),hn _ _ hgh⟩⟩
set_option maxHeartbeats 1000000 in
lemma separate_raised (L:IntermediateField k K)
    (h:∀ g t:Points k A K,g ≠ t →
      ∃ a:A,g.val a ∈ L ∧ t.val a ∈ L ∧ g.val a ≠ t.val a)
    (f u:Points L (L ⊗[k] A) K) (hne:f ≠ u) :
    ∃ b:L ⊗[k] A,f.val b = 1 ∧ u.val b = 0:=by
  let j:A →ₐ[k] L ⊗[k] A:=Algebra.TensorProduct.includeRight
  obtain ⟨g,hg⟩:=point_surj ((f.val.ofConv.restrictScalars k).comp j)
  obtain ⟨t,ht⟩:=point_surj ((u.val.ofConv.restrictScalars k).comp j)
  have hgt:g ≠ t:=by
    intro he
    apply hne
    apply Units.ext
    apply WithConv.ext
    apply AlgHom.ext
    intro z
    have hj (a:A):f.val (j a) = u.val (j a) :=
      DFunLike.congr_fun (hg.symm.trans ((congrArg (fun w:Points k A K =>
        w.val.ofConv) he).trans ht)) a
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul c a =>
      rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,map_smul]
      exact congrArg (c • ·) (hj a)
  obtain ⟨a,ha,hb,hab⟩:=h g t hgt
  let r:L:=⟨g.val a,ha⟩
  let s:L:=⟨t.val a,hb⟩
  have hf:f.val (j a) = algebraMap L K r:=(DFunLike.congr_fun hg a).symm
  have hu:u.val (j a) = algebraMap L K s:=(DFunLike.congr_fun ht a).symm
  have hrs:r - s ≠ 0:=sub_ne_zero.mpr fun he => hab (congrArg Subtype.val he)
  have hleft (g:Points L (L ⊗[k] A) K) (t:L) :
      g.val.ofConv (t ⊗ₜ[k] (1:A)) = algebraMap L K t:=by
    have hsm:t ⊗ₜ[k] (1:A) = t • ((1:L) ⊗ₜ[k] (1:A)):=by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have h1:g.val.ofConv ((1:L) ⊗ₜ[k] (1:A)) = 1:=by
      rw [← Algebra.TensorProduct.one_def]
      exact g.val.ofConv.toRingHom.map_one
    have h2:g.val.ofConv (t • ((1:L) ⊗ₜ[k] (1:A))) =
        t • g.val.ofConv ((1:L) ⊗ₜ[k] (1:A)):=by
      rw [← AlgHom.toLinearMap_apply]
      exact (g.val.ofConv.toLinearMap).map_smul t ((1:L) ⊗ₜ[k] (1:A))
    rw [hsm,h2,h1,Algebra.smul_def,mul_one]
  refine ⟨(r - s)⁻¹ • (j a - s ⊗ₜ[k] (1:A)),?_,?_⟩
  · rw [map_smul,map_sub,hf,hleft f s,← map_sub,Algebra.smul_def,
      ← map_mul,inv_mul_cancel₀ hrs,map_one]
  · rw [map_smul,map_sub,hu,hleft u s,sub_self,smul_zero]
end SeparatingComponents
section ComponentIdempotents
variable {K:Type*} [Field K] [Algebra k K]
structure Components (k:Type*) [Field k] (A K:Type*) [CommRing A] [HopfAlgebra k A]
    [Field K] [Algebra k K] where
  cut:Set (Points k A K) → A
  idem:∀ S,IsIdempotentElem (cut S)
  inside:∀ S (g:Points k A K),g ∈ S → g.val (cut S) = 1
  outside:∀ S (g:Points k A K),g ∉ S → g.val (cut S) = 0
lemma idem_eq_of_points [Module.Finite k A] [IsAlgClosed K]
    {x y:A} (hx:IsIdempotentElem x) (hy:IsIdempotentElem y)
    (h:∀ g:Points k A K,g.val x = g.val y):x = y:=by
  have aux (x y:A) (hx:IsIdempotentElem x) (hy:IsIdempotentElem y)
      (h:∀ g:Points k A K,g.val x = g.val y):x = x * y:=by
    have hz:IsNilpotent (x * (1 - y)):=by
      apply point_nil (k:=k) (A:=A) (K:=K)
      intro g
      rw [map_mul,map_sub,map_one,h g]
      exact (hy.map g.val.ofConv).mul_one_sub_self
    have he:=(hx.mul hy.one_sub).eq_zero_of_isNilpotent hz
    rwa [mul_sub,mul_one,sub_eq_zero] at he
  exact (aux x y hx hy h).trans ((mul_comm _ _).trans
    (aux y x hy hx (fun g => (h g).symm)).symm)
set_option maxHeartbeats 800000 in
lemma interpolate_points [Module.Finite k A]
    (hs:∀ g h:Points k A K,g ≠ h → ∃ a:A,g.val a = 1 ∧ h.val a = 0)
    (S:Set (Points k A K)):∃ y:A,
      (∀ g ∈ S,g.val y = 1) ∧ (∀ g:Points k A K,g ∉ S → g.val y = 0):=by
  classical
  letI:=Fintype.ofFinite (Points k A K)
  have haux (g h:Points k A K):∃ a:A,g.val a = 1 ∧ (g ≠ h → h.val a = 0):=by
    by_cases he:g = h
    · exact ⟨1,map_one _,fun hn => (hn he).elim⟩
    · obtain ⟨a,ha,hb⟩:=hs g h he
      exact ⟨a,ha,fun _ => hb⟩
  choose b hb hb' using haux
  let v (g:Points k A K):=∏ h,b g h
  have hv (g:Points k A K):g.val (v g) = 1:=by
    rw [show v g = ∏ h,b g h from rfl,map_prod]
    exact Finset.prod_eq_one (fun h _ => hb g h)
  have hv' (g h:Points k A K) (hg:g ≠ h):h.val (v g) = 0:=by
    rw [show v g = ∏ l,b g l from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ h) (hb' g h hg)
  refine ⟨1 - ∏ g ∈ Finset.univ.filter (· ∈ S),(1 - v g),?_,?_⟩
  · intro g hg
    rw [map_sub,map_one,map_prod,Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ g,hg⟩) (by rw [map_sub,map_one,hv,sub_self]),
      sub_zero]
  · intro h hh
    rw [map_sub,map_one,map_prod,Finset.prod_eq_one,sub_self]
    intro g hg
    have hne:g ≠ h:=fun he => hh (he ▸ (Finset.mem_filter.mp hg).2)
    rw [map_sub,map_one,hv' g h hne,sub_zero]
set_option maxHeartbeats 800000 in
lemma split_components [Module.Finite k A] [IsAlgClosed K] {p:ℕ} [CharP k p] (hp:p.Prime)
    (hs:∀ g h:Points k A K,g ≠ h → ∃ a:A,g.val a = 1 ∧ h.val a = 0) :
    Nonempty (Components k A K):=by
  haveI:Nontrivial A:=Bialgebra.nontrivial k
  haveI:Fact p.Prime:=⟨hp⟩
  haveI:CharP A p:=CharP.of_ringHom_of_ne_zero (algebraMap k A) p hp.ne_zero
  have aux (S:Set (Points k A K)):∃ x:A,IsIdempotentElem x ∧
      (∀ g ∈ S,g.val x = 1) ∧ (∀ g:Points k A K,g ∉ S → g.val x = 0):=by
    obtain ⟨y,hy,hy'⟩:=interpolate_points hs S
    have hn:IsNilpotent (y * y - y):=by
      apply point_nil (k:=k) (A:=A) (K:=K)
      intro g
      rw [map_sub,map_mul]
      by_cases hg:g ∈ S
      · rw [hy g hg,one_mul,sub_self]
      · rw [hy' g hg,zero_mul,sub_self]
    obtain ⟨n,hn⟩:=hn
    have he:(y * y - y) ^ p ^ n = 0 :=
      pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hn
    rw [sub_pow_char_pow,mul_pow,sub_eq_zero] at he
    exact ⟨y ^ p ^ n,he,fun g hg => by rw [map_pow,hy g hg,one_pow],
      fun g hg => by rw [map_pow,hy' g hg,zero_pow (pow_pos hp.pos _).ne']⟩
  choose e he hi ho using aux
  exact ⟨e,he,hi,ho⟩
open scoped TensorProduct
set_option maxHeartbeats 800000 in
theorem split_after_galois [Module.Finite k A] [IsAlgClosure k K] {p:ℕ} [CharP k p]
    (hp:p.Prime) :
    ∃ L:IntermediateField k K,Module.Finite k L ∧ IsGalois k L ∧
      Nonempty (Components L (L ⊗[k] A) K):=by
  haveI:IsAlgClosed K:=IsAlgClosure.isAlgClosed k
  obtain ⟨L,hL,hgal,hs⟩:=separating_field (k:=k) (K:=K) (A:=A) hp
  haveI:Module.Finite k L:=hL
  haveI:CharP L p:=CharP.of_ringHom_of_ne_zero (algebraMap k L) p hp.ne_zero
  exact ⟨L,hL,hgal,split_components hp (separate_raised L hs)⟩
end ComponentIdempotents
section ComponentsAndProducts
open scoped TensorProduct
open WithConv
variable {K:Type*} [Field K] [Algebra k K]
lemma point_antipode (g:Points k A K) (x:A) :
    g.val (HopfAlgebra.antipode k x) = (g⁻¹).val x:=by
  let t:=toConv (g.val.ofConv.comp (HopfAlgebra.antipodeAlgHom k A))
  have he:t * g.val = 1:=by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    let d:=Coalgebra.Repr.arbitrary k a
    have h:=congrArg g.val.ofConv (HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit d)
    rw [map_sum,g.val.ofConv.commutes] at h
    change (t * g.val) a = (1:Maps k A K) a
    rw [point_mul_eval _ _ d,point_unit_eval,← h]
    exact Finset.sum_congr rfl fun i _ => (map_mul g.val.ofConv _ _).symm
  change t x = g.inv x
  rw [left_inv_eq_right_inv he g.val_inv]
lemma tensor_characters (φ:A ⊗[k] A →ₐ[k] K) :
    ∃ g h:Points k A K,
      (∀ a b:A,φ (a ⊗ₜ[k] b) = g.val a * h.val b) ∧
      ∀ a,φ (Coalgebra.comul (R:=k) a) = (g * h).val a:=by
  obtain ⟨g,hg⟩:=point_surj (φ.comp (Algebra.TensorProduct.includeLeft:A →ₐ[k] A ⊗[k] A))
  obtain ⟨h,hh⟩:=point_surj (φ.comp (Algebra.TensorProduct.includeRight:A →ₐ[k] A ⊗[k] A))
  have ht (a b:A):φ (a ⊗ₜ[k] b) = g.val a * h.val b:=by
    rw [hg,hh]
    change φ (a ⊗ₜ[k] b) = φ (a ⊗ₜ[k] (1:A)) * φ ((1:A) ⊗ₜ[k] b)
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  refine ⟨g,h,ht,fun a => ?_⟩
  let d:=Coalgebra.Repr.arbitrary k a
  rw [Units.val_mul,point_mul_eval _ _ d,← d.eq,map_sum]
  exact Finset.sum_congr rfl fun _ _ => ht _ _
lemma idem_tmul {x y:A} (hx:IsIdempotentElem x) (hy:IsIdempotentElem y) :
    IsIdempotentElem (x ⊗ₜ[k] y):=by
  rw [isIdempotentElem_iff,Algebra.TensorProduct.tmul_mul_tmul,hx.eq,hy.eq]
namespace Components
variable (C:Components k A K)
def pc (g:Points k A K):=C.cut {g}
lemma piece_idem (g:Points k A K):IsIdempotentElem (C.pc g):=C.idem _
lemma piece_self (g:Points k A K):g.val (C.pc g) = 1 :=
  C.inside _ _ (Set.mem_singleton g)
lemma piece_other {g h:Points k A K} (hn:g ≠ h):g.val (C.pc h) = 0 :=
  C.outside _ _ hn
lemma cut_counit {S:Set (Points k A K)} (h:(1:Points k A K) ∈ S) :
    Coalgebra.counit (R:=k) (C.cut S) = 1:=by
  apply (algebraMap k K).injective
  rw [map_one]
  exact C.inside S 1 h
variable [Module.Finite k A] [IsAlgClosed K]
lemma cut_inter (S T:Set (Points k A K)):C.cut S * C.cut T = C.cut (S ∩ T):=by
  apply idem_eq_of_points (k:=k) (A:=A) (K:=K) ((C.idem _).mul (C.idem _)) (C.idem _)
  intro g
  rw [map_mul]
  by_cases hs:g ∈ S
  · rw [C.inside S g hs,one_mul]
    by_cases ht:g ∈ T
    · rw [C.inside T g ht,C.inside (S ∩ T) g ⟨hs,ht⟩]
    · rw [C.outside T g ht,C.outside (S ∩ T) g (fun h => ht h.2)]
  · rw [C.outside S g hs,zero_mul,C.outside (S ∩ T) g (fun h => hs h.1)]
lemma cut_empty:C.cut ∅ = 0:=by
  apply idem_eq_of_points (k:=k) (A:=A) (K:=K) (C.idem _) (show IsIdempotentElem (0:A) from zero_mul 0)
  intro g
  rw [map_zero]
  exact C.outside _ _ (Set.notMem_empty _)
lemma cut_le {S T:Set (Points k A K)} (h:S ⊆ T) :
    C.cut S * C.cut T = C.cut S:=by
  rw [C.cut_inter,Set.inter_eq_left.mpr h]
lemma piece_cut (g:Points k A K) {S:Set (Points k A K)} (h:g ∈ S) :
    C.pc g * C.cut S = C.pc g:=C.cut_le (Set.singleton_subset_iff.mpr h)
lemma piece_cut_zero (g:Points k A K) {S:Set (Points k A K)} (h:g ∉ S) :
    C.pc g * C.cut S = 0:=by
  rw [pc,C.cut_inter,Set.singleton_inter_of_notMem h,C.cut_empty]
lemma orthogonal:OrthogonalIdempotents C.pc:=by
  refine ⟨C.piece_idem,fun g t h => C.piece_cut_zero g (S:={t}) h⟩
lemma sum_pieces [Fintype (Points k A K)]:∑ g,C.pc g = 1:=by
  apply idem_eq_of_points (k:=k) (A:=A) (K:=K) C.orthogonal.isIdempotentElem_sum IsIdempotentElem.one
  intro g
  rw [map_sum,map_one,Finset.sum_eq_single g,C.piece_self]
  · exact fun h _ hh => C.piece_other hh.symm
  · simp
lemma cut_antipode (H:Subgroup (Points k A K)) :
    HopfAlgebra.antipode k (C.cut H) = C.cut H:=by
  apply idem_eq_of_points (k:=k) (A:=A) (K:=K) ((C.idem _).map (HopfAlgebra.antipodeAlgHom k A)) (C.idem _)
  intro g
  change g.val (HopfAlgebra.antipode k (C.cut H)) = g.val (C.cut H)
  rw [point_antipode]
  by_cases h:g ∈ H
  · rw [C.inside H _ (H.inv_mem h),C.inside H g h]
  · rw [C.outside H _ (mt H.inv_mem_iff.mp h),C.outside H g h]
end Components
end ComponentsAndProducts
section ComponentProducts
open scoped TensorProduct
open WithConv
lemma dual_weight (f b:Dist k A) (x y:A) (z:A ⊗[k] A) :
    TensorProduct.dualDistrib k A A
      ((trIn x f).ofConv ⊗ₜ[k] (trIn y b).ofConv) z =
    TensorProduct.dualDistrib k A A (f.ofConv ⊗ₜ[k] b.ofConv) ((x ⊗ₜ[k] y) * z):=by
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero,map_zero,map_zero]
  | add z w hz hw => rw [mul_add,map_add,map_add,hz,hw]
  | tmul a d => rewrite [Algebra.TensorProduct.tmul_mul_tmul]; rfl
lemma dual_component_rule {x y u v a:A}
    (h:(x ⊗ₜ[k] y) * Coalgebra.comul (R:=k) a = u ⊗ₜ[k] v)
    (f b:Dist k A) :
    trIn a (trIn x f * trIn y b) =
      trIn u f * trIn v b:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro z
  change (trIn x f * trIn y b) (a * z) =
    (trIn u f * trIn v b) z
  rw [dist_mul,dist_mul,dual_weight,dual_weight,Bialgebra.comul_mul,
    ← mul_assoc,h]
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
  (C:Components k A K) {S T U:Set (Points k A K)}
lemma cut_product {x y u v:A} (hx:IsIdempotentElem x) (hy:IsIdempotentElem y)
    (hu:IsIdempotentElem u) (hv:IsIdempotentElem v)
    (h:∀ g t:Points k A K,g.val x * t.val y * (g * t).val (C.cut S) =
      g.val u * t.val v) :
    (x ⊗ₜ[k] y) * Coalgebra.comul (R:=k) (C.cut S) = u ⊗ₜ[k] v:=by
  have hi:IsIdempotentElem (Coalgebra.comul (R:=k) (C.cut S)) :=
    (C.idem S).map (Bialgebra.comulAlgHom k A)
  apply idem_eq_of_points (k:=k) (K:=K) ((idem_tmul hx hy).mul hi) (idem_tmul hu hv)
  intro φ
  obtain ⟨g,t,ha,hb⟩:=tensor_characters φ.val.ofConv
  rw [map_mul,ha,hb,ha]
  exact h g t
lemma cut_left (h:∀ g ∈ T,∀ t:Points k A K,g * t ∈ S ↔ t ∈ U) :
    (C.cut T ⊗ₜ[k] (1:A)) * Coalgebra.comul (R:=k) (C.cut S) =
      C.cut T ⊗ₜ[k] C.cut U:=by
  apply C.cut_product (C.idem _) IsIdempotentElem.one (C.idem _) (C.idem _)
  intro g t
  rw [map_one,mul_one]
  by_cases hg:g ∈ T
  · by_cases ht:t ∈ U
    · rw [C.inside _ _ ((h g hg t).mpr ht),C.inside _ _ ht]
    · rw [C.outside _ _ (mt (h g hg t).mp ht),C.outside _ _ ht]
  · rw [C.outside _ _ hg,zero_mul,zero_mul]
lemma cut_right (h:∀ t ∈ T,∀ g:Points k A K,g * t ∈ S ↔ g ∈ U) :
    ((1:A) ⊗ₜ[k] C.cut T) * Coalgebra.comul (R:=k) (C.cut S) =
      C.cut U ⊗ₜ[k] C.cut T:=by
  apply C.cut_product IsIdempotentElem.one (C.idem _) (C.idem _) (C.idem _)
  intro g t
  rw [map_one,one_mul,mul_comm (t.val (C.cut T))]
  by_cases ht:t ∈ T
  · by_cases hg:g ∈ U
    · rw [C.inside _ _ ((h t ht g).mpr hg),C.inside _ _ hg]
    · rw [C.outside _ _ (mt (h t ht g).mp hg),C.outside _ _ hg]
  · rw [C.outside _ _ ht,mul_zero,mul_zero]
lemma dist_cut_left (h:∀ g ∈ T,∀ t:Points k A K,g * t ∈ S ↔ t ∈ U) (f b:Dist k A) :
    trIn (C.cut S) (trIn (C.cut T) f * b) =
      trIn (C.cut T) f * trIn (C.cut U) b:=by
  simpa only [translate_unit] using dual_component_rule (C.cut_left h) f b
lemma dist_cut_right (h:∀ t ∈ T,∀ g:Points k A K,g * t ∈ S ↔ g ∈ U) (f b:Dist k A) :
    trIn (C.cut S) (f * trIn (C.cut T) b) =
      trIn (C.cut U) f * trIn (C.cut T) b:=by
  simpa only [translate_unit] using dual_component_rule (C.cut_right h) f b
end Components
end ComponentProducts
section OpenSubgroups
open scoped TensorProduct
open WithConv
namespace Components
variable {K:Type*} [Field K] [Algebra k K] (C:Components k A K)
  (H:Subgroup (Points k A K))
def ideal:Ideal A:=LinearMap.ker (LinearMap.mulLeft A (C.cut H))
abbrev coord:=A ⧸ C.ideal H
def proj:A →ₐ[k] C.coord H:=Ideal.Quotient.mkₐ k (C.ideal H)
lemma proj_surjective:Function.Surjective (C.proj H) :=
  Ideal.Quotient.mkₐ_surjective k (C.ideal H)
lemma proj_zero (x:A):C.proj H x = 0 ↔ C.cut H * x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem
lemma proj_eq (x y:A):C.proj H x = C.proj H y ↔ C.cut H * x = C.cut H * y:=by
  rw [← sub_eq_zero,← map_sub,proj_zero,mul_sub,sub_eq_zero]
lemma proj_cut:C.proj H (C.cut H) = 1:=by
  rw [← map_one (C.proj H),proj_eq,mul_one]
  exact (C.idem H).eq
lemma proj_finite [Module.Finite k A]:Module.Finite k (C.coord H) :=
  Module.Finite.of_surjective (C.proj H).toLinearMap (C.proj_surjective H)
variable [Module.Finite k A] [IsAlgClosed K]
lemma proj_cut_comul :
    Algebra.TensorProduct.map (C.proj H) (C.proj H)
      (Coalgebra.comul (R:=k) (C.cut H)) = 1:=by
  have h:=C.cut_left (S:=H) (T:=H) (U:=H)
    (fun _ hg _ => H.mul_mem_cancel_left hg)
  have he:=congrArg (Algebra.TensorProduct.map (C.proj H) (C.proj H)) h
  rw [map_mul,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
    C.proj_cut,map_one,← Algebra.TensorProduct.one_def,one_mul] at he
  exact he
set_option maxHeartbeats 800000 in
instance hopfIdeal:Ideal.IsHopfIdeal k (C.ideal H) where
  counit_eq_zero:=by
    intro x hx
    change C.cut H * x = 0 at hx
    have h:=congrArg (Coalgebra.counit (R:=k)) hx
    rwa [Bialgebra.counit_mul,C.cut_counit (S:=H) H.one_mem,one_mul,map_zero] at h
  map_mkQ_comul_eq_zero:=by
    intro x hx
    change C.cut H * x = 0 at hx
    let F:=Algebra.TensorProduct.map (C.proj H) (C.proj H)
    have h:=congrArg F (congrArg (Coalgebra.comul (R:=k)) hx)
    have he:F (Coalgebra.comul (R:=k) (C.cut H)) = 1:=C.proj_cut_comul H
    rw [Bialgebra.comul_mul,map_mul,he,one_mul,map_zero,map_zero] at h
    exact h
  antipode_mem:=by
    intro x hx
    change C.cut H * x = 0 at hx
    change C.cut H * HopfAlgebra.antipode k x = 0
    have h:=congrArg (HopfAlgebra.antipode k) hx
    rwa [HopfAlgebra.antipode_mul_distrib,C.cut_antipode,map_zero] at h
abbrev rRep (M:Valid k A):Valid k (C.coord H) :=
  ⟨⟨M.val.1,M.val.2.map (C.proj H)⟩,by
    constructor
    · exact M.property.1
    · intro i j
      change TensorProduct.map (C.proj H).toLinearMap (C.proj H).toLinearMap
        (Coalgebra.comul (R:=k) (M.val.2 i j)) = _
      rewrite [M.property.2,map_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl⟩
lemma restrict_arrow {M N:Valid k A} {P:Rect M N} (hp:P ∈ arrows M N) :
    P ∈ arrows (C.rRep H M) (C.rRep H N):=by
  have h:=congrArg (fun Q:Matrix (Ix N) (Ix M) A => Q.map (C.proj H)) (arrow_iff.mp hp)
  rw [Matrix.map_mul,Matrix.map_mul,map_scalars] at h
  exact h
def prePoints:Maps k (C.coord H) K →* Maps k A K where
  toFun g:=toConv (g.ofConv.comp (C.proj H))
  map_one':=WithConv.ext (AlgHom.ext (fun _ => rfl))
  map_mul' g h:=WithConv.ext (AlgHom.convMul_comp_bialgHom_distrib g h
    (Bialgebra.Quotient.mkBialgHom (R:=k) (C.ideal H)))
lemma points_p_group {p:ℕ} (h:IsPGroup p H):IsPGroup p (Points k (C.coord H) K):=by
  let F:=Units.map (C.prePoints H)
  have hm (g:Points k (C.coord H) K):F g ∈ H:=by
    by_contra hg
    have hh:=C.outside H (F g) hg
    change g.val (C.proj H (C.cut H)) = 0 at hh
    rw [C.proj_cut,map_one] at hh
    exact one_ne_zero hh
  apply h.of_injective (F.codRestrict H hm)
  intro g t he
  have hh:F g = F t:=congrArg Subtype.val he
  apply Units.ext
  apply WithConv.ext
  apply Ideal.Quotient.algHom_ext k
  exact congrArg (fun z:Points k A K => z.val.ofConv) hh
end Components
end OpenSubgroups
section ComponentGrading
open scoped TensorProduct
open WithConv
lemma op_add_dist (f b:Dist k A) (M:Valid k A) :
    op (f + b).ofConv M = op f.ofConv M + op b.ofConv M :=
  Matrix.ext fun _ _ => rfl
lemma op_zero_dist (M:Valid k A):op (0:Dist k A).ofConv M = 0 :=
  Matrix.ext fun _ _ => rfl
lemma op_smul_dist (c:k) (f:Dist k A) (M:Valid k A) :
    op (c • f).ofConv M = c • op f.ofConv M :=
  Matrix.ext fun _ _ => rfl
namespace Components
variable {K:Type*} [Field K] [Algebra k K] (C:Components k A K)
def Grade (g:Points k A K) (f:Dist k A):Prop :=
  trIn (C.pc g) f = f
lemma grade_project (g:Points k A K) (f:Dist k A) :
    C.Grade g (trIn (C.pc g) f):=by
  rw [Grade,translate_arg,(C.piece_idem g).eq]
def productsOf (g t:Points k A K):Set (Dist k A) :=
  {b | ∃ x y:Dist k A,C.Grade g x ∧ C.Grade t y ∧ x * y = b}
set_option maxHeartbeats 800000 in
lemma one_products [Module.Finite k A] (g:Points k A K) :
    (1:Dist k A) ∈ Submodule.span k (C.productsOf g g⁻¹):=by
  by_contra hn
  let S:=Submodule.span k (C.productsOf g g⁻¹)
  obtain ⟨φ,hφ,hs⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨a,ha⟩:=dist_coefficient φ
  have hz:(C.pc g ⊗ₜ[k] C.pc g⁻¹) * Coalgebra.comul (R:=k) a = 0:=by
    apply dist_tensor_ext (k:=k)
    intro f b
    rw [map_zero,← dual_weight,← dist_mul,ha]
    have hmem:trIn (C.pc g) f * trIn (C.pc g⁻¹) b ∈ S :=
      Submodule.subset_span ⟨_,_,C.grade_project _ f,C.grade_project _ b,rfl⟩
    have him:=Submodule.mem_map_of_mem (f:=φ) hmem
    rw [show S.map φ = ⊥ from hs,Submodule.mem_bot] at him
    exact him
  let F:=Algebra.TensorProduct.lift g.val.ofConv (g⁻¹).val.ofConv (fun _ _ => Commute.all _ _)
  have he:F (Coalgebra.comul (R:=k) a) = (g * g⁻¹).val a:=by
    rw [Units.val_mul,AlgHom.convMul_apply]
  have hh:=congrArg F hz
  have hq:F (C.pc g ⊗ₜ[k] C.pc g⁻¹) = 1:=by
    change g.val (C.pc g) * (g⁻¹).val (C.pc g⁻¹) = 1
    rw [C.piece_self,C.piece_self,one_mul]
  rw [map_mul,hq,one_mul,he,mul_inv_cancel,map_zero] at hh
  apply hφ
  rw [← ha,dist_one]
  apply (algebraMap k K).injective
  rw [map_zero]
  exact hh
lemma grade_cancel [Module.Finite k A] (g:Points k A K) {M N:Valid k A} {P Q:Rect M N}
    (h:∀ f,C.Grade g f → P * op f.ofConv M = Q * op f.ofConv M):P = Q:=by
  have hh:P * op (1:Dist k A).ofConv M = Q * op (1:Dist k A).ofConv M:=by
    refine Submodule.span_induction
      (p:=fun z _ => P * op z.ofConv M = Q * op z.ofConv M) ?_ ?_ ?_ ?_ (C.one_products g)
    · rintro _ ⟨x,y,hx,_,rfl⟩
      rw [eval_mul,← Matrix.mul_assoc,h x hx,Matrix.mul_assoc]
    · rw [op_zero_dist,Matrix.mul_zero,Matrix.mul_zero]
    · intro x y _ _ hx hy
      rw [op_add_dist,Matrix.mul_add,Matrix.mul_add,hx,hy]
    · intro c x _ hx
      rw [op_smul_dist,Matrix.mul_smul,Matrix.mul_smul,hx]
  rwa [eval_one,Matrix.mul_one,Matrix.mul_one] at hh
variable [Module.Finite k A] [IsAlgClosed K]
lemma grade_mul {g t:Points k A K} {f b:Dist k A}
    (hf:C.Grade g f) (hb:C.Grade t b):C.Grade (g * t) (f * b):=by
  have h:∀ u ∈ ({g}:Set (Points k A K)),∀ v:Points k A K,
      u * v ∈ ({g * t}:Set (Points k A K)) ↔ v ∈ ({t}:Set (Points k A K)):=by
    intro u hu v
    rw [Set.mem_singleton_iff.mp hu,Set.mem_singleton_iff,Set.mem_singleton_iff,
      mul_right_inj]
  have he:=C.dist_cut_left h f b
  change trIn (C.pc (g * t)) (trIn (C.pc g) f * b) =
    trIn (C.pc g) f * trIn (C.pc t) b at he
  rw [show trIn (C.pc g) f = f from hf,
    show trIn (C.pc t) b = b from hb] at he
  exact he
lemma grade_span (g t:Points k A K) {f:Dist k A} (hf:C.Grade (g * t) f) :
    f ∈ Submodule.span k (C.productsOf g t):=by
  let S:=Submodule.span k (C.productsOf g t)
  have h:(1:Dist k A) * f ∈ S:=by
    refine Submodule.span_induction (p:=fun z _ => z * f ∈ S) ?_ ?_ ?_ ?_ (C.one_products g)
    · rintro _ ⟨x,y,hx,hy,rfl⟩
      have hz:C.Grade t (y * f):=by
        simpa only [inv_mul_cancel_left] using C.grade_mul hy hf
      exact Submodule.subset_span ⟨x,y * f,hx,hz,(mul_assoc _ _ _).symm⟩
    · rw [zero_mul]
      exact S.zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]
      exact S.add_mem hx hy
    · intro c x _ hx
      rw [smul_mul_assoc]
      exact S.smul_mem _ hx
  rwa [one_mul] at h
end Components
end ComponentGrading
section MovingArrows
namespace Components
variable {K:Type*} [Field K] [Algebra k K] (C:Components k A K)
def Moves (M N:Valid k A) (g:Points k A K) (P Q:Rect M N):Prop :=
  ∀ f:Dist k A,C.Grade g f → op f.ofConv N * P = Q * op f.ofConv M
variable {C} {M N D:Valid k A} {g t:Points k A K} {P Q R:Rect M N}
lemma Moves.ident (C:Components k A K) (M:Valid k A) (g:Points k A K) :
    C.Moves M M g 1 1:=fun _ _ => (Matrix.mul_one _).trans (Matrix.one_mul _).symm
lemma Moves.zero (C:Components k A K) (M N:Valid k A) (g:Points k A K) :
    C.Moves M N g 0 0:=fun _ _ => (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
lemma Moves.of_arrow (C:Components k A K) (g:Points k A K) (hp:P ∈ arrows M N) :
    C.Moves M N g P P:=fun f _ => (dist_arrow.mp hp f).symm
lemma Moves.comp {U V:Rect D M} (hp:C.Moves M N g P Q) (hu:C.Moves D M g U V) :
    C.Moves D N g (P * U) (Q * V):=by
  intro f hf
  rw [← Matrix.mul_assoc,hp f hf,Matrix.mul_assoc,hu f hf,Matrix.mul_assoc]
lemma Moves.add {X Y:Rect M N} (hp:C.Moves M N g P Q) (hx:C.Moves M N g X Y) :
    C.Moves M N g (P + X) (Q + Y):=by
  intro f hf
  rw [Matrix.mul_add,Matrix.add_mul,hp f hf,hx f hf]
lemma Moves.sum {ι:Type*} {s:Finset ι} {U V:ι → Rect M N}
    (h:∀ i ∈ s,C.Moves M N g (U i) (V i)) :
    C.Moves M N g (∑ i ∈ s,U i) (∑ i ∈ s,V i):=by
  intro f hf
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h i hi f hf
lemma Moves.unique [Module.Finite k A] (hp:C.Moves M N g P Q) (hp':C.Moves M N g P R) :
    Q = R :=
  C.grade_cancel (M:=M) (N:=N) g (fun f hf => (hp f hf).symm.trans (hp' f hf))
variable [Module.Finite k A] [IsAlgClosed K]
lemma Moves.next (hp:C.Moves M N g P Q) (hq:C.Moves M N t Q R) :
    C.Moves M N (t * g) P R:=by
  intro f hf
  refine Submodule.span_induction
    (p:=fun z _ => op z.ofConv N * P = R * op z.ofConv M) ?_ ?_ ?_ ?_ (C.grade_span t g hf)
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [eval_mul,eval_mul,Matrix.mul_assoc,hp y hy,← Matrix.mul_assoc,hq x hx,
      Matrix.mul_assoc]
  · rw [op_zero_dist,op_zero_dist,Matrix.zero_mul,Matrix.mul_zero]
  · intro x y _ _ hx hy
    rw [op_add_dist,op_add_dist,Matrix.add_mul,Matrix.mul_add,hx,hy]
  · intro c x _ hx
    rw [op_smul_dist,op_smul_dist,Matrix.smul_mul,Matrix.mul_smul,hx]
lemma Moves.back (hp:C.Moves M N g P Q) (h:C.Moves M N 1 P P) :
    C.Moves M N g⁻¹ Q P:=by
  intro f hf
  apply C.grade_cancel (M:=M) (N:=N) g
  intro b hb
  have he:C.Grade 1 (f * b):=by simpa only [inv_mul_cancel] using C.grade_mul hf hb
  rw [Matrix.mul_assoc,← hp b hb,← Matrix.mul_assoc,← eval_mul,h _ he,
    eval_mul,Matrix.mul_assoc]
set_option maxHeartbeats 800000 in
lemma Moves.exists_next (h:C.Moves M N 1 P P) (g:Points k A K) :
    ∃ Q,C.Moves M N g P Q:=by
  have aux (z:Dist k A) (hz:z ∈ Submodule.span k (C.productsOf g g⁻¹)) :
      ∃ Q:Rect M N,∀ f,C.Grade g f →
        op (z * f).ofConv N * P = Q * op f.ofConv M:=by
    refine Submodule.span_induction (p:=fun z _ => ∃ Q:Rect M N,∀ f,C.Grade g f →
      op (z * f).ofConv N * P = Q * op f.ofConv M) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x,y,hx,hy,rfl⟩
      refine ⟨op x.ofConv N * P * op y.ofConv M,fun f hf => ?_⟩
      have he:C.Grade 1 (y * f):=by simpa only [inv_mul_cancel] using C.grade_mul hy hf
      rw [mul_assoc,eval_mul,Matrix.mul_assoc,h _ he,eval_mul]
      simp only [Matrix.mul_assoc]
    · exact ⟨0,fun f _ => by rw [zero_mul,op_zero_dist,Matrix.zero_mul,Matrix.zero_mul]⟩
    · rintro x y _ _ ⟨U,hu⟩ ⟨V,hv⟩
      exact ⟨U + V,fun f hf => by
        rw [add_mul,op_add_dist,Matrix.add_mul,Matrix.add_mul,hu f hf,hv f hf]⟩
    · rintro c x _ ⟨U,hu⟩
      exact ⟨c • U,fun f hf => by
        rw [smul_mul_assoc,op_smul_dist,Matrix.smul_mul,Matrix.smul_mul,hu f hf]⟩
  obtain ⟨Q,hq⟩:=aux 1 (C.one_products g)
  exact ⟨Q,fun f hf => by simpa only [one_mul] using hq f hf⟩
end Components
end MovingArrows
section LocalMatrixEquations
lemma map_right_matrix {ι κ ν:Type*} [Fintype κ] (X:Matrix ι κ A) (P:Matrix κ ν k)
    (f:A →ₗ[k] k) :
    (X * P.map (algebraMap k A)).map f = X.map f * P:=by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
lemma map_left_matrix {ι κ ν:Type*} [Fintype κ] (P:Matrix ι κ k) (X:Matrix κ ν A)
    (f:A →ₗ[k] k) :
    (P.map (algebraMap k A) * X).map f = P * X.map f:=by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
lemma grid_smul_left {m n a b:ℕ} (e:A) (P:Matrix (Fin m) (Fin n) A)
    (Q:Matrix (Fin a) (Fin b) A):grid (e • P) Q = e • grid P Q:=by
  rw [grid,grid,Matrix.smul_kronecker,Matrix.submatrix_smul]
  rfl
lemma grid_smul_right {m n a b:ℕ} (e:A) (P:Matrix (Fin m) (Fin n) A)
    (Q:Matrix (Fin a) (Fin b) A):grid P (e • Q) = e • grid P Q:=by
  rw [grid,grid,Matrix.kronecker_smul,Matrix.submatrix_smul]
  rfl
lemma grid_zero_right {m n a b:ℕ} (P:Matrix (Fin m) (Fin n) k) :
    grid P (0:Matrix (Fin a) (Fin b) k) = 0:=by
  rewrite [grid,Matrix.kronecker_zero]
  rfl
namespace Components
variable {K:Type*} [Field K] [Algebra k K] {C:Components k A K}
  {M N D T:Valid k A} {g:Points k A K} {P Q:Rect M N}
set_option maxHeartbeats 800000 in
lemma move_iff:C.Moves M N g P Q ↔
    C.pc g • (N.val.2 * P.map (algebraMap k A)) =
      C.pc g • (Q.map (algebraMap k A) * M.val.2):=by
  have eq (f:Dist k A) :
      (C.pc g • (N.val.2 * P.map (algebraMap k A))).map f.ofConv =
        (C.pc g • (Q.map (algebraMap k A) * M.val.2)).map f.ofConv ↔
      op (trIn (C.pc g) f).ofConv N * P =
        Q * op (trIn (C.pc g) f).ofConv M:=by
    change (N.val.2 * P.map (algebraMap k A)).map (trIn (C.pc g) f).ofConv =
      (Q.map (algebraMap k A) * M.val.2).map (trIn (C.pc g) f).ofConv ↔ _
    rewrite [map_right_matrix,map_left_matrix]
    rfl
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    apply dist_ext (k:=k)
    intro f
    exact Matrix.ext_iff.mpr ((eq f).mpr (h _ (C.grade_project _ f))) i j
  · intro h f hf
    have he:=(eq f).mp (by rw [h])
    rwa [show trIn (C.pc g) f = f from hf] at he
lemma Moves.tensor {U V:Rect D T} (hp:C.Moves M N g P Q) (hu:C.Moves D T g U V) :
    C.Moves (times M D) (times N T) g (grid P U) (grid Q V):=by
  rw [move_iff] at hp hu ⊢
  change C.pc g • (grid N.val.2 T.val.2 * (grid P U).map (algebraMap k A)) =
    C.pc g • ((grid Q V).map (algebraMap k A) * grid M.val.2 D.val.2)
  rw [grid_map,grid_map,grid_mul,grid_mul,← grid_smul_left,hp,grid_smul_left,
    ← grid_smul_right,hu,grid_smul_right]
variable [Module.Finite k A] [IsAlgClosed K]
lemma sum_local (C:Components k A K) {ι κ:Type*} {X Y:Matrix ι κ A}
    (h:∀ g,C.pc g • X = C.pc g • Y):X = Y:=by
  letI:=Fintype.ofFinite (Points k A K)
  have he:(∑ g,C.pc g • X) = ∑ g,C.pc g • Y :=
    Finset.sum_congr rfl (fun i _ => h i)
  rwa [← Finset.sum_smul,← Finset.sum_smul,C.sum_pieces,one_smul,one_smul] at he
lemma arrow_of_moves (C:Components k A K) (h:∀ g,C.Moves M N g P P) :
    P ∈ arrows M N:=by
  rw [arrow_iff]
  exact (C.sum_local (fun g => move_iff.mp (h g))).symm
lemma restrict_arrow_iff_cut (C:Components k A K) (H:Subgroup (Points k A K)) :
    P ∈ arrows (C.rRep H M) (C.rRep H N) ↔
      C.cut H • (N.val.2 * P.map (algebraMap k A)) =
        C.cut H • (P.map (algebraMap k A) * M.val.2):=by
  have he:∀ X Y:Matrix (Ix N) (Ix M) A,
      X.map (C.proj H) = Y.map (C.proj H) ↔ C.cut H • X = C.cut H • Y:=by
    intro X Y
    rw [← Matrix.ext_iff,← Matrix.ext_iff]
    exact forall_congr' fun i => forall_congr' fun j => C.proj_eq H (X i j) (Y i j)
  rewrite [← he,Matrix.map_mul,Matrix.map_mul,map_scalars,arrow_iff,eq_comm]
  rfl
set_option maxHeartbeats 800000 in
lemma restrict_arrow_iff (C:Components k A K) (H:Subgroup (Points k A K)) :
    P ∈ arrows (C.rRep H M) (C.rRep H N) ↔
      ∀ g ∈ H,C.Moves M N g P P:=by
  rw [C.restrict_arrow_iff_cut]
  constructor
  · intro h g hg
    rw [move_iff]
    have he:=congrArg (fun X:Matrix (Ix N) (Ix M) A => C.pc g • X) h
    rwa [smul_smul,smul_smul,C.piece_cut g hg] at he
  · intro h
    apply C.sum_local
    intro g
    rw [smul_smul,smul_smul]
    by_cases hg:g ∈ H
    · rw [C.piece_cut g hg]
      exact move_iff.mp (h g hg)
    · rw [C.piece_cut_zero g hg,zero_smul,zero_smul]
lemma restrict_smaller (C:Components k A K) {H J:Subgroup (Points k A K)}
    (h:J ≤ H) (hp:P ∈ arrows (C.rRep H M) (C.rRep H N)) :
    P ∈ arrows (C.rRep J M) (C.rRep J N) :=
  (C.restrict_arrow_iff J).mpr fun g hg => (C.restrict_arrow_iff H).mp hp g (h hg)
end Components
end LocalMatrixEquations
section CosetSums
variable {G:Type*} [Group G]
structure Cosets (H J:Subgroup G) (s:Finset G):Prop where
  inside:∀ a ∈ s,a ∈ H
  distinct:∀ a ∈ s,∀ b ∈ s,a⁻¹ * b ∈ J → a = b
  cover:∀ a ∈ H,∃ b ∈ s,a⁻¹ * b ∈ J
lemma full_cosets [Finite G] (J:Subgroup G) :
    ∃ s,Cosets ⊤ J s ∧ s.card = J.index:=by
  classical
  letI:=Fintype.ofFinite (G ⧸ J)
  let q:G → G ⧸ J:=QuotientGroup.mk
  let r:G ⧸ J → G:=fun x => x.out
  have hr:Function.LeftInverse q r:=QuotientGroup.out_eq'
  refine ⟨Finset.univ.image r,⟨fun _ _ => Subgroup.mem_top _,?_,?_⟩,?_⟩
  · intro a ha b hb h
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hb
    have he:q (r x) = q (r y):=QuotientGroup.eq.mpr h
    rw [hr x,hr y] at he
    exact congrArg r he
  · intro a _
    exact ⟨r (q a),Finset.mem_image_of_mem r (Finset.mem_univ _),
      QuotientGroup.eq.mp (hr (q a)).symm⟩
  · rw [Finset.card_image_of_injective _ hr.injective,Finset.card_univ,
      Subgroup.index_eq_card,Nat.card_eq_fintype_card]
lemma coset_symm {J:Subgroup G} {a b:G} (h:a⁻¹ * b ∈ J):b⁻¹ * a ∈ J:=by
  simpa only [mul_inv_rev,inv_inv] using J.inv_mem h
lemma coset_trans {J:Subgroup G} {a b c:G}
    (h:a⁻¹ * b ∈ J) (t:b⁻¹ * c ∈ J):a⁻¹ * c ∈ J:=by
  simpa only [mul_assoc,mul_inv_cancel_left] using J.mul_mem h t
lemma coset_shift {J:Subgroup G} (g a b:G) :
    (g * a)⁻¹ * (g * b) ∈ J ↔ a⁻¹ * b ∈ J:=by
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
lemma Cosets.sum_translate {H J:Subgroup G} {s:Finset G} (hs:Cosets H J s)
    {W:Type*} [AddCommMonoid W] (F:G → W)
    (hf:∀ a b,a⁻¹ * b ∈ J → F a = F b) {h:G} (hh:h ∈ H) :
    (∑ a ∈ s,F (h * a)) = ∑ a ∈ s,F a:=by
  choose u hu he using fun a ha => hs.cover (h * a) (H.mul_mem hh (hs.inside a ha))
  refine Finset.sum_bij u hu ?_ ?_ (fun a ha => hf _ _ (he a ha))
  · intro a ha b hb hab
    apply hs.distinct a ha b hb
    apply (coset_shift h a b).mp
    have hx:=he a ha
    rw [hab] at hx
    exact coset_trans hx (coset_symm (he b hb))
  · intro b hb
    obtain ⟨a,ha,h'⟩:=hs.cover (h⁻¹ * b) (H.mul_mem (H.inv_mem hh) (hs.inside b hb))
    have h'':=(coset_shift h _ _).mpr h'
    rw [mul_inv_cancel_left] at h''
    exact ⟨a,ha,hs.distinct _ (hu a ha) b hb
      (coset_trans (coset_symm (he a ha)) (coset_symm h''))⟩
def cosetSup (H:Subgroup G) (g:G):Set G:={a | a * g ∈ H}
lemma cosetSupport_one (H:Subgroup G):cosetSup H 1 = H:=by
  ext a
  exact (show a * 1 ∈ H ↔ a ∈ H by rw [mul_one])
lemma cosetSupport_left {H:Subgroup G} {a:G} (ha:a ∈ H) (g b:G) :
    a * b ∈ cosetSup H g ↔ b ∈ cosetSup H g:=by
  change a * b * g ∈ H ↔ b * g ∈ H
  rw [mul_assoc,H.mul_mem_cancel_left ha]
lemma cosetSupport_right (H:Subgroup G) (g a b:G) :
    b * a ∈ cosetSup H g ↔ b ∈ cosetSup H (a * g):=by
  change b * a * g ∈ H ↔ b * (a * g) ∈ H
  rw [mul_assoc]
lemma cosetSupport_disjoint {H:Subgroup G} {g t:G} (h:g⁻¹ * t ∉ H) :
    cosetSup H g ∩ cosetSup H t = ∅:=by
  apply Set.eq_empty_of_forall_notMem
  rintro a ⟨ha,hb⟩
  exact h ((coset_shift a g t).mp (H.mul_mem (H.inv_mem ha) hb))
end CosetSums
section CosetIdempotents
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
  (C:Components k A K) (H:Subgroup (Points k A K))
lemma coset_zero {g t:Points k A K} (h:g⁻¹ * t ∉ H) :
    C.cut (cosetSup H g) * C.cut (cosetSup H t) = 0:=by
  rw [C.cut_inter,cosetSupport_disjoint h,C.cut_empty]
lemma coset_total {s:Finset (Points k A K)} (hs:Cosets ⊤ H s) :
    ∑ g ∈ s,C.cut (cosetSup H g) = 1:=by
  letI:=Fintype.ofFinite (Points k A K)
  have hx (x:Points k A K):C.pc x * (∑ g ∈ s,C.cut (cosetSup H g)) = C.pc x:=by
    obtain ⟨g,hg,hx⟩:=hs.cover x⁻¹ (Subgroup.mem_top _)
    rw [inv_inv] at hx
    have hm:x ∈ cosetSup H g:=hx
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem g hg,C.piece_cut x hm]
    intro t ht hne
    apply C.piece_cut_zero
    intro hu
    have hgt:g⁻¹ * t ∈ H:=(coset_shift x g t).mp (H.mul_mem (H.inv_mem hx) hu)
    exact hne (hs.distinct g hg t ht hgt).symm
  have h:(∑ x,C.pc x * (∑ g ∈ s,C.cut (cosetSup H g))) = ∑ x,C.pc x :=
    Finset.sum_congr rfl (fun x _ => hx x)
  rwa [← Finset.sum_mul,C.sum_pieces,one_mul] at h
lemma coset_filter_left (g:Points k A K) {f:Dist k A}
    (hf:trIn (C.cut H) f = f) (b:Dist k A) :
    trIn (C.cut (cosetSup H g)) (f * b) =
      f * trIn (C.cut (cosetSup H g)) b:=by
  have he:=C.dist_cut_left (T:=H) (S:=cosetSup H g) (U:=cosetSup H g)
    (fun _ ha => cosetSupport_left ha g) f b
  rwa [hf] at he
lemma coset_filter_right (g t:Points k A K) (f:Dist k A)
    {b:Dist k A} (hb:C.Grade t b) :
    trIn (C.cut (cosetSup H g)) (f * b) =
      trIn (C.cut (cosetSup H (t * g))) f * b:=by
  have he:=C.dist_cut_right (T:={t}) (S:=cosetSup H g)
    (U:=cosetSup H (t * g)) (by
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact cosetSupport_right H g t) f b
  rwa [show trIn (C.cut {t}) b = b from hb] at he
end Components
end CosetIdempotents
section SubgroupDistributions
open WithConv
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
  (C:Components k A K) (H:Subgroup (Points k A K))
def qD (f:Dist k (C.coord H)):Dist k A :=
  toConv (f.ofConv.comp (C.proj H).toLinearMap)
lemma pushD_apply (f:Dist k (C.coord H)) (a:A) :
    C.qD H f a = f (C.proj H a):=rfl
lemma pushD_inj:Function.Injective (C.qD H):=by
  intro f b he
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩:=C.proj_surjective H x
  exact congrArg (fun u:Dist k A => u a) he
lemma pushD_one:C.qD H 1 = 1:=WithConv.ext (LinearMap.ext fun _ => rfl)
lemma pushD_mul (f b:Dist k (C.coord H)) :
    C.qD H (f * b) = C.qD H f * C.qD H b :=
  WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib f b
    (Bialgebra.Quotient.mkBialgHom (R:=k) (C.ideal H)).toCoalgHom)
lemma pushD_support (f:Dist k (C.coord H)) :
    trIn (C.cut H) (C.qD H f) = C.qD H f:=by
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  rw [trAp,pushD_apply,pushD_apply,map_mul,C.proj_cut,one_mul]
def pD (f:Dist k A):Dist k (C.coord H) :=
  toConv (((C.ideal H).restrictScalars k).liftQ (trIn (C.cut H) f).ofConv (by
    intro x hx
    change C.cut H * x = 0 at hx
    change f.ofConv (C.cut H * x) = 0
    rw [hx,map_zero]))
lemma push_pull (f:Dist k A) :
    C.qD H (C.pD H f) = trIn (C.cut H) f:=rfl
lemma pull_push (f:Dist k (C.coord H)):C.pD H (C.qD H f) = f:=by
  apply C.pushD_inj H
  rw [push_pull,pushD_support]
lemma pull_one:C.pD H 1 = 1:=by
  have h:=C.pull_push H 1
  rwa [pushD_one] at h
lemma pull_mul_left (f:Dist k (C.coord H)) (b:Dist k A) :
    C.pD H (C.qD H f * b) = f * C.pD H b:=by
  apply C.pushD_inj H
  rw [push_pull,pushD_mul,push_pull]
  have h:=C.dist_cut_left (T:=H) (U:=H) (S:=H)
    (fun _ hg _ => H.mul_mem_cancel_left hg) (C.qD H f) b
  rwa [pushD_support] at h
lemma pull_mul_right (f:Dist k A) (b:Dist k (C.coord H)) :
    C.pD H (f * C.qD H b) = C.pD H f * b:=by
  apply C.pushD_inj H
  rw [push_pull,pushD_mul,push_pull]
  have h:=C.dist_cut_right (T:=H) (U:=H) (S:=H)
    (fun _ hg _ => H.mul_mem_cancel_right hg) f (C.qD H b)
  rwa [pushD_support] at h
lemma pull_add (f b:Dist k A):C.pD H (f + b) = C.pD H f + C.pD H b:=by
  apply C.pushD_inj H
  change C.qD H (C.pD H (f + b)) = C.qD H (C.pD H f) + C.qD H (C.pD H b)
  rw [push_pull,push_pull,push_pull,translate_add]
lemma pull_smul (c:k) (f:Dist k A):C.pD H (c • f) = c • C.pD H f:=by
  apply C.pushD_inj H
  change C.qD H (C.pD H (c • f)) = c • C.qD H (C.pD H f)
  rewrite [push_pull,push_pull]
  rfl
end Components
end SubgroupDistributions
section CoinducedSpaces
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
  (C:Components k A K) (H:Subgroup (Points k A K)) (X:Valid k (C.coord H))
def sectionSpace:Submodule k (Dist k A →ₗ[k] Vec X) where
  carrier:={F | ∀ b d,F (C.qD H b * d) = dAct X b (F d)}
  zero_mem':=fun _ _ => (map_zero _).symm
  add_mem':=by
    intro F G hf hg b d
    change F (C.qD H b * d) + G (C.qD H b * d) = dAct X b (F d + G d)
    rw [hf b d,hg b d,map_add]
  smul_mem':=by
    intro c F hf b d
    change c • F (C.qD H b * d) = dAct X b (c • F d)
    rw [hf b d,map_smul]
set_option maxHeartbeats 1000000 in
lemma section_action :
    ∃ ρ:Dist k A →ₐ[k] Module.End k (C.sectionSpace H X),
      ∀ b F d,(ρ b F).val d = F.val (d * b):=by
  let L:Dist k A →ₗ[k] Module.End k (C.sectionSpace H X) :=
    { toFun:=fun b =>
        { toFun:=fun F => ⟨F.val.comp (LinearMap.mulRight k b),by
            intro f d
            change F.val (C.qD H f * d * b) = dAct X f (F.val (d * b))
            rw [mul_assoc]
            exact F.property f _⟩
          map_add':=fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
          map_smul':=fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
      map_add':=by
        intro a b
        apply LinearMap.ext
        intro F
        apply Subtype.ext
        apply LinearMap.ext
        intro d
        change F.val (d * (a + b)) = F.val (d * a) + F.val (d * b)
        rw [mul_add,map_add]
      map_smul':=by
        intro c b
        apply LinearMap.ext
        intro F
        apply Subtype.ext
        apply LinearMap.ext
        intro d
        change F.val (d * (c • b)) = c • F.val (d * b)
        rw [mul_smul_comm,map_smul] }
  refine ⟨AlgHom.ofLinearMap L ?_ ?_,fun _ _ _ => rfl⟩
  · apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply LinearMap.ext
    intro d
    change F.val (d * 1) = F.val d
    rw [mul_one]
  · intro a b
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply LinearMap.ext
    intro d
    change F.val (d * (a * b)) = F.val (d * a * b)
    rw [mul_assoc]
set_option maxHeartbeats 800000 in
def startSection:Vec X →ₗ[k] C.sectionSpace H X where
  toFun x:=⟨{
    toFun:=fun f => Matrix.mulVec (X.val.2.map (C.pD H f).ofConv) x
    map_add':=by
      intro f b
      change dAct X (C.pD H (f + b)) x =
        dAct X (C.pD H f) x + dAct X (C.pD H b) x
      rw [pull_add,map_add,LinearMap.add_apply]
    map_smul':=by
      intro c f
      change dAct X (C.pD H (c • f)) x = c • dAct X (C.pD H f) x
      rw [pull_smul,map_smul,LinearMap.smul_apply] },by
        intro b f
        change dAct X (C.pD H (C.qD H b * f)) x =
          dAct X b (dAct X (C.pD H f) x)
        rw [pull_mul_left,map_mul,Module.End.mul_apply]⟩
  map_add':=fun x y => Subtype.ext (LinearMap.ext fun f =>
    map_add (dAct X (C.pD H f)) x y)
  map_smul':=fun c x => Subtype.ext (LinearMap.ext fun f =>
    map_smul (dAct X (C.pD H f)) c x)
def atOne:C.sectionSpace H X →ₗ[k] Vec X where
  toFun F:=F.val (WithConv.toConv (Coalgebra.counit (R:=k)))
  map_add':=fun _ _ => rfl
  map_smul':=fun _ _ => rfl
lemma atOne_start (x:Vec X):C.atOne H X (C.startSection H X x) = x:=by
  change dAct X (C.pD H 1) x = x
  rw [pull_one,map_one,Module.End.one_apply]
def sSec (g:Points k A K):Module.End k (C.sectionSpace H X) where
  toFun F :=
    ⟨{ toFun:=fun b => F.val (trIn (C.cut (cosetSup H g)) b)
       map_add':=by intro a b; rw [translate_add,map_add]
       map_smul':=by
         intro c b
         change F.val (c • trIn (C.cut (cosetSup H g)) b) =
           c • F.val (trIn (C.cut (cosetSup H g)) b)
         rw [map_smul] },by
      intro f d
      change F.val (trIn (C.cut (cosetSup H g)) (C.qD H f * d)) =
        dAct X f (F.val (trIn (C.cut (cosetSup H g)) d))
      rw [C.coset_filter_left H g (C.pushD_support H f)]
      exact F.property f _⟩
  map_add':=fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul':=fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
lemma selectSection_apply (g:Points k A K) (F:C.sectionSpace H X) (b:Dist k A) :
    (C.sSec H X g F).val b = F.val (trIn (C.cut (cosetSup H g)) b) :=
  rfl
lemma start_atOne (F:C.sectionSpace H X) :
    C.startSection H X (C.atOne H X F) = C.sSec H X 1 F:=by
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  rw [selectSection_apply,cosetSupport_one]
  have h:=F.property (C.pD H d) 1
  rw [mul_one,push_pull] at h
  exact h.symm
lemma select_zero {g t:Points k A K} (h:g⁻¹ * t ∉ H) (F:C.sectionSpace H X) :
    C.sSec H X g (C.sSec H X t F) = 0:=by
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  rw [selectSection_apply,selectSection_apply,translate_arg,mul_comm,C.coset_zero H h]
  have he:trIn (0:A) d = 0:=by
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    rewrite [trAp,zero_mul,map_zero]
    rfl
  rewrite [he,map_zero]
  rfl
lemma select_total {s:Finset (Points k A K)} (hs:Cosets ⊤ H s) (F:C.sectionSpace H X) :
    ∑ g ∈ s,C.sSec H X g F = F:=by
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  have hd:∑ g ∈ s,trIn (C.cut (cosetSup H g)) d = d:=by
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    rw [dist_sum_at]
    simp only [trAp,← map_sum,← Finset.sum_mul,C.coset_total H hs,one_mul]
  rw [Submodule.coe_sum,LinearMap.sum_apply]
  simp only [selectSection_apply,← map_sum,hd]
end Components
end CoinducedSpaces
section CosetPlacements
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    (C:Components k A K) (H:Subgroup (Points k A K)) (X:Valid k (C.coord H))
structure Placement where
  obj:Valid k A
  enter:Rect X (C.rRep H obj)
  leave:Rect (C.rRep H obj) X
  enters:enter ∈ arrows X (C.rRep H obj)
  leaves:leave ∈ arrows (C.rRep H obj) X
  split:leave * enter = 1
  block:Points k A K → Rect obj obj
  base:block 1 = enter * leave
  shift:∀ t g,C.Moves obj obj t (block g) (block (t * g))
  orthogonal:∀ g t,g⁻¹ * t ∉ H → block g * block t = 0
  total:∀ s,Cosets ⊤ H s → ∑ g ∈ s,block g = 1
lemma realize_space :
    ∃ (M:Valid k A) (e:C.sectionSpace H X ≃ₗ[k] Vec M),
      ∀ (b:Dist k A) v d,(e.symm (dAct M b v)).val d = (e.symm v).val (d * b):=by
  obtain ⟨ρ,hρ⟩:=C.section_action H X
  obtain ⟨M,e,he⟩:=dist_model (k:=k) (A:=A) (V:=C.sectionSpace H X) ρ
  refine ⟨M,e,fun b v d => ?_⟩
  obtain ⟨F,rfl⟩:=e.surjective v
  rw [action_matrix,he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,hρ]
set_option maxHeartbeats 2000000 in
lemma placement:Nonempty (Placement C H X):=by
  obtain ⟨M,e,he⟩:=C.realize_space H X
  let I:=e.toLinearMap.comp (C.startSection H X)
  let R:=(C.atOne H X).comp e.symm.toLinearMap
  let B (g):=e.toLinearMap.comp ((C.sSec H X g).comp e.symm.toLinearMap)
  let p (g):=LinearMap.toMatrix' (B g)
  have hb (g) (v:Vec M) :
      e.symm (Matrix.toLin' (p g) v) = C.sSec H X g (e.symm v):=by
    rw [show p g = LinearMap.toMatrix' (B g) from rfl,Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply _
  refine ⟨{ obj:=M
            enter:=LinearMap.toMatrix' I
            leave:=LinearMap.toMatrix' R
            enters:=?_
            leaves:=?_
            split:=?_
            block:=p
            base:=?_
            shift:=?_
            orthogonal:=?_
            total:=?_ }⟩
  · apply matrix_of_morphism (M:=X) (N:=C.rRep H M)
    intro f x
    apply e.symm.injective
    apply Subtype.ext
    apply LinearMap.ext
    intro d
    change (e.symm (e (C.startSection H X (dAct X f x)))).val d =
      (e.symm (dAct M (C.qD H f) (e (C.startSection H X x)))).val d
    rw [he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    change dAct X (C.pD H d) (dAct X f x) =
      dAct X (C.pD H (d * C.qD H f)) x
    rw [pull_mul_right,map_mul,Module.End.mul_apply]
  · apply matrix_of_morphism (M:=C.rRep H M) (N:=X)
    intro f v
    change (e.symm (dAct M (C.qD H f) v)).val 1 =
      dAct X f ((e.symm v).val 1)
    rw [he,one_mul]
    have h:=(e.symm v).property f 1
    rwa [mul_one] at h
  · have hri:R.comp I = LinearMap.id:=by
      apply LinearMap.ext
      intro x
      change C.atOne H X (e.symm (e (C.startSection H X x))) = x
      rw [LinearEquiv.symm_apply_apply,C.atOne_start]
    rw [← LinearMap.toMatrix'_comp,hri,LinearMap.toMatrix'_id]
  · have hir:I.comp R = B 1:=by
      apply LinearMap.ext
      intro v
      exact congrArg e (C.start_atOne H X (e.symm v))
    rw [← LinearMap.toMatrix'_comp,hir]
  · intro t g f hf
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply]
    apply e.symm.injective
    apply Subtype.ext
    apply LinearMap.ext
    intro d
    change (e.symm (dAct M f (Matrix.toLin' (p g) v))).val d =
      (e.symm (Matrix.toLin' (p (t * g)) (dAct M f v))).val d
    rw [he,hb,hb,selectSection_apply,selectSection_apply,he,C.coset_filter_right H g t d hf]
  · intro g t h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_mul_apply,map_zero,LinearMap.zero_apply]
    apply e.symm.injective
    rw [hb,hb,C.select_zero H X h,map_zero]
  · intro s hs
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [map_sum,LinearMap.sum_apply,Matrix.toLin'_one]
    apply e.symm.injective
    rw [map_sum]
    simp only [hb,C.select_total H X hs,LinearMap.id_apply]
lemma contains_restriction:∃ M,Rts X (C.rRep H M):=by
  obtain ⟨m⟩:=C.placement H X
  exact ⟨m.obj,m.enter,m.leave,m.enters,m.leaves,m.split⟩
end Components
end CosetPlacements
section ComponentFamilies
namespace Components
variable {K:Type*} [Field K] [Algebra k K]
structure Fam (C:Components k A K) (M N:Valid k A) where
  fn:Points k A K → Rect M N
  move:∀ h g,C.Moves M N h (fn g) (fn (h * g))
variable {C:Components k A K} {D M N U V:Valid k A}
namespace Fam
lemma init (p:Fam C M N) (g:Points k A K):C.Moves M N g (p.fn 1) (p.fn g):=by
  simpa only [mul_one] using p.move g 1
lemma determined [Module.Finite k A] (p q:Fam C M N) (h:p.fn 1 = q.fn 1)
    (t:Points k A K):p.fn t = q.fn t:=by
  have ht:=p.init t
  rw [h] at ht
  exact ht.unique (q.init t)
def constant (C:Components k A K) {P:Rect M N} (hp:P ∈ arrows M N):Fam C M N :=
  ⟨fun _ => P,fun g _ => Moves.of_arrow C g hp⟩
def comp (p:Fam C M N) (q:Fam C D M):Fam C D N :=
  ⟨fun g => p.fn g * q.fn g,fun a b => (p.move a b).comp (q.move a b)⟩
def prod (p:Fam C M N) (q:Fam C U V):Fam C (times M U) (times N V) :=
  ⟨fun g => grid (p.fn g) (q.fn g),fun a b => (p.move a b).tensor (q.move a b)⟩
def add (p q:Fam C M N):Fam C M N :=
  ⟨fun g => p.fn g + q.fn g,fun a b => (p.move a b).add (q.move a b)⟩
def scale (p:Fam C M N) (c:k):Fam C M N :=
  ⟨fun g => c • p.fn g,fun a b f hf => by
    rw [Matrix.mul_smul,Matrix.smul_mul,p.move a b f hf]⟩
variable [Module.Finite k A] [IsAlgClosed K]
lemma extend {P:Rect M N} (hp:C.Moves M N 1 P P) :
    ∃ q:Fam C M N,q.fn 1 = P:=by
  choose q hq using hp.exists_next
  refine ⟨⟨q,fun a b => ?_⟩,(hq 1).unique hp⟩
  have h:=(hq b).back hp
  simpa only [mul_inv_cancel_right] using h.next (hq (a * b))
lemma of_restricted {J:Subgroup (Points k A K)} {P:Rect M N}
    (hp:P ∈ arrows (C.rRep J M) (C.rRep J N)) :
    ∃ q:Fam C M N,q.fn 1 = P :=
  extend ((C.restrict_arrow_iff J).mp hp 1 J.one_mem)
lemma period (p:Fam C M N) {J:Subgroup (Points k A K)}
    (hp:p.fn 1 ∈ arrows (C.rRep J M) (C.rRep J N)) :
    ∀ a b,a⁻¹ * b ∈ J → p.fn a = p.fn b:=by
  intro a b hab
  have hh:=(p.init (a⁻¹ * b)).unique ((C.restrict_arrow_iff J).mp hp _ hab)
  have he:=p.move a (a⁻¹ * b)
  rw [hh,mul_inv_cancel_left] at he
  exact (p.init a).unique he
lemma transfer (p:Fam C M N) {H J:Subgroup (Points k A K)}
    {s:Finset (Points k A K)} (hs:Cosets H J s)
    (hp:p.fn 1 ∈ arrows (C.rRep J M) (C.rRep J N)) :
    (∑ g ∈ s,p.fn g) ∈ arrows (C.rRep H M) (C.rRep H N):=by
  apply (C.restrict_arrow_iff H).mpr
  intro h hh
  have he:C.Moves M N h (∑ g ∈ s,p.fn g) (∑ g ∈ s,p.fn (h * g)) :=
    Moves.sum (fun g _ => p.move h g)
  rwa [hs.sum_translate _ (p.period hp) hh] at he
end Fam
variable [Module.Finite k A] [IsAlgClosed K] {H J:Subgroup (Points k A K)}
    {X:Valid k (C.coord H)}
namespace Placement
def fam (m:Placement C H X):Fam C m.obj m.obj:=⟨m.block,m.shift⟩
lemma base_arrow (m:Placement C H X) :
    m.block 1 ∈ arrows (C.rRep H m.obj) (C.rRep H m.obj):=by
  rw [m.base]
  exact aComp m.enters m.leaves
lemma period (m:Placement C H X) (a b:Points k A K) (h:a⁻¹ * b ∈ H) :
    m.block a = m.block b :=
  m.fam.period m.base_arrow a b h
lemma enter_block (m:Placement C H X):m.block 1 * m.enter = m.enter:=by
  rw [m.base,Matrix.mul_assoc,m.split,Matrix.mul_one]
lemma leave_block (m:Placement C H X):m.leave * m.block 1 = m.leave:=by
  rw [m.base,← Matrix.mul_assoc,m.split,Matrix.one_mul]
lemma idem (m:Placement C H X):m.block 1 * m.block 1 = m.block 1:=by
  calc
    m.block 1 * m.block 1 = m.block 1 * (m.enter * m.leave):=by rw [m.base]
    _ = m.block 1:=by rw [← Matrix.mul_assoc,m.enter_block,← m.base]
end Placement
end Components
end ComponentFamilies
section TensorUnitArrows
def unitIndex (n:ℕ):Fin (n * 1) ≃ Fin n :=
  finProdFinEquiv.symm.trans (Equiv.prodUnique _ (Fin 1))
lemma grid_unit {R:Type*} [CommRing R] {n m:ℕ} (P:Matrix (Fin n) (Fin m) R) :
    grid P (1:Matrix (Fin 1) (Fin 1) R) = P.submatrix (unitIndex n) (unitIndex m):=by
  ext i j
  obtain ⟨⟨i,a⟩,rfl⟩:=(finProdFinEquiv (m:=n) (n:=1)).surjective i
  obtain ⟨⟨j,b⟩,rfl⟩:=(finProdFinEquiv (m:=m) (n:=1)).surjective j
  rw [grid_apply,Subsingleton.elim a b,Matrix.one_apply_eq,mul_one]
  simp only [Matrix.submatrix_apply,unitIndex,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodUnique_apply]
set_option maxHeartbeats 1200000 in
lemma unit_arrows (D:Valid k A) :
    ∃ (I:Rect D (times D (tRep k A))) (R:Rect (times D (tRep k A)) D),
      I ∈ arrows D (times D (tRep k A)) ∧ R ∈ arrows (times D (tRep k A)) D ∧
      ∀ P:Rect D D,R * grid P (1:Rect (tRep k A) (tRep k A)) * I = P:=by
  let e:=unitIndex D.val.1
  let s:=Equiv.refl (Ix D)
  let E:=(1:Rect D D)
  have ht:(times D (tRep k A)).val.2 = D.val.2.submatrix e e:=grid_unit D.val.2
  have h:=arrow_iff.mp (arrow_id D)
  refine ⟨E.submatrix e s,E.submatrix s e,
    aReidx (ι:=Ix D) (κ:=Ix D) (M:=D) (N:=times D (tRep k A))
      s e D.val.2 D.val.2 E rfl ht h,
    aReidx (ι:=Ix D) (κ:=Ix D) (M:=times D (tRep k A)) (N:=D)
      e s D.val.2 D.val.2 E ht rfl h,fun P => ?_⟩
  change E.submatrix s e * grid P (1:Matrix (Fin 1) (Fin 1) k) * E.submatrix e s = P
  rw [grid_unit,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  change (1:Rect D D) * P * 1 = P
  rw [Matrix.one_mul,Matrix.mul_one]
end TensorUnitArrows
section TransferMatrices
lemma sandwich_grid {D M T W:Valid k A} (p:Rect M M)
    {G:Type*} (s:Finset G) (U:G → Rect D M) (V:G → Rect M D)
    (i:G → Rect T W) (r:G → Rect W T)
    (he:∀ g ∈ s,r g * i g = 1)
    (hz:∀ g ∈ s,∀ t ∈ s,g ≠ t → r g * i t = 0) :
    (∑ g ∈ s,grid (V g) (r g)) * grid p (1:Rect W W) *
        (∑ g ∈ s,grid (U g) (i g)) =
      grid (∑ g ∈ s,V g * p * U g) (1:Rect T T):=by
  rw [Matrix.sum_mul,Matrix.sum_mul,grid_sum_left]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem g hg]
  · rw [grid_mul,grid_mul,Matrix.mul_one,he g hg]
  · intro t ht hne
    rw [grid_mul,grid_mul,Matrix.mul_one,hz g hg t ht hne.symm,grid_zero_right]
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H J:Subgroup (Points k A K)}
lemma restrict_tensor_arrow {D M T W:Valid k A} {U:Rect D M} {V:Rect T W}
    (hu:U ∈ arrows (C.rRep H D) (C.rRep H M))
    (hv:V ∈ arrows (C.rRep H T) (C.rRep H W)) :
    grid U V ∈ arrows (C.rRep H (times D T)) (C.rRep H (times M W)):=by
  apply (C.restrict_arrow_iff H).mpr
  exact fun g hg => ((C.restrict_arrow_iff H).mp hu g hg).tensor
    ((C.restrict_arrow_iff H).mp hv g hg)
set_option maxHeartbeats 800000 in
lemma coset_vectors (w:Placement C J (C.rRep J (tRep k A))) :
    ∃ (i:Fam C (tRep k A) w.obj) (r:Fam C w.obj (tRep k A)),
      i.fn 1 = w.enter ∧ r.fn 1 = w.leave ∧
      (∀ g,r.fn g * i.fn g = 1) ∧
      ∀ g t,g⁻¹ * t ∉ J → r.fn g * i.fn t = 0:=by
  obtain ⟨i,hi⟩:=Fam.of_restricted w.enters
  obtain ⟨r,hr⟩:=Fam.of_restricted w.leaves
  have he (g):r.fn g * i.fn g = 1:=by
    have h:=(r.init g).comp (i.init g)
    rw [hi,hr,w.split] at h
    exact h.unique (Moves.ident C _ g)
  have hp (g):i.fn g * r.fn g = w.block g:=by
    have h:=(i.init g).comp (r.init g)
    rw [hi,hr,← w.base] at h
    exact h.unique (w.fam.init g)
  refine ⟨i,r,hi,hr,he,fun g t hgt => ?_⟩
  have hv:r.fn g * w.block g = r.fn g:=by
    rw [← hp,← Matrix.mul_assoc,he,Matrix.one_mul]
  have hu:w.block t * i.fn t = i.fn t:=by
    rw [← hp,Matrix.mul_assoc,he,Matrix.mul_one]
  calc
    r.fn g * i.fn t = r.fn g * w.block g * (w.block t * i.fn t):=by rw [hv,hu]
    _ = 0:=by rw [Matrix.mul_assoc,← Matrix.mul_assoc (w.block g),w.orthogonal _ _ hgt,
      Matrix.zero_mul,Matrix.mul_zero]
variable {D M:Valid k A}
set_option maxHeartbeats 4000000 in
lemma trProd {s:Finset (Points k A K)} (hs:Cosets H J s)
    (w:Placement C J (C.rRep J (tRep k A)))
    (U:Fam C D M) (V:Fam C M D)
    (hu:U.fn 1 ∈ arrows (C.rRep J D) (C.rRep J M))
    (hv:V.fn 1 ∈ arrows (C.rRep J M) (C.rRep J D))
    (p:Rect M M) :
    ∃ (I:Rect D (times M w.obj)) (R:Rect (times M w.obj) D),
      I ∈ arrows (C.rRep H D) (C.rRep H (times M w.obj)) ∧
      R ∈ arrows (C.rRep H (times M w.obj)) (C.rRep H D) ∧
      R * grid p (1:Rect w.obj w.obj) * I = ∑ g ∈ s,V.fn g * p * U.fn g:=by
  obtain ⟨i,r,hi,hr,he,hz⟩:=coset_vectors w
  obtain ⟨a,b,ha,hb,hab⟩:=unit_arrows D
  have h₁:(U.prod i).fn 1 ∈
      arrows (C.rRep J (times D (tRep k A))) (C.rRep J (times M w.obj)):=by
    change grid (U.fn 1) (i.fn 1) ∈ _
    rw [hi]
    exact restrict_tensor_arrow hu w.enters
  have h₂:(V.prod r).fn 1 ∈
      arrows (C.rRep J (times M w.obj)) (C.rRep J (times D (tRep k A))):=by
    change grid (V.fn 1) (r.fn 1) ∈ _
    rw [hr]
    exact restrict_tensor_arrow hv w.leaves
  have t1 : (∑ g ∈ s,(U.prod i).fn g) ∈
      arrows (C.rRep H (times D (tRep k A))) (C.rRep H (times M w.obj)) :=
    (U.prod i).transfer hs h₁
  have t2 : a ∈ arrows (C.rRep H D) (C.rRep H (times D (tRep k A))) :=
    C.restrict_arrow H ha
  have t3 : (∑ g ∈ s,(U.prod i).fn g) * a ∈
      arrows (C.rRep H D) (C.rRep H (times M w.obj)) :=
    aComp (M:=C.rRep H D) (N:=C.rRep H (times D (tRep k A)))
      (T:=C.rRep H (times M w.obj)) t1 t2
  have t0b : b ∈ arrows (C.rRep H (times D (tRep k A))) (C.rRep H D) :=
    C.restrict_arrow H hb
  have t2b : (∑ g ∈ s,(V.prod r).fn g) ∈
      arrows (C.rRep H (times M w.obj)) (C.rRep H (times D (tRep k A))) :=
    (V.prod r).transfer hs h₂
  have t3b : b * (∑ g ∈ s,(V.prod r).fn g) ∈
      arrows (C.rRep H (times M w.obj)) (C.rRep H D) :=
    aComp (M:=C.rRep H (times M w.obj)) (N:=C.rRep H (times D (tRep k A)))
      (T:=C.rRep H D) t0b t2b
  let A₁:=∑ g ∈ s,(U.prod i).fn g
  let A₂:=∑ g ∈ s,(V.prod r).fn g
  refine ⟨A₁ * a,b * A₂,?_,?_,?_⟩
  · exact t3
  · exact t3b
  · have h:A₂ * grid p (1:Rect w.obj w.obj) * A₁ =
        grid (∑ g ∈ s,V.fn g * p * U.fn g) (1:Rect (tRep k A) (tRep k A)) :=
      sandwich_grid (D:=D) (M:=M) (T:=tRep k A) (W:=w.obj) p s
        U.fn V.fn i.fn r.fn (fun g _ => he g)
        (fun g hg t ht hgt => hz g t (fun h => hgt (hs.distinct g hg t ht h)))
    rw [Matrix.mul_assoc b,← Matrix.mul_assoc _ A₁ a,Matrix.mul_assoc b,h,hab]
end Components
end TransferMatrices
section TransferOfFactorizations
lemma through_sandwich {S:Set (Valid k A)} {M N D X:Valid k A}
    {U:Rect D M} {P:Rect M N} {V:Rect N X}
    (hv:V ∈ arrows N X) (hp:P ∈ thru S M N) (hu:U ∈ arrows D M) :
    V * P * U ∈ thru S D X :=
  through_pre (through_stable S M N X V hv _ hp) hu
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H J:Subgroup (Points k A K)}
def Lifts (C:Components k A K) (H J:Subgroup (Points k A K)) (B:Valid k A)
    (S:Set (Valid k (C.coord H))) (Y:Valid k (C.coord J)):Prop :=
  ∃ (M:Valid k A) (i:Rect Y (C.rRep J M)) (r:Rect (C.rRep J M) Y)
      (p:Rect M M),
    i ∈ arrows Y (C.rRep J M) ∧ r ∈ arrows (C.rRep J M) Y ∧
    r * p * i = 1 ∧ p ∈ arrows (C.rRep H M) (C.rRep H M) ∧
    grid p (1:Rect B B) ∈ thru S (C.rRep H (times M B)) (C.rRep H (times M B))
variable {D:Valid k A} {s:Finset (Points k A K)} {S:Set (Valid k (C.coord H))}
set_option maxHeartbeats 1600000 in
lemma transfer_factor (hs:Cosets H J s)
    (w:Placement C J (C.rRep J (tRep k A)))
    (F:Fam C D D) {Y:Valid k (C.coord J)} (hy:C.Lifts H J w.obj S Y)
    {U:Rect (C.rRep J D) Y} {V:Rect Y (C.rRep J D)}
    (hu:U ∈ arrows (C.rRep J D) Y) (hv:V ∈ arrows Y (C.rRep J D))
    (he:V * U = F.fn 1) :
    (∑ g ∈ s,F.fn g) ∈ thru S (C.rRep H D) (C.rRep H D):=by
  obtain ⟨M,i,r,p,hi,hr,hir,hp,hh⟩:=hy
  obtain ⟨a,ha⟩:=Fam.of_restricted (aComp hi hu)
  obtain ⟨b,hb⟩:=Fam.of_restricted (aComp hv hr)
  have ha':a.fn 1 ∈ arrows (C.rRep J D) (C.rRep J M):=ha.symm ▸ aComp hi hu
  have hb':b.fn 1 ∈ arrows (C.rRep J M) (C.rRep J D):=hb.symm ▸ aComp hv hr
  obtain ⟨I,R,hI,hR,h⟩:=trProd hs w a b ha' hb' p
  have hsum:(∑ g ∈ s,b.fn g * p * a.fn g) = ∑ g ∈ s,F.fn g:=by
    apply Finset.sum_congr rfl
    intro g hg
    have h0:b.fn 1 * p * a.fn 1 = F.fn 1:=by
      rw [ha,hb,Matrix.mul_assoc V,← Matrix.mul_assoc _ i U,Matrix.mul_assoc V,
        hir,Matrix.mul_one,he]
    have ht:=((b.init g).comp ((C.restrict_arrow_iff H).mp hp g (hs.inside g hg))).comp
      (a.init g)
    rw [h0] at ht
    exact ht.unique (F.init g)
  rw [← hsum,← h]
  exact through_sandwich hR hh hI
set_option maxHeartbeats 1600000 in
lemma transfer_factors (hs:Cosets H J s)
    (w:Placement C J (C.rRep J (tRep k A)))
    {T:Set (Valid k (C.coord J))} (hl:∀ Y ∈ T,C.Lifts H J w.obj S Y)
    (F:Fam C D D)
    (hf:F.fn 1 ∈ thru T (C.rRep J D) (C.rRep J D)) :
    (∑ g ∈ s,F.fn g) ∈ thru S (C.rRep H D) (C.rRep H D):=by
  let W:=thru S (C.rRep H D) (C.rRep H D)
  have aux (P:Rect D D) (hp:P ∈ thru T (C.rRep J D) (C.rRep J D)) :
      ∀ p:Fam C D D,p.fn 1 = P → (∑ g ∈ s,p.fn g) ∈ W:=by
    unfold thru at hp
    refine Submodule.span_induction (p:=fun P _ => ∀ p:Fam C D D,p.fn 1 = P →
      (∑ g ∈ s,p.fn g) ∈ W) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨Y,hy,U,V,hu,hv,rfl⟩ p he
      exact transfer_factor hs w p (hl Y hy) hu hv he.symm
    · intro p he
      have hz (g):p.fn g = 0:=by
        have hg:=p.init g
        rw [he] at hg
        exact hg.unique (Moves.zero C _ _ _)
      rw [Finset.sum_eq_zero (fun g _ => hz g)]
      exact W.zero_mem
    · intro U V hU hV hu hv p he
      obtain ⟨a,ha⟩:=Fam.of_restricted (C:=C) (J:=J) (M:=D) (N:=D)
        (thruLe T _ _ hU)
      obtain ⟨b,hb⟩:=Fam.of_restricted (C:=C) (J:=J) (M:=D) (N:=D)
        (thruLe T _ _ hV)
      have hh:p.fn 1 = (a.add b).fn 1:=by
        change p.fn 1 = a.fn 1 + b.fn 1
        rw [ha,hb,he]
      have hsum (g):p.fn g = a.fn g + b.fn g:=p.determined (a.add b) hh g
      simp only [hsum,Finset.sum_add_distrib]
      exact W.add_mem (hu a ha) (hv b hb)
    · intro c U hU hu p he
      obtain ⟨a,ha⟩:=Fam.of_restricted (C:=C) (J:=J) (M:=D) (N:=D)
        (thruLe T _ _ hU)
      have hh:p.fn 1 = (a.scale c).fn 1:=by
        change p.fn 1 = c • a.fn 1
        rw [ha,he]
      have hsum (g):p.fn g = c • a.fn g:=p.determined (a.scale c) hh g
      simp only [hsum,← Finset.smul_sum]
      exact W.smul_mem _ (hu a ha)
  exact aux _ hf F rfl
end Components
end TransferOfFactorizations
section FiniteByIndex
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    (C:Components k A K) {M N:Valid k A} {P:Rect M N}
lemma restrict_top_iff :
    P ∈ arrows (C.rRep ⊤ M) (C.rRep ⊤ N) ↔ P ∈ arrows M N:=by
  constructor
  · intro h
    exact C.arrow_of_moves (fun g => (C.restrict_arrow_iff ⊤).mp h g (Subgroup.mem_top _))
  · exact C.restrict_arrow ⊤
lemma through_top {S:Set (Valid k A)}
    (h:P ∈ thru (C.rRep ⊤ '' S) (C.rRep ⊤ M) (C.rRep ⊤ N)) :
    P ∈ thru S M N:=by
  have hle:thru (C.rRep ⊤ '' S) (C.rRep ⊤ M) (C.rRep ⊤ N) ≤
      thru S M N:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨Y,hy,rfl⟩,U,V,hu,hv,rfl⟩
    exact Submodule.subset_span ⟨Y,hy,U,V,C.restrict_top_iff.mp hu,
      C.restrict_top_iff.mp hv,rfl⟩
  exact hle h
set_option maxHeartbeats 1400000 in
theorem finite_of_index (J:Subgroup (Points k A K)) (hj:(J.index:k) ≠ 0)
    (hf:HasFiniteRepresentationType k (C.coord J)):HasFiniteRepresentationType k A:=by
  classical
  obtain ⟨s,hs,hcard⟩:=full_cosets J
  obtain ⟨w⟩:=C.placement J (C.rRep J (tRep k A))
  obtain ⟨t,ht⟩:=finite_generator_list hf
  choose Y hY using C.contains_restriction J
  let l:=t.image (fun X => times (Y X) w.obj)
  let S:=C.rRep ⊤ '' (l:Set (Valid k A))
  have hl:∀ X ∈ (t:Set (Valid k (C.coord J))),C.Lifts ⊤ J w.obj S X:=by
    intro X hx
    obtain ⟨i,r,hi,hr,he⟩:=hY X
    refine ⟨Y X,i,r,1,hi,hr,by rw [Matrix.mul_one,he],arrow_id _,?_⟩
    have hmem:C.rRep ⊤ (times (Y X) w.obj) ∈ S :=
      ⟨times (Y X) w.obj,Finset.mem_image_of_mem _ hx,rfl⟩
    rw [grid_one,through_eq _ hmem]
    exact arrow_id _
  apply finite_of_generator_list l
  intro D
  have h:(∑ _g ∈ s,(1:Rect D D)) ∈ thru S (C.rRep ⊤ D) (C.rRep ⊤ D) :=
    transfer_factors hs w hl (Fam.constant C (arrow_id D)) (ht _)
  have h':=C.through_top (M:=D) (N:=D) (S:=(l:Set (Valid k A))) h
  rw [Finset.sum_const,hcard,← Nat.cast_smul_eq_nsmul k] at h'
  have hu:=(thru (l:Set (Valid k A)) D D).smul_mem (J.index:k)⁻¹ h'
  rwa [inv_smul_smul₀ hj] at hu
end Components
end FiniteByIndex
section BlockFactorizations
lemma through_unit {M:Valid k A} {S:Set (Valid k A)} {P:Rect M M}
    (hp:P ∈ thru S M M) (hu:IsUnit P) :
    (1:Rect M M) ∈ thru S M M:=by
  obtain ⟨U,rfl⟩:=hu
  have hi:=arrow_inverse U (thruLe S _ _ hp)
  have h:=through_stable S M M M _ hi _ hp
  rwa [U.inv_val] at h
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H J:Subgroup (Points k A K)}
    {M N W:Valid k A} {X Y Z:Valid k (C.coord H)}
structure Block (C:Components k A K) (H:Subgroup (Points k A K))
    (X:Valid k (C.coord H)) (M:Valid k A) (p:Rect M M) where
  i:Rect X (C.rRep H M)
  r:Rect (C.rRep H M) X
  hi:i ∈ arrows X (C.rRep H M)
  hr:r ∈ arrows (C.rRep H M) X
  ri:r * i = 1
  ir:i * r = p
variable {p:Rect M M} {q:Rect N N}
def Placement.mainBlock (m:Placement C H X):Block C H X m.obj (m.block 1) :=
  ⟨m.enter,m.leave,m.enters,m.leaves,m.split,m.base.symm⟩
namespace Block
def whole (C:Components k A K) (H:Subgroup (Points k A K)) (W:Valid k A) :
    Block C H (C.rRep H W) W 1 :=
  ⟨1,1,arrow_id _,arrow_id _,Matrix.one_mul _,Matrix.one_mul _⟩
lemma left_arrow {i:Rect X (C.rRep H M)} {j:Rect Y (C.rRep H N)}
    (hi:i ∈ arrows X (C.rRep H M)) (hj:j ∈ arrows Y (C.rRep H N)) :
    grid i j ∈ arrows (times X Y) (C.rRep H (times M N)):=by
  rw [arrow_iff] at hi hj ⊢
  change (grid i j).map (algebraMap k (C.coord H)) * grid X.val.2 Y.val.2 =
    (grid M.val.2 N.val.2).map (C.proj H) * (grid i j).map (algebraMap k (C.coord H))
  rw [grid_map,grid_map,grid_mul,grid_mul]
  exact congrArg₂ grid hi hj
lemma right_arrow {i:Rect (C.rRep H M) X} {j:Rect (C.rRep H N) Y}
    (hi:i ∈ arrows (C.rRep H M) X) (hj:j ∈ arrows (C.rRep H N) Y) :
    grid i j ∈ arrows (C.rRep H (times M N)) (times X Y):=by
  rw [arrow_iff] at hi hj ⊢
  change (grid i j).map (algebraMap k (C.coord H)) * (grid M.val.2 N.val.2).map (C.proj H) =
    grid X.val.2 Y.val.2 * (grid i j).map (algebraMap k (C.coord H))
  rw [grid_map,grid_map,grid_mul,grid_mul]
  exact congrArg₂ grid hi hj
def prod (b:Block C H X M p) (d:Block C H Y N q) :
    Block C H (times X Y) (times M N) (grid p q) :=
  ⟨grid b.i d.i,grid b.r d.r,left_arrow b.hi d.hi,right_arrow b.hr d.hr,
    by rw [grid_mul,b.ri,d.ri,grid_one],by rw [grid_mul,b.ir,d.ir]⟩
lemma through_block (b:Block C H X M p) {S:Set (Valid k (C.coord H))}
    (hx:(1:Rect X X) ∈ thru S X X) :
    p ∈ thru S (C.rRep H M) (C.rRep H M):=by
  rw [← b.ir]
  exact through_splice hx b.hi b.hr
lemma arrow (b:Block C H X M p) :
    p ∈ arrows (C.rRep H M) (C.rRep H M):=by
  rw [← b.ir]
  exact aComp b.hi b.hr
lemma project (b:Block C H X M p):b.r * p * b.i = 1:=by
  calc
    b.r * p * b.i = b.r * (b.i * b.r) * b.i :=
      congrArg (fun P:Rect M M => b.r * P * b.i) b.ir.symm
    _ = 1:=by rw [← Matrix.mul_assoc b.r,b.ri,Matrix.one_mul,b.ri]
lemma pack (b:Block C H X M p) (d:Block C H Y N q) (h:Rts Y X) :
    ∃ (U:Rect N M) (V:Rect M N),
      U ∈ arrows (C.rRep H N) (C.rRep H M) ∧
      V ∈ arrows (C.rRep H M) (C.rRep H N) ∧ V * p * U = q:=by
  obtain ⟨u,v,hu,hv,he⟩:=h
  refine ⟨b.i * (u * d.r),(d.i * v) * b.r,aComp b.hi (aComp hu d.hr),
    aComp (aComp d.hi hv) b.hr,?_⟩
  rw [Matrix.mul_assoc _ b.r p,Matrix.mul_assoc _ _ (b.i * _),
    ← Matrix.mul_assoc (b.r * p),b.project,Matrix.one_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc v,he,Matrix.one_mul,d.ir]
set_option maxHeartbeats 1200000 in
lemma unpack (b:Block C H X M p) (d:Block C H Y N q)
    {U:Rect N M} {V:Rect M N}
    (hu:U ∈ arrows (C.rRep H N) (C.rRep H M))
    (hv:V ∈ arrows (C.rRep H M) (C.rRep H N))
    (he:V * p * U = q):Rts Y X:=by
  refine ⟨b.r * (U * d.i),(d.r * V) * b.i,
    aComp (M:=Y) (N:=C.rRep H M) (T:=X) b.hr
      (aComp (M:=Y) (N:=C.rRep H N) (T:=C.rRep H M) hu d.hi),
    aComp (M:=X) (N:=C.rRep H M) (T:=Y)
      (aComp (M:=C.rRep H M) (N:=C.rRep H N) (T:=Y) d.hr hv) b.hi,?_⟩
  rw [Matrix.mul_assoc _ b.i,← Matrix.mul_assoc b.i,b.ir,← Matrix.mul_assoc,
    Matrix.mul_assoc d.r V p,Matrix.mul_assoc d.r,← Matrix.mul_assoc (V * p),
    he,← Matrix.mul_assoc,d.project]
end Block
def Factors (C:Components k A K) (H:Subgroup (Points k A K))
    {M N:Valid k A} (p:Rect M M) (q:Rect N N):Prop :=
  ∃ (W:Valid k A) (U:Rect N (times M W)) (V:Rect (times M W) N),
    U ∈ arrows (C.rRep H N) (C.rRep H (times M W)) ∧
    V ∈ arrows (C.rRep H (times M W)) (C.rRep H N) ∧
    V * grid p (1:Rect W W) * U = q
lemma Block.fIff (b:Block C H X M p) (d:Block C H Y N q) :
    C.Factors H (M:=M) (N:=N) p q ↔ Generates X Y:=by
  constructor
  · rintro ⟨W,U,V,hu,hv,he⟩
    exact ⟨C.rRep H W,(b.prod (Block.whole C H W)).unpack d hu hv he⟩
  · rintro ⟨Z,hz⟩
    obtain ⟨W,hw⟩:=C.contains_restriction H Z
    exact ⟨W,(b.prod (Block.whole C H W)).pack d
      (retract_trans hz (retract_tensor (retract_self X) hw))⟩
end Components
end BlockFactorizations
section RelativeSummands
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H J:Subgroup (Points k A K)}
    {X:Valid k (C.coord H)} {Y:Valid k (C.coord J)}
namespace Placement
def Relative (m:Placement C H X) (J:Subgroup (Points k A K)):Prop :=
  ∃ s,Cosets H J s ∧ ∃ f:Fam C m.obj m.obj,
    f.fn 1 ∈ arrows (C.rRep J m.obj) (C.rRep J m.obj) ∧
    IsUnit (m.leave * (∑ g ∈ s,f.fn g) * m.enter)
lemma smaller (m:Placement C H X) (h:J ≤ H) :
    ∃ Y:Valid k (C.coord J),Nonempty (Block C J Y m.obj (m.block 1)):=by
  obtain ⟨Y,i,r,hi,hr,he,hp⟩:=split_arrow (C.restrict_smaller h m.base_arrow) m.idem
  exact ⟨Y,⟨i,r,hi,hr,he,hp⟩⟩
set_option maxHeartbeats 1200000 in
lemma lift_multiple (m:Placement C H X) (b:Block C J Y m.obj (m.block 1))
    (B:Valid k A) (S:Set (Valid k (C.coord H)))
    (hs:∀ W,times X W ∈ S) (Z:Valid k (C.coord J)) :
    C.Lifts H J B S (times Y Z):=by
  obtain ⟨W,i,r,hi,hr,he⟩:=C.contains_restriction J Z
  let d:=m.mainBlock.prod (Block.whole C H W)
  refine ⟨times m.obj W,grid b.i i,grid b.r r,grid (m.block 1) (1:Rect W W),
    Block.left_arrow b.hi hi,Block.right_arrow b.hr hr,?_,d.arrow,?_⟩
  · rw [grid_mul,grid_mul,b.project,Matrix.mul_one,he,grid_one (B:=k)]
  · apply (d.prod (Block.whole C H B)).through_block
    refine through_retracts ?_ (hs (times (C.rRep H W) (C.rRep H B)))
    exact retract_of_iso (iso_assoc X.val (C.rRep H W).val (C.rRep H B).val)
set_option maxHeartbeats 1500000 in
lemma trRel (m:Placement C H X) (b:Block C J Y m.obj (m.block 1))
    (h:m.Relative J) {T:Set (Valid k (C.coord J))} {S:Set (Valid k (C.coord H))}
    (hy:(1:Rect Y Y) ∈ thru T Y Y)
    (hl:∀ B:Valid k A,∀ Z ∈ T,C.Lifts H J B S Z) :
    (1:Rect X X) ∈ thru S X X:=by
  obtain ⟨s,hs,f,hf,hu⟩:=h
  obtain ⟨w⟩:=C.placement J (C.rRep J (tRep k A))
  let F:=(m.fam.comp f).comp m.fam
  have hh:F.fn 1 ∈ thru T (C.rRep J m.obj) (C.rRep J m.obj) :=
    through_pre (through_pre (b.through_block hy) hf) b.arrow
  have hv:=through_sandwich m.leaves (transfer_factors hs w (hl w.obj) F hh) m.enters
  apply through_unit hv
  have he:m.leave * (∑ g ∈ s,F.fn g) * m.enter =
      m.leave * (∑ g ∈ s,f.fn g) * m.enter:=by
    rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    have hg':m.block g = m.block 1 :=
      m.period g 1 (by rw [mul_one]; exact H.inv_mem (hs.inside g hg))
    change m.leave * (m.block g * f.fn g * m.block g) * m.enter = _
    rw [hg',← Matrix.mul_assoc m.leave,← Matrix.mul_assoc m.leave,m.leave_block,
      Matrix.mul_assoc _ (m.block 1),m.enter_block]
  rwa [he]
lemma relative_bound {x:ℕ → Valid k (C.coord H)} (m:∀ i,Placement C H (x i))
    (hx:∀ i,IsIndecomposable k (x i).val)
    (hb:∀ i j,i < j → ¬ Generates (x i) (x j)) (hj:J ≤ H)
    (ht:TensorFinite k (C.coord J)) :
    ∃ n:ℕ,∀ j,n ≤ j → ¬ (m j).Relative J:=by
  choose y hy using fun i => (m i).smaller hj
  obtain ⟨t,h⟩:=ht.retracts y
  have hl:∀ B:Valid k A,∀ Z ∈ mults y t,C.Lifts H J B (mults x t) Z:=by
    rintro B _ ⟨i,hi,Z,rfl⟩
    obtain ⟨b⟩:=hy i
    exact (m i).lift_multiple b B (mults x t) (fun W => ⟨i,hi,W,rfl⟩) Z
  refine ⟨t.sup id + 1,fun j hj hr => ?_⟩
  obtain ⟨b⟩:=hy j
  obtain ⟨_,⟨i,hi,W,rfl⟩,hw⟩ :=
    thRet (hx j) ((m j).trRel b hr (h j) hl)
  exact hb i j (lt_of_le_of_lt (Finset.le_sup (f:=id) hi) (Nat.lt_of_succ_le hj)) ⟨W,hw⟩
end Placement
end Components
end RelativeSummands
section DoubleCosets
variable {G:Type*} [Group G]
def overlapGroup (H:Subgroup G) (g:G):Subgroup G where
  carrier:={a | a ∈ H ∧ g⁻¹ * a * g ∈ H}
  one_mem':=⟨H.one_mem,by rw [mul_one,inv_mul_cancel]; exact H.one_mem⟩
  mul_mem':=by
    intro a b ha hb
    refine ⟨H.mul_mem ha.1 hb.1,?_⟩
    simpa only [mul_assoc,mul_inv_cancel_left] using H.mul_mem ha.2 hb.2
  inv_mem':=by
    intro a ha
    refine ⟨H.inv_mem ha.1,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using H.inv_mem ha.2
def Normalizes (H:Subgroup G) (g:G):Prop :=
  ∀ a ∈ H,g⁻¹ * a * g ∈ H
variable {H J:Subgroup G} {g h a b:G}
lemma Normalizes.mul (hh:Normalizes H h) (hg:Normalizes H g) :
    Normalizes H (h * g):=by
  intro a ha
  simpa only [mul_inv_rev,mul_assoc] using hg _ (hh a ha)
lemma overlap_le (H:Subgroup G) (g:G):overlapGroup H g ≤ H :=
  fun _ ha => ha.1
lemma overlap_lt (h:¬ Normalizes H g):overlapGroup H g < H:=by
  exact lt_of_le_not_ge (overlap_le H g) (fun hh => h fun _ ha => (hh ha).2)
lemma overlap_iff (g:G) (ha:a ∈ H) (hb:b ∈ H) :
    a⁻¹ * b ∈ overlapGroup H g ↔ (a * g)⁻¹ * (b * g) ∈ H:=by
  change (a⁻¹ * b ∈ H ∧ g⁻¹ * (a⁻¹ * b) * g ∈ H) ↔ _
  rw [and_iff_right (H.mul_mem (H.inv_mem ha) hb),mul_inv_rev]
  simp only [mul_assoc]
lemma smaller_cosets [Finite G] (h:J ≤ H):∃ r,Cosets H J r:=by
  classical
  obtain ⟨s,hs,_⟩:=full_cosets J
  refine ⟨s.filter (· ∈ H),fun _ ha => (Finset.mem_filter.mp ha).2,
    fun a ha b hb => hs.distinct a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1,?_⟩
  intro a ha
  obtain ⟨b,hb,hab⟩:=hs.cover a (Subgroup.mem_top _)
  have hb':b ∈ H:=by simpa only [mul_inv_cancel_left] using H.mul_mem ha (h hab)
  exact ⟨b,Finset.mem_filter.mpr ⟨hb,hb'⟩,hab⟩
def doubleClass (H:Subgroup G) (g:G):Set G :=
  {b | ∃ a ∈ H,(a * g)⁻¹ * b ∈ H}
lemma double_self (H:Subgroup G) (g:G):g ∈ doubleClass H g :=
  ⟨1,H.one_mem,by rw [one_mul,inv_mul_cancel]; exact H.one_mem⟩
lemma double_subset (h:b ∈ doubleClass H g):doubleClass H b ⊆ doubleClass H g:=by
  obtain ⟨a,ha,hb⟩:=h
  rintro x ⟨z,hz,hx⟩
  refine ⟨z * a,H.mul_mem hz ha,?_⟩
  rw [mul_assoc]
  exact coset_trans ((coset_shift z _ _).mpr hb) hx
lemma double_iff:doubleClass H b = doubleClass H g ↔ b ∈ doubleClass H g:=by
  constructor
  · intro h
    rw [← h]
    exact double_self _ _
  · intro h
    apply Set.Subset.antisymm (double_subset h)
    apply double_subset
    obtain ⟨a,ha,hb⟩:=h
    refine ⟨a⁻¹,H.inv_mem ha,?_⟩
    have hu:=(coset_shift a⁻¹ _ _).mpr (coset_symm hb)
    rwa [inv_mul_cancel_left] at hu
lemma double_sum {s r:Finset G} (hs:Cosets ⊤ H s)
    (hr:Cosets H (overlapGroup H g) r) [DecidableEq (Set G)]
    {W:Type*} [AddCommMonoid W] (F:G → W)
    (hf:∀ a b,a⁻¹ * b ∈ H → F a = F b) :
    (∑ a ∈ r,F (a * g)) = ∑ b ∈ s with doubleClass H b = doubleClass H g,F b:=by
  choose t ht he using fun a:G => hs.cover (a * g) (Subgroup.mem_top _)
  refine Finset.sum_bij (fun a _ => t a) ?_ ?_ ?_ (fun a _ => hf _ _ (he a))
  · intro a ha
    exact Finset.mem_filter.mpr ⟨ht a,double_iff.mpr ⟨a,hr.inside a ha,he a⟩⟩
  · intro a ha b hb hab
    apply hr.distinct a ha b hb
    apply (overlap_iff g (hr.inside a ha) (hr.inside b hb)).mpr
    have h:=he a
    change t a = t b at hab
    rw [hab] at h
    exact coset_trans h (coset_symm (he b))
  · intro b hb
    obtain ⟨hb,hb'⟩:=Finset.mem_filter.mp hb
    obtain ⟨a,ha,hab⟩:=double_iff.mp hb'
    obtain ⟨c,hc,hac⟩:=hr.cover a ha
    have hh:=(overlap_iff g ha (hr.inside c hc)).mp hac
    exact ⟨c,hc,hs.distinct _ (ht c) _ hb
      (coset_trans (coset_symm (he c)) (coset_trans (coset_symm hh) hab))⟩
lemma double_normal {s:Finset G} (hs:Cosets ⊤ H s) (hg:g ∈ s)
    (hn:Normalizes H g) [DecidableEq (Set G)] :
    (s.filter fun b => doubleClass H b = doubleClass H g) = {g}:=by
  ext b
  rw [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨a,ha,hab⟩:=double_iff.mp he
    have h:g⁻¹ * (a * g) ∈ H:=by rw [← mul_assoc]; exact hn a ha
    exact hs.distinct b hb g hg (coset_symm (coset_trans h hab))
  · rintro rfl
    exact ⟨hg,rfl⟩
end DoubleCosets
section LocalTransfer
lemma indecomp_sum_unit {ι:Type*} {M:Valid k A} (hm:IsIndecomposable k M.val)
    (s:Finset ι) (f:ι → Rect M M) (hf:∀ i ∈ s,f i ∈ arrows M M)
    (hu:IsUnit (∑ i ∈ s,f i)):∃ i ∈ s,IsUnit (f i):=by
  classical
  haveI:Nonempty (Ix M):=⟨⟨0,hm.2.1⟩⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty] at hu
    exact (hu.ne_zero rfl).elim
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hu
    have h:∀ j ∈ s,f j ∈ arrows M M :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h':=hf i (Finset.mem_insert_self i s)
    rcases indecomp_add_unit hm h' ((arrows M M).sum_mem h) hu with h₁ | h₂
    · exact ⟨i,Finset.mem_insert_self _ _,h₁⟩
    · obtain ⟨j,hj,h₃⟩:=ih h h₂
      exact ⟨j,Finset.mem_insert_of_mem hj,h₃⟩
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H J:Subgroup (Points k A K)}
    {X:Valid k (C.coord H)} {M N:Valid k A} {g:Points k A K}
lemma Fam.restrict_at (f:Fam C M N)
    (hf:f.fn 1 ∈ arrows (C.rRep H M) (C.rRep H N))
    (hg:∀ a ∈ J,g⁻¹ * a * g ∈ H) :
    f.fn g ∈ arrows (C.rRep J M) (C.rRep J N):=by
  apply (C.restrict_arrow_iff J).mpr
  intro a ha
  have he:=f.move a g
  have h:f.fn g = f.fn (a * g):=f.period hf _ _ (by rw [← mul_assoc]; exact hg a ha)
  rwa [← h] at he
namespace Placement
def Full (m:Placement C H X):Prop:=∀ J,J < H → ¬ m.Relative J
set_option maxHeartbeats 5000000 in
lemma sum_normal (m:Placement C H X) (hx:IsIndecomposable k X.val) (hm:m.Full)
    (f:Fam C m.obj m.obj)
    (hf:f.fn 1 ∈ arrows (C.rRep H m.obj) (C.rRep H m.obj))
    {s:Finset (Points k A K)} (hs:Cosets ⊤ H s)
    (hu:IsUnit (m.leave * (∑ g ∈ s,f.fn g) * m.enter)) :
    ∃ g,Normalizes H g ∧ IsUnit (m.leave * f.fn g * m.enter):=by
  classical
  let t:=s.image (doubleClass H)
  let B:Set (Points k A K) → Rect m.obj m.obj :=
    fun z => ∑ b ∈ s with doubleClass H b = z,f.fn b
  have hsum:∑ z ∈ t,B z = ∑ g ∈ s,f.fn g :=
    Finset.sum_fiberwise_of_maps_to (g:=doubleClass H)
      (fun _ hg => Finset.mem_image_of_mem _ hg) f.fn
  let shifted (g:Points k A K):Fam C m.obj m.obj :=
    ⟨fun a => f.fn (a * g),fun a b => by rw [mul_assoc]; exact f.move _ _⟩
  have overlap (g:Points k A K) :
      (shifted g).fn 1 ∈ arrows (C.rRep (overlapGroup H g) m.obj)
        (C.rRep (overlapGroup H g) m.obj):=by
    change f.fn (1 * g) ∈ _
    rw [one_mul]
    exact f.restrict_at hf (fun _ ha => ha.2)
  have hb (g:Points k A K) {r:Finset (Points k A K)}
      (hr:Cosets H (overlapGroup H g) r) :
      B (doubleClass H g) = ∑ a ∈ r,(shifted g).fn a :=
    (double_sum hs hr f.fn (f.period hf)).symm
  let L:=fun z => m.leave * B z * m.enter
  have hl:∀ z ∈ t,L z ∈ arrows X X:=by
    intro z hz
    obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨r,hr⟩:=smaller_cosets (overlap_le H g)
    dsimp only [L]
    rw [hb g hr]
    exact aComp (M:=X) (N:=C.rRep H m.obj) (T:=X)
      (aComp (M:=C.rRep H m.obj) (N:=C.rRep H m.obj) (T:=X)
        m.leaves ((shifted g).transfer hr (overlap g))) m.enters
  have hu':IsUnit (∑ z ∈ t,L z):=by
    rw [← hsum,Matrix.mul_sum,Matrix.sum_mul] at hu
    exact hu
  obtain ⟨z,hz,h⟩:=indecomp_sum_unit hx t L hl hu'
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
  dsimp only [L] at h
  by_cases hn:Normalizes H g
  · refine ⟨g,hn,?_⟩
    dsimp only [B] at h
    rwa [double_normal hs hg hn,Finset.sum_singleton] at h
  · obtain ⟨r,hr⟩:=smaller_cosets (overlap_le H g)
    rw [hb g hr] at h
    exact (hm _ (overlap_lt hn) ⟨r,hr,shifted g,overlap g,h⟩).elim
end Placement
end Components
end LocalTransfer
section ConjugationLabels
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H:Subgroup (Points k A K)}
    {X Y Z:Valid k (C.coord H)} {g h:Points k A K}
namespace Placement
lemma block_arrow (m:Placement C H X) (hg:Normalizes H g) :
    m.block g ∈ arrows (C.rRep H m.obj) (C.rRep H m.obj) :=
  m.fam.restrict_at m.base_arrow hg
lemma block_at (m:Placement C H X) (hg:Normalizes H g) :
    ∃ T:Valid k (C.coord H),Nonempty (Block C H T m.obj (m.block g)):=by
  have he:m.block g * m.block g = m.block g:=by
    have h:=(m.fam.init g).comp (m.fam.init g)
    change C.Moves _ _ g (m.block 1 * m.block 1) (m.block g * m.block g) at h
    rw [m.idem] at h
    exact h.unique (m.fam.init g)
  obtain ⟨T,i,r,hi,hr,hri,hir⟩:=split_arrow (m.block_arrow hg) he
  exact ⟨T,⟨i,r,hi,hr,hri,hir⟩⟩
def Label (m:Placement C H X) (n:Placement C H Y) (g:Points k A K):Prop :=
  Normalizes H g ∧ C.Factors H (M:=m.obj) (N:=n.obj) (m.block g) (n.block 1)
variable {m:Placement C H X} {n:Placement C H Y} {l:Placement C H Z}
lemma Label.one (h:m.Label n 1):Generates X Y :=
  (m.mainBlock.fIff n.mainBlock).mp h.2
set_option maxHeartbeats 1300000 in
lemma Label.move (a:m.Label n g) (hh:Normalizes H h) :
    C.Factors H (M:=m.obj) (N:=n.obj) (m.block (h * g)) (n.block h):=by
  obtain ⟨W,U,V,hu,hv,he⟩:=a.2
  obtain ⟨u,hU⟩:=Fam.of_restricted (C:=C) (J:=H) (M:=n.obj) (N:=times m.obj W) hu
  obtain ⟨v,hV⟩:=Fam.of_restricted (C:=C) (J:=H) (M:=times m.obj W) (N:=n.obj) hv
  refine ⟨W,u.fn h,v.fn h,u.restrict_at (by rwa [hU]) hh,
    v.restrict_at (by rwa [hV]) hh,?_⟩
  have ht:=((v.init h).comp ((m.shift h g).tensor (Moves.ident C W h))).comp (u.init h)
  rw [hU,hV,he] at ht
  exact ht.unique (n.fam.init h)
lemma Label.trans (a:m.Label n g) (b:n.Label l h):m.Label l (h * g):=by
  obtain ⟨T,⟨t⟩⟩:=m.block_at (b.1.mul a.1)
  obtain ⟨U,⟨u⟩⟩:=n.block_at b.1
  refine ⟨b.1.mul a.1,(t.fIff l.mainBlock).mpr ?_⟩
  exact ((t.fIff u).mp (a.move b.1)).trans ((u.fIff l.mainBlock).mp b.2)
set_option maxHeartbeats 5000000 in
lemma label_of_unit (m:Placement C H X) (n:Placement C H Y)
    (hg:Normalizes H g) {W:Valid k A}
    {U:Rect n.obj (times m.obj W)} {V:Rect (times m.obj W) n.obj}
    (hu:U ∈ arrows n.obj (times m.obj W)) (hv:V ∈ arrows (times m.obj W) n.obj)
    (h:IsUnit (n.leave * (V * grid (m.block g) (1:Rect W W) * U) * n.enter)) :
    m.Label n g:=by
  let p:=grid (m.block g) (1:Rect W W)
  have hp:p ∈ arrows (C.rRep H (times m.obj W)) (C.rRep H (times m.obj W)) :=
    restrict_tensor_arrow (D:=m.obj) (M:=m.obj) (T:=W) (W:=W)
      (m.block_arrow hg) (arrow_id (C.rRep H W))
  have hU:=C.restrict_arrow H hu
  have hV:=C.restrict_arrow H hv
  obtain ⟨L,he⟩:=h
  have hL:L.val ∈ arrows Y Y:=by
    rw [show L.val = n.leave * (V * p * U) * n.enter from he]
    exact aComp (M:=Y) (N:=C.rRep H n.obj) (T:=Y)
      (aComp (M:=C.rRep H n.obj) (N:=C.rRep H n.obj) (T:=Y) n.leaves
        (aComp (M:=C.rRep H n.obj) (N:=C.rRep H (times m.obj W))
            (T:=C.rRep H n.obj)
          (aComp (M:=C.rRep H (times m.obj W)) (N:=C.rRep H (times m.obj W))
              (T:=C.rRep H n.obj) hV hp) hU)) n.enters
  have hi:=arrow_inverse L hL
  refine ⟨hg,W,U * n.block 1,n.enter * L.inv * n.leave * V,
    aComp (M:=C.rRep H n.obj) (N:=C.rRep H n.obj)
      (T:=C.rRep H (times m.obj W)) hU n.base_arrow,
    aComp (M:=C.rRep H (times m.obj W)) (N:=C.rRep H n.obj)
      (T:=C.rRep H n.obj)
      (aComp (M:=C.rRep H n.obj) (N:=Y) (T:=C.rRep H n.obj)
        (aComp (M:=Y) (N:=Y) (T:=C.rRep H n.obj) n.enters hi) n.leaves) hV,
    ?_⟩
  calc
    n.enter * L.inv * n.leave * V * p * (U * n.block 1) =
        n.enter * (L.inv * (n.leave * (V * p * U) * n.enter)) * n.leave:=by
          rw [n.base]
          simp only [Matrix.mul_assoc]
    _ = n.block 1:=by
      rw [← show L.val = n.leave * (V * p * U) * n.enter from he,L.inv_val,
        Matrix.mul_one,n.base]
set_option maxHeartbeats 3000000 in
lemma lfac (m:Placement C H X) (n:Placement C H Y)
    (hy:IsIndecomposable k Y.val) (hn:n.Full) {W:Valid k A}
    {U:Rect n.obj (times m.obj W)} {V:Rect (times m.obj W) n.obj}
    (hu:U ∈ arrows n.obj (times m.obj W)) (hv:V ∈ arrows (times m.obj W) n.obj)
    (h:IsUnit (n.leave * (V * U) * n.enter)) :
    ∃ g,m.Label n g:=by
  let f:=((Fam.constant C hv).comp
    (m.fam.prod (Fam.constant C (arrow_id W)))).comp (Fam.constant C hu)
  have hf:f.fn 1 ∈ arrows (C.rRep H n.obj) (C.rRep H n.obj) :=
    aComp (M:=C.rRep H n.obj) (N:=C.rRep H (times m.obj W))
      (T:=C.rRep H n.obj)
      (aComp (M:=C.rRep H (times m.obj W)) (N:=C.rRep H (times m.obj W))
        (T:=C.rRep H n.obj) (C.restrict_arrow H hv)
        (restrict_tensor_arrow (D:=m.obj) (M:=m.obj) (T:=W) (W:=W)
          m.base_arrow (arrow_id (C.rRep H W))))
      (C.restrict_arrow H hu)
  obtain ⟨s,hs,_⟩:=full_cosets H
  have he:∑ a ∈ s,f.fn a = V * U:=by
    change ∑ a ∈ s,V * grid (m.block a) (1:Rect W W) * U = V * U
    rw [← Matrix.sum_mul,← Matrix.mul_sum,← grid_sum_left,m.total s hs,grid_one,Matrix.mul_one]
  have h':IsUnit (n.leave * (∑ a ∈ s,f.fn a) * n.enter):=by rwa [he]
  obtain ⟨g,hg,h₁⟩:=n.sum_normal hy hn f hf hs h'
  exact ⟨g,m.label_of_unit n hg hu hv h₁⟩
end Placement
end Components
end ConjugationLabels
section SubgroupFiniteness
namespace Components
variable {K:Type*} [Field K] [Algebra k K] [IsAlgClosed K] [Module.Finite k A]
    {C:Components k A K} {H:Subgroup (Points k A K)}
    {x:ℕ → Valid k (C.coord H)}
namespace Placement
set_option maxHeartbeats 5000000 in
lemma lthru (m:∀ i,Placement C H (x i)) {j:ℕ}
    (hx:IsIndecomposable k (x j).val) (hm:(m j).Full) {t:Finset ℕ}
    (ht:(1:Rect (m j).obj (m j).obj) ∈
      thru (mults (fun i => (m i).obj) t) (m j).obj (m j).obj) :
    ∃ i ∈ t,∃ g,(m i).Label (m j) g:=by
  haveI:Nonempty (Ix (x j)):=⟨⟨0,hx.2.1⟩⟩
  let n:=m j
  let S:=mults (fun i => (m i).obj) t
  have ha (P:Rect n.obj n.obj) (hp:P ∈ thru S n.obj n.obj) :
      n.leave * P * n.enter ∈ arrows (x j) (x j) :=
    aComp (M:=x j) (N:=C.rRep H n.obj) (T:=x j)
      (aComp (M:=C.rRep H n.obj) (N:=C.rRep H n.obj) (T:=x j)
        n.leaves (C.restrict_arrow H (thruLe S _ _ hp))) n.enters
  have aux (P:Rect n.obj n.obj) (hp:P ∈ thru S n.obj n.obj) :
      IsUnit (n.leave * P * n.enter) → ∃ i ∈ t,∃ g,(m i).Label n g:=by
    unfold thru at hp
    refine Submodule.span_induction (p:=fun P _ =>
      IsUnit (n.leave * P * n.enter) → ∃ i ∈ t,∃ g,(m i).Label n g) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨_,⟨i,hi,W,rfl⟩,U,V,hu,hv,rfl⟩ h
      exact ⟨i,hi,(m i).lfac n hx hm hu hv h⟩
    · intro h
      rw [Matrix.mul_zero,Matrix.zero_mul] at h
      exact (h.ne_zero rfl).elim
    · intro P Q hp hq hP hQ h
      rw [Matrix.mul_add,Matrix.add_mul] at h
      exact (indecomp_add_unit hx (ha _ hp) (ha _ hq) h).elim hP hQ
    · intro c P _ ih h
      rw [Matrix.mul_smul,Matrix.smul_mul,Algebra.smul_def] at h
      exact ih (isUnit_of_mul_isUnit_right h)
  exact aux _ ht (by rw [Matrix.mul_one,n.split]; exact isUnit_one)
lemma full_pair (m:∀ i,Placement C H (x i))
    (hx:∀ i,IsIndecomposable k (x i).val) (hm:∀ i,(m i).Full)
    (ht:TensorFinite k A) :
    ∃ i j,i < j ∧ ∃ g,(m i).Label (m j) g:=by
  obtain ⟨t,h⟩:=ht.retracts (fun i => (m i).obj)
  let j:=t.sup id + 1
  obtain ⟨i,hi,hg⟩:=lthru m (hx j) (hm j) (h j)
  exact ⟨i,j,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi),hg⟩
lemma full_generates (m:∀ i,Placement C H (x i))
    (hx:∀ i,IsIndecomposable k (x i).val) (hm:∀ i,(m i).Full)
    (ht:TensorFinite k A) :
    ∃ i j,i < j ∧ Generates (x i) (x j):=by
  let r:=fun g i j => (m i).Label (m j) g
  obtain ⟨i,j,hij,hr⟩:=remove_labels r (fun a b => Label.trans a b) (fun f _ =>
    full_pair (fun i => m (f i)) (fun i => hx (f i)) (fun i => hm (f i)) ht)
  exact ⟨i,j,hij,Label.one hr⟩
end Placement
set_option maxHeartbeats 800000 in
theorem tensor_finite_subgroup (C:Components k A K) (ht:TensorFinite k A)
    (H:Subgroup (Points k A K)):TensorFinite k (C.coord H):=by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    apply tensor_finite_of_pairs
    intro x hx
    by_contra! hb
    let m:=fun i => Classical.choice (C.placement H (x i))
    choose n hn using fun J:{J:Subgroup (Points k A K) // J < H} =>
      Placement.relative_bound m hx hb J.property.le (ih J.val J.property)
    obtain ⟨N,hN⟩:=Finite.bddAbove_range n
    have hm (i:ℕ):(m (N + i)).Full:=by
      intro J hj
      exact hn ⟨J,hj⟩ _ ((hN (Set.mem_range_self (f:=n) ⟨J,hj⟩)).trans (Nat.le_add_right _ _))
    obtain ⟨i,j,hij,hg⟩ :=
      Placement.full_generates (fun i => m (N + i)) (fun i => hx (N + i)) hm ht
    exact hb _ _ (Nat.add_lt_add_left hij N) hg
set_option maxHeartbeats 800000 in
theorem finite_of_split (C:Components k A K) {p:ℕ} [CharP k p]
    (hp:p.Prime) (ht:TensorFinite k A):HasFiniteRepresentationType k A:=by
  haveI:Fact p.Prime:=⟨hp⟩
  obtain ⟨P⟩:=(inferInstance:Nonempty (Sylow p (Points k A K)))
  haveI:Module.Finite k (C.coord P.toSubgroup):=C.proj_finite P.toSubgroup
  have hi:(P.toSubgroup.index:k) ≠ 0 :=
    fun he => P.not_dvd_index ((CharP.cast_eq_zero_iff k p _).mp he)
  exact C.finite_of_index P.toSubgroup hi (finite_of_p_components hp
    (C.points_p_group P.toSubgroup P.isPGroup') (C.tensor_finite_subgroup ht P.toSubgroup))
end Components
end SubgroupFiniteness
section Conclusion
open scoped TensorProduct
set_option maxHeartbeats 1600000 in
theorem finite_of_tensor [Module.Finite k A] {p:ℕ} [CharP k p]
    (hp:p.Prime) (ht:TensorFinite k A):HasFiniteRepresentationType k A:=by
  obtain ⟨L,hl,hg,⟨C⟩⟩ :=
    split_after_galois (k:=k) (K:=AlgebraicClosure k) (A:=A) hp
  haveI:Module.Finite k L:=hl
  haveI:IsGalois k L:=hg
  haveI:CharP L p:=CharP.of_ringHom_of_ne_zero (algebraMap k L) p hp.ne_zero
  have ht':TensorFinite L (L ⊗[k] A):=tensor_finite_galois ht
  exact finite_descends (L:=L) (C.finite_of_split hp ht')
theorem finite_of_noetherian [Module.Finite k A] [IsNoetherianRing (GreenRing k A)] :
    HasFiniteRepresentationType k A:=by
  rcases CharP.exists' k with h0 | ⟨p,hp,hc⟩
  · exact finite_char_zero
  · exact finite_of_tensor hp.out tensor_finite
theorem equivalence [Module.Finite k A] :
    Algebra.FiniteType ℤ (GreenRing k A) ↔ HasFiniteRepresentationType k A:=by
  refine ⟨?_,finite_type_of_rep_finite⟩
  intro h
  letI:IsNoetherianRing (GreenRing k A) :=
    Algebra.FiniteType.isNoetherianRing ℤ (GreenRing k A) (h:=h)
  exact finite_of_noetherian
end Conclusion
end BloomGreen
theorem OMA.solution:type_of% @OMA.S_mo_506915.main:=by
  intro k _ A _ _ _
  exact BloomGreen.equivalence
