import OMAStatements.S_mo_198948
import Mathlib

open scoped TensorProduct
open OMA.S_mo_198948

namespace OMA_Helpers
universe u

variable {k : Type u} [CommRing k] {R S : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]

-- Put R in degree zero and the kernel of f in degree one.
def P (f : R →ₐ[k] S) : Subalgebra k (TrivSqZeroExt R R) where
  carrier := {x | f x.snd = 0}
  mul_mem' := by intro a b ha hb; simp_all
  add_mem' := by intro a b ha hb; simp_all
  algebraMap_mem' := by simp [TrivSqZeroExt.algebraMap_eq_inl']

variable (f : R →ₐ[k] S)

def pdeg (n : ℤ) : Submodule k (P f) where
  carrier := {x | (n ≠ 0 → x.1.fst = 0) ∧ (n ≠ 1 → x.1.snd = 0)}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun h => by simp [ha h, hb h], fun h => by simp [ha' h, hb' h]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨fun h => by simp [hx h], fun h => by simp [hx' h]⟩

theorem pext {x y : P f} (h1 : x.1.fst = y.1.fst) (h2 : x.1.snd = y.1.snd) :
    x = y := Subtype.ext (TrivSqZeroExt.ext h1 h2)

def low (x : R) : P f := ⟨TrivSqZeroExt.inl x, by change f 0 = 0; simp⟩
def high (x : R) (hx : f x = 0) : P f := ⟨TrivSqZeroExt.inr x, hx⟩

def pd : P f →ₗ[k] P f where
  toFun x := low f x.1.snd
  map_add' := by intro x y; apply pext <;> simp [low]
  map_smul' := by intro c x; apply pext <;> simp [low]

theorem internal : DirectSum.IsInternal (pdeg f) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hy
    apply pext
    · by_cases hi : i = 0
      · have e : (⨆ j, ⨆ _ : j ≠ i, pdeg f j) ≤ pdeg f 1 :=
          iSup₂_le fun j hj a ha => ⟨fun _ => ha.1 (by omega), by simp⟩
        exact (e hy).1 (by decide)
      · exact hx.1 hi
    · by_cases hi : i = 1
      · have e : (⨆ j, ⨆ _ : j ≠ i, pdeg f j) ≤ pdeg f 0 :=
          iSup₂_le fun j hj a ha => ⟨by simp, fun _ => ha.2 (by omega)⟩
        exact (e hy).2 (by decide)
      · exact hx.2 hi
  · apply eq_top_iff.mpr
    intro x _
    have e : x = low f x.1.fst + high f x.1.snd x.2 := by
      apply pext <;> simp [low, high]
    rw [e]
    apply Submodule.add_mem
    · exact (le_iSup (pdeg f) 0) ⟨by simp, fun _ => rfl⟩
    · exact (le_iSup (pdeg f) 1) ⟨fun _ => rfl, by simp⟩

def dg : DGAlg k (P f) where
  deg := pdeg f
  isInternal := internal f
  one_mem := ⟨by simp, fun _ => rfl⟩
  mul_mem := by
    rintro m n a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change (m + n ≠ 0 → a.1.fst * b.1.fst = 0) ∧
      (m + n ≠ 1 → a.1.fst * b.1.snd + a.1.snd * b.1.fst = 0)
    grind
  d := pd f
  d_mem := by
    intro n a ha
    exact ⟨fun h => ha.2 (by omega), fun _ => rfl⟩
  d_d := by intro a; exact pext f rfl rfl
  leibniz := by
    intro n a ha b
    by_cases h : n = 0
    · subst n
      apply pext <;> simp [pd, low, ha.2 (by decide)]
    by_cases h' : n = 1
    · subst n
      rw [Int.negOnePow_one]
      apply pext <;> simp [pd, low, ha.1 (by decide)]
    rw [show a = 0 from pext f (ha.1 h) (ha.2 h')]
    rcases Int.even_or_odd n with hn | hn
    · simp [Int.negOnePow_even _ hn]
    · simp [Int.negOnePow_odd _ hn]

def proj : P f →ₐ[k] R := (TrivSqZeroExt.fstHom k R R).comp (P f).val

theorem ac (hf : Function.Surjective f) :
    IsAcyclicFibration (dg f) (degZero k S) (f.comp (proj f)) := by
  have sur : ∀ n : ℤ, ∀ s ∈ (degZero k S).deg n,
      ∃ r ∈ pdeg f n, pd f r = 0 ∧ f r.1.fst = s := by
    intro n s hs
    by_cases hn : n = 0
    · subst n
      obtain ⟨x, hx⟩ := hf s
      exact ⟨low f x, ⟨by simp, fun _ => rfl⟩, pext f rfl rfl, hx⟩
    simp [degZero, hn] at hs
    subst s
    exact ⟨0, zero_mem _, map_zero _, map_zero f⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n a ha
    change a ∈ pdeg f n at ha
    change f a.1.fst ∈ (degZero k S).deg n
    by_cases hn : n = 0
    · simp [degZero, hn]
    simp [degZero, hn, ha.1 hn]
  · exact fun a => a.2
  · intro n s hs
    obtain ⟨r, hr, _, e⟩ := sur n s hs
    exact ⟨r, hr, e⟩
  · intro n s hs _
    obtain ⟨r, hr, hd, e⟩ := sur n s hs
    exact ⟨r, hr, hd, 0, zero_mem _, by rw [map_zero, add_zero]; exact e⟩
  · rintro n r hr hd ⟨t, _, ht⟩
    change f r.1.fst = 0 at ht
    have hs : r.1.snd = 0 := congrArg (fun x : P f => x.1.fst) hd
    exact ⟨high f _ ht, ⟨fun _ => rfl, fun h => hr.1 (by omega)⟩, pext f rfl hs⟩

variable {f} {A : Type u} [Ring A] [Algebra k A]

theorem fromZero (d : DGAlg k R) (g : A →ₐ[k] R)
    (hg : ∀ a, g a ∈ d.deg 0 ∧ d.d (g a) = 0) : IsDGHom (degZero k A) d g := by
  constructor
  · intro n a ha
    by_cases h : n = 0
    · subst n
      exact (hg a).1
    simp [degZero, h] at ha
    subst a
    simp
  · intro a
    rw [(hg a).2]
    exact map_zero g

theorem llp_of_cof (h : IsCofibrant (degZero k A)) : HasLLPAgainstSurj k A := by
  intro R S _ _ _ _ f hf g
  obtain ⟨l, _, hl⟩ := h _ _ _ (ac f hf) g
    (fromZero _ _ fun a => by simp [degZero])
  exact ⟨(proj f).comp l, hl⟩

-- An acyclic fibration is surjective on cycles in degree zero.
def cycles (d : DGAlg k R) : Subalgebra k R where
  carrier := {x | x ∈ d.deg 0 ∧ d.d x = 0}
  add_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨add_mem ha hb, by rw [map_add, da, db, add_zero]⟩
  mul_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨by simpa using d.mul_mem ha hb, by simp [d.leibniz ha, da, db]⟩
  algebraMap_mem' := by
    intro c
    have e := d.leibniz d.one_mem 1
    simp at e
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(d.deg 0).smul_mem _ d.one_mem, by simp [e]⟩

theorem cof_of_llp (h : HasLLPAgainstSurj k A) : IsCofibrant (degZero k A) := by
  intro R S _ _ _ _ d e f hf g hg
  let F : cycles d →ₐ[k] cycles e := (f.comp (cycles d).val).codRestrict (cycles e)
    fun x => ⟨hf.1.1 0 _ x.2.1, by
      change e.d (f x.1) = 0
      rw [← hf.1.2, x.2.2, map_zero]⟩
  let G : A →ₐ[k] cycles e := g.codRestrict (cycles e)
    fun a => ⟨hg.1 0 _ (by simp [degZero]), (hg.2 a).symm.trans (map_zero g)⟩
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨r, hr, dr, t, ht, eq⟩ := hf.2.2.1 0 _ y.2.1 y.2.2
    obtain ⟨x, hx, ex⟩ := hf.2.1 _ _ ht
    refine ⟨⟨r - d.d x, sub_mem hr (d.d_mem hx), by rw [map_sub, dr, d.d_d, sub_zero]⟩,
      Subtype.ext ?_⟩
    change f (r - d.d x) = y.1
    rw [map_sub, hf.1.2, ex, eq, add_sub_cancel_right]
  obtain ⟨l, hl⟩ := h F hs G
  refine ⟨(cycles d).val.comp l, fromZero _ _ (fun a => (l a).2), ?_⟩
  exact AlgHom.ext fun a => congrArg Subtype.val (DFunLike.congr_fun hl a)

theorem llp_poly : HasLLPAgainstSurj k (Polynomial k) := by
  intro R S _ _ _ _ f hf g
  obtain ⟨x, hx⟩ := hf (g Polynomial.X)
  exact ⟨Polynomial.aeval x, Polynomial.algHom_ext (by simp [hx])⟩

theorem llp_free (α : Type u) : HasLLPAgainstSurj k (FreeAlgebra k α) := by
  intro R S _ _ _ _ f hf g
  choose x hx using fun i => hf (g (FreeAlgebra.ι k i))
  refine ⟨FreeAlgebra.lift k x, ?_⟩
  ext i
  simp [hx]

theorem commllp : HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro R S _ _ _ _ f hf g
  choose x hx using fun i => hf (g (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval x, ?_⟩
  ext i
  simp [hx]

noncomputable def tensorEquiv (k : Type u) [CommRing k] :
    Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  (polyEquivTensor k (Polynomial k)).symm.trans (Polynomial.Bivariate.equivMvPolynomial k)

def upper (k : Type u) [CommRing k] : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {a | a 1 0 = 0 ∧ a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 1 1 = a 0 0 ∧ a 2 2 = a 0 0}
  add_mem' := by
    rintro a b ⟨h,i,j,l,m⟩ ⟨p,q,r,s,t⟩
    simp [h,i,j,l,m,p,q,r,s,t]
  mul_mem' := by
    rintro a b ⟨h,i,j,l,m⟩ ⟨p,q,r,s,t⟩
    simp [Matrix.mul_apply, Fin.sum_univ_succ, h,i,j,l,m,p,q,r,s,t]
  algebraMap_mem' := by
    intro x
    simp [Algebra.algebraMap_eq_smul_one]

-- Forget the top right entry, where the two products of lifts will differ.
def drop : upper k →ₐ[k] TrivSqZeroExt k (k × k) where
  toFun a := ⟨a.1 0 0, a.1 0 1, a.1 1 2⟩
  map_zero' := rfl
  map_one' := by
    apply TrivSqZeroExt.ext
    · change (1 : Matrix (Fin 3) (Fin 3) k) 0 0 = 1
      simp
    · apply Prod.ext <;> simp
  map_add' := by intro a b; rfl
  map_mul' := by
    rintro ⟨a,h,i,j,l,m⟩ ⟨b,p,q,r,s,t⟩
    apply TrivSqZeroExt.ext
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, p,q]; rfl
    · apply Prod.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, h,r,s,t,l] <;> rfl
  commutes' := by
    intro x
    apply TrivSqZeroExt.ext
    · simp [Algebra.algebraMap_eq_smul_one]
    · apply Prod.ext <;> simp [Algebra.algebraMap_eq_smul_one]

theorem dropsur : Function.Surjective (drop (k := k)) := by
  intro x
  exact ⟨⟨!![x.fst, x.snd.1, 0; 0, x.fst, x.snd.2; 0, 0, x.fst],
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩

theorem not_llp [Nontrivial k] : ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro h
  let v : Fin 2 → TrivSqZeroExt k (k × k) := ![⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
  obtain ⟨g, hg⟩ := h drop dropsur (MvPolynomial.aeval v)
  let a := g (MvPolynomial.X 0)
  let b := g (MvPolynomial.X 1)
  have he (i : Fin 2) : drop (g (MvPolynomial.X i)) = v i := by
    rw [← AlgHom.comp_apply, hg, MvPolynomial.aeval_X]
  have ha : a.1 0 0 = 0 := congrArg TrivSqZeroExt.fst (he 0)
  have hb : b.1 0 0 = 0 := congrArg TrivSqZeroExt.fst (he 1)
  have ha' : a.1 0 1 = 1 := congrArg (fun z => z.snd.1) (he 0)
  have hb' : b.1 0 1 = 0 := congrArg (fun z => z.snd.1) (he 1)
  have hb'' : b.1 1 2 = 1 := congrArg (fun z => z.snd.2) (he 1)
  have e : a * b = b * a := by
    unfold a b
    rw [← map_mul, mul_comm, map_mul]
  have eq : (a.1 * b.1) 0 2 = (b.1 * a.1) 0 2 := congrArg (fun z : upper k => z.1 0 2) e
  have ea : a.1 2 2 = a.1 0 0 := a.2.2.2.2.2
  have eb : b.1 2 2 = b.1 0 0 := b.2.2.2.2.2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, ea, eb, ha, hb, ha', hb', hb''] at eq

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_198948.main := by
  intro k _ _
  refine ⟨fun A _ _ => ⟨llp_of_cof, cof_of_llp⟩, cof_of_llp llp_poly,
    fun α => cof_of_llp (llp_free α), ⟨tensorEquiv k⟩, not_llp,
    fun h => not_llp (llp_of_cof h), ?_, commllp⟩
  intro h
  apply not_llp (k := k)
  intro R S _ _ _ _ f hf g
  let e := tensorEquiv k
  obtain ⟨l, hl⟩ := llp_of_cof h f hf (g.comp e.toAlgHom)
  refine ⟨l.comp e.symm.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro a
  change (f.comp l) (e.symm a) = g a
  rw [hl]
  simp
