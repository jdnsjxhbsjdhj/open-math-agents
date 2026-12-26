import OMAStatements.S_mo_452446

/-!
Source: https://mathoverflow.net/questions/452446
Credit: @Cameron-Lyons (Codex)

The entire line works, including the point at infinity and the collisions
(for rigidity and the tangent test). For the endomorphisms, independent
motions of the fixed points give a single common line of defect matrices.
Three nonzero defects are impossible by quadratic interpolation. At
least 2g−1 sample points remain, forcing polynomial identities and then
a common scalar in both Hodge blocks. Integrality recovers the integer.
-/

namespace OMA.S_mo_452446
noncomputable section
open Polynomial
open scoped Classical

variable {n g : ℕ}

open TrivSqZeroExt in
private theorem liftMotion (R : Type) [CommRing R] [Algebra R ℂ] [Algebra.FormallySmooth R ℂ]
    (f : R →+* DualNumber ℂ) (h : ∀ r, (f r).fst = algebraMap R ℂ r) :
    ∃ D : Motion, ∀ r, D.d (algebraMap R ℂ r) = (f r).snd := by
  let : Algebra R (DualNumber ℂ) := f.toAlgebra
  let π : DualNumber ℂ →ₐ[R] ℂ := ⟨fstHom ℂ ℂ ℂ, h⟩
  have hs : Function.Surjective π := fun z => ⟨inl z, rfl⟩
  have hk : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (.id R ℂ) π hs hk
  have hl (x) : (l x).fst = x := Algebra.FormallySmooth.liftOfSurjective_apply (.id R ℂ) π hs hk x
  exact ⟨⟨fun x => (l x).snd, fun x y => by simp,
    fun x y => by rw [map_mul, DualNumber.snd_mul, hl, hl]⟩, fun r => congrArg snd (l.commutes r)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem moveBasis {ι : Type} {b : ι → ℂ}
    (hb : IsTranscendenceBasis ℚ b) (v : ι → ℂ) :
    ∃ D : Motion, ∀ i, D.d (b i) = v i := by
  let R := Algebra.adjoin ℚ (Set.range b)
  let K := IntermediateField.adjoin ℚ (Set.range b)
  have : Algebra.FormallySmooth R K := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.IsAlgebraic K ℂ := hb.isAlgebraic_field
  have : Algebra.FormallyEtale K ℂ := .of_isSeparable K ℂ
  have : Algebra.FormallySmooth R ℂ := .comp R K ℂ
  let u : ι → DualNumber ℂ := fun i => (b i, v i)
  let f : R →ₐ[ℚ] DualNumber ℂ := (MvPolynomial.aeval u).comp hb.1.repr
  obtain ⟨D, hD⟩ := liftMotion R f fun r =>
    (MvPolynomial.comp_aeval_apply u (TrivSqZeroExt.fstHom ℚ ℂ ℂ) (hb.1.repr r)).trans
      (hb.1.aeval_repr r)
  refine ⟨D, fun i => ?_⟩
  have e := hD (hb.1.aevalEquiv (MvPolynomial.X i))
  change D.d (MvPolynomial.aeval b (MvPolynomial.X i)) = _ at e
  simp [f, AlgebraicIndependent.repr] at e
  exact e

open Cardinal in
private theorem existFree (n : ℕ) : ∃ a : Fin n → ℂ, FreePoints a := by
  obtain ⟨ι,b,hb⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have h : ℵ₀ < #ℂ := by simp [aleph0_lt_continuum]
  have : Infinite ι := infinite_iff.2 (h.le.trans_eq
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' b hb mk_le_aleph0 h))
  let e : Fin n ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  refine ⟨b ∘ e,hb.1.comp _ e.injective,fun i => ?_⟩
  obtain ⟨D,hD⟩ := moveBasis hb (fun j => if j = e i then 1 else 0)
  exact ⟨D,fun j => by simp [hD]⟩

private theorem tooMany {a : Fin n → ℂ} (ha : Function.Injective a) (S : Finset (Fin n))
    (P : ℂ[X]) (h : ∀ i ∈ S, P.eval (a i) = 0) (hc : P.natDegree < S.card) : P = 0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (ha.comp Subtype.val_injective)
    (fun i : S => h i i.2) (by simpa)

private theorem quadratic {a : Fin n → ℂ} (ha : Function.Injective a) (S : Finset (Fin n))
    (hc : 2 < S.card) {p q r : ℂ} (h : ∀ i ∈ S, p*(a i)^2+q*a i+r = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have hP := tooMany ha S (C p * X ^ 2 + C q * X + C r)
    (fun i hi => by simpa using h i hi) (natDegree_quadratic_le.trans_lt hc)
  have f (x : ℂ) : p*x^2+q*x+r = 0 := by simpa using congrArg (eval x) hP
  exact ⟨by linear_combination (f 1 + f (-1))/2 - f 0, by linear_combination (f 1 - f (-1))/2,
    by simpa using f 0⟩

private theorem dropOne {α : Type} (b : Fin n → α) (hb : Function.Injective b) (t : α) :
    n ≤ (Finset.univ.filter (fun i => b i ≠ t)).card + 1 := by
  have := Finset.card_le_one.2
    fun x (hx : x ∈ Finset.univ.filter fun i => ¬b i ≠ t) y hy => hb (by simp_all)
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => b i ≠ t)
  rw [Finset.card_fin] at this
  omega

private theorem tangent {a : Fin n → ℂ} (ha : Function.Injective a) (hn : 4 ≤ n) :
    Immersed a := by
  intro t p q r δ h he
  have := dropOne (fun i => (a i : P1)) (OnePoint.coe_injective.comp ha) t
  obtain ⟨rfl,rfl,rfl⟩ := quadratic ha (Finset.univ.filter fun i => (a i : P1) ≠ t)
    (by omega) (p:=p) (q:=q) (r:=r) fun i hi => h i (Finset.mem_filter.1 hi).2.symm
  subst he
  rcases t with _ | z <;> simp [vf]

/-- Differentiate the fractional-linear identity at a stationary input. -/
private theorem differentiated (D : Motion) {x y u v w r : ℂ} (h : u*x+v = y*(w*x+r))
    (hx : D.d x = 0) :
    (D.d u*w-u*D.d w)*x^2 +
      (D.d u*r+D.d v*w-u*D.d r-v*D.d w)*x +
      (D.d v*r-v*D.d r) = D.d y*(w*x+r)^2 := by
  have e := congrArg D.d h
  simp only [D.add,D.mul,hx,mul_zero,zero_add] at e
  linear_combination (w*x+r) * e - (D.d w*x+D.d r) * h

/-- No nontrivial match of the fixed branch points: the derivative of a
fractional linear map has quadratic numerator. -/
private theorem rigid {a : Fin n → ℂ} (ha : FreePoints a) (hn : 6 ≤ n)
    (t s : P1) (M : P1 ≃ P1) (hm : Matches a t s M) :
    M = Equiv.refl P1 ∧ t = s := by
  obtain ⟨⟨u,v,w,r,hu,hf⟩,e,he⟩ := hm
  have hc := dropOne (fun i => M ↑(a i))
    (M.injective.comp (OnePoint.coe_injective.comp ha.1.injective)) s
  set S := Finset.univ.filter fun i => M ↑(a i) ≠ s
  have H : ∀ i ∈ S, ∃ j, M ↑(a i) = ↑(a j) := fun i hi => by
    have h := he (some i)
    rcases h' : e (some i) with _ | j <;> rw [h'] at h
    exacts [((Finset.mem_filter.1 hi).2 h).elim, ⟨j, h⟩]
  have hS : ∀ i ∈ S, M ↑(a i) = ↑(a i) := by
    intro i hi
    obtain ⟨j,hj⟩ := H i hi
    by_cases hij : i = j
    · simpa [hij] using hj
    obtain ⟨D,hD⟩ := ha.2 j
    have hq := fun (k l : Fin n) (hkl : M ↑(a k) = ↑(a l)) (hk : k ≠ j) =>
      differentiated D ((hf _ _).mp hkl) (by rw [hD, if_neg hk])
    have := Finset.pred_card_le_card_erase (s := S) (a := i)
    have := Finset.pred_card_le_card_erase (s := S.erase i) (a := j)
    obtain ⟨hp,hq',hr⟩ := quadratic ha.1.injective ((S.erase i).erase j) (by omega) fun k hk =>
      (H k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).elim fun l hl =>
        (hq k l hl (Finset.ne_of_mem_erase hk)).trans (by
          rw [hD, if_neg, zero_mul]
          rintro rfl
          exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            (ha.1.injective (OnePoint.coe_injective (M.injective (hl.trans hj.symm)))))
    have := hq i j hj hij
    rw [hp,hq',hr,hD,if_pos rfl] at this
    have he : w * a i + r = 0 := sq_eq_zero_iff.1 (by linear_combination -this)
    exact (hu (by linear_combination (u - w * a j) * he - w * (hf _ _).1 hj)).elim
  obtain ⟨hw,hru,hv⟩ := quadratic ha.1.injective S (by omega) (p := w) (q := r - u) (r := -v)
    fun i hi => by linear_combination -(hf _ _).1 (hS i hi)
  have hfin (x : ℂ) : M ↑x = ↑x := (hf x x).2 (by linear_combination -x^2 * hw - x * hru - hv)
  have hinf : M none = none := by
    rcases h : M none with _ | x
    · rfl
    · cases M.injective ((hfin x).trans h.symm)
  have hId : M = Equiv.refl P1 := Equiv.ext <| OnePoint.forall.2 ⟨hinf, hfin⟩
  refine ⟨hId, ?_⟩
  rw [hId] at he
  have h0 := he none
  rcases h : e none with _ | i <;> rw [h] at h0
  · exact h0
  have h1 := he (some i)
  rcases h' : e (some i) with _ | j <;> rw [h'] at h1
  · exact h0.trans h1
  cases ha.1.injective (OnePoint.coe_injective h1)
  cases e.injective (h.trans h'.symm)

private def defect (A B : Forms g) (x : ℂ) := atPoint g x * A - B * atPoint g x

private theorem common {a : Fin n → ℂ} (ha : FreePoints a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) {A B : Forms g}
    (hc : ∀ D : Motion, period g a t D * A = B * period g a t D) :
    ∃ E : Forms g, ∀ i, ∃ u : ℂ, defect A B (a i) = u • E := by
  refine ⟨B * extra g a t - extra g a t * A, fun i => ?_⟩
  obtain ⟨D,hD⟩ := ha.2 i
  have hp : period g a t D = weight a t i • atPoint g (a i) + speed D t • extra g a t := by
    simp [period,hD,ite_mul,ite_smul]
  have h := hc D
  rw [hp,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm] at h
  have e : weight a t i • defect A B (a i) =
      speed D t • (B * extra g a t - extra g a t * A) := by
    rw [defect, smul_sub,smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
  have hw : weight a t i ≠ 0 := inv_ne_zero <| mul_ne_zero (by
      rcases t with _ | z
      exacts [one_ne_zero, sub_ne_zero.2 fun e => ht i (congrArg some e.symm)])
    (Finset.prod_ne_zero_iff.2 fun k hk =>
      sub_ne_zero.2 (ha.1.injective.ne (Finset.ne_of_mem_erase hk).symm))
  refine ⟨(weight a t i)⁻¹ * speed D t,?_⟩
  rw [mul_smul,← e,inv_smul_smul₀ hw]

/-- Polynomial representing the action on one of the monomials. -/
private def column (A : Forms g) (j : Fin g) : ℂ[X] :=
  ∑ k : Fin g, C (A k j) * X ^ k.val

private theorem col_le (A : Forms g) (j : Fin g) :
    (column A j).natDegree ≤ g-1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))

private theorem col_coeff (A : Forms g) (k j : Fin g) :
    (column A j).coeff k.val = A k j := by
  simp [column,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]

private theorem entries (A B : Forms g) (x : ℂ) (i j : Fin g) :
    defect A B x i j = x^i.val*(column A j).eval x - x^j.val*(column B.transpose i).eval x := by
  simp only [defect,atPoint,Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply,
    column,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Matrix.transpose_apply,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

private theorem identityOfBad {a : Fin n → ℂ} (A B E : Forms g) (z : Fin g)
    (hz : z.val = 0) (S : Finset (Fin n))
    (hb : ∀ k ∈ S, defect A B (a k) ≠ 0)
    (he : ∀ k, ∃ u : ℂ, defect A B (a k) = u • E) :
    ∀ i j, ∀ k ∈ S, E i j - a k ^ i.val * E z j - a k ^ j.val * E i z +
      a k ^ i.val * a k ^ j.val * E z z = 0 := by
  intro i j k hk
  obtain ⟨u,hu⟩ := he k
  have hne : u ≠ 0 := fun h => hb k hk (by rw [hu,h,zero_smul])
  have e (l m : Fin g) :
      u * E l m = a k ^ l.val * (column A m).eval (a k) -
        a k ^ m.val * (column B.transpose l).eval (a k) := by
    rw [← entries,hu]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left hne
  rw [mul_add,mul_sub,mul_sub,mul_left_comm u,mul_left_comm u,mul_left_comm u,e,e,e,e,hz,pow_zero]
  ring

/-- A nonzero common defect cannot lie in the tangent spaces to the
rank-one locus at three independent points of the rational normal curve. -/
private theorem fewBad (hg : 3 ≤ g) {a : Fin (2*g+1) → ℂ} (ha : Function.Injective a)
    (A B E : Forms g) (he : ∀ k, ∃ u : ℂ, defect A B (a k) = u • E) :
    (g-1)+(g-1) < (Finset.univ.filter (fun k => defect A B (a k) = 0)).card := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun k => defect A B (a k) = 0)
  rw [Finset.card_fin] at this
  by_contra! hs
  set S := Finset.univ.filter (fun k => ¬defect A B (a k) = 0)
  replace hs : 2 < S.card := by omega
  have hb : ∀ k ∈ S, defect A B (a k) ≠ 0 := fun _ hk => (Finset.mem_filter.mp hk).2
  let z : Fin g := ⟨0,by omega⟩
  let o : Fin g := ⟨1,by omega⟩
  let t : Fin g := ⟨2,by omega⟩
  have h1 : o.val = 1 := rfl
  have h2 : t.val = 2 := rfl
  have f := identityOfBad A B E z rfl S hb he
  obtain ⟨hzz,hsum,-⟩ := quadratic ha S hs (p := E z z) (q := -(E z o + E o z)) (r := E o o)
    fun k hk => by have e := f o o k hk; rw [h1] at e; linear_combination e
  obtain ⟨hoz,-⟩ := quadratic ha S hs (p := E o z) (q := E z t) (r := -E o t)
    fun k hk => by have e := f o t k hk; rw [h1,h2,hzz] at e; linear_combination -e
  have hzo : E z o = 0 := by linear_combination -hsum - hoz
  have hcol (i : Fin g) : E i z = 0 := (quadratic ha S hs (p := 0) (q := E i z) (r := -E i o)
    fun k hk => by have e := f i o k hk; rw [h1,hzz,hzo] at e; linear_combination -e).2.1
  have hrow (j : Fin g) : E z j = 0 := (quadratic ha S hs (p := 0) (q := E z j) (r := -E o j)
    fun k hk => by have e := f o j k hk; rw [h1,hzz,hoz] at e; linear_combination -e).2.1
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨u,hu⟩ := he k
  exact hb k hk (by rw [hu, (show E = 0 by ext i j; simpa [hcol,hrow] using f i j k hk), smul_zero])

private theorem fromEvals {a : Fin n → ℂ} (ha : Function.Injective a)
    (S : Finset (Fin n)) (hc : (g-1)+(g-1) < S.card) (A : Forms g) (P : ℂ[X])
    (hp : P.natDegree ≤ g-1)
    (he : ∀ k ∈ S, ∀ j : Fin g, (column A j).eval (a k) = (a k)^j.val * P.eval (a k))
    (j : Fin g) : column A j = X ^ j.val * P :=
  sub_eq_zero.1 <| tooMany ha S _ (fun k hk => by simp [he k hk]) <| lt_of_le_of_lt
    ((natDegree_sub_le _ _).trans <| max_le ((col_le A j).trans (by omega)) <|
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)) hc

private theorem fromPoly {A : Forms g} {c : ℂ}
    (he : ∀ j : Fin g, column A j = X ^ j.val * C c) :
    A = c • (1 : Forms g) := by
  ext i j
  rw [← col_coeff A i j,he,mul_comm]
  simp [coeff_C_mul,coeff_X_pow,Matrix.one_apply,Fin.val_inj]

private theorem scalarBlocks (hg : 3 ≤ g)
    {a : Fin (2*g+1) → ℂ} (ha : FreePoints a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) {A B : Forms g}
    (hc : ∀ D : Motion, period g a t D * A = B * period g a t D) :
    ∃ c : ℂ, A = c • (1 : Forms g) ∧ B = c • (1 : Forms g) := by
  obtain ⟨E,hE⟩ := common ha ht hc
  have hS := fewBad hg ha.1.injective A B E hE
  let z : Fin g := ⟨0,by omega⟩
  let l : Fin g := ⟨g-1,by omega⟩
  have eq (k) (hk : k ∈ Finset.univ.filter fun k => defect A B (a k) = 0) (i j : Fin g) :
      a k ^ i.val * (column A j).eval (a k) = a k ^ j.val * (column B.transpose i).eval (a k) := by
    rw [← sub_eq_zero,← entries,(Finset.mem_filter.mp hk).2]
    rfl
  have hA := fromEvals ha.1.injective _ hS A (column B.transpose z) (col_le _ _)
    (fun k hk j => by simpa [z] using eq k hk z j)
  have hB := fromEvals ha.1.injective _ hS B.transpose (column A z) (col_le _ _)
    (fun k hk i => by simpa [z] using (eq k hk i z).symm)
  have hk : (column B.transpose z).natDegree = 0 := by
    by_cases hp : column B.transpose z = 0
    · rw [hp,natDegree_zero]
    have hd := col_le A l
    rw [hA, natDegree_X_pow_mul _ hp] at hd
    change (column B.transpose z).natDegree + (g-1) ≤ g-1 at hd
    omega
  have he := eq_C_of_natDegree_eq_zero hk
  refine ⟨(column B.transpose z).coeff 0, fromPoly (fun j => (hA j).trans ?_), ?_⟩
  · exact congrArg (X ^ j.val * ·) he
  · have hz : column A z = column B.transpose z := by simpa [z] using hA z
    have he' : B.transpose = (column B.transpose z).coeff 0 • (1 : Forms g) :=
      fromPoly (fun j => (hB j).trans (congrArg (X ^ j.val * ·) (hz.trans he)))
    simpa using congrArg Matrix.transpose he'

private theorem mapScalar (g : ℕ) (m : ℤ) :
    (Matrix.scalar (H g) m).map (Int.castRingHom ℂ) = (m:ℂ) • (1 : Matrix (H g) (H g) ℂ) := by
  ext i j
  rw [Matrix.map_apply,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal,Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split <;> simp

private theorem classification (hg : 3 ≤ g)
    {a : Fin (2*g+1) → ℂ} (ha : FreePoints a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) (T : Matrix (H g) (H g) ℤ) :
    JacobianAction a t T ↔ ∃ m : ℤ, T = Matrix.scalar (H g) m := by
  have split (c : ℂ) : Matrix.fromBlocks (c • (1 : Forms g)) 0 0 (c • (1 : Forms g)) =
      c • (1 : Matrix (H g) (H g) ℂ) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  constructor
  · rintro ⟨P,A,B,hP,h,hc⟩
    obtain ⟨c,rfl,rfl⟩ := scalarBlocks hg ha ht hc
    have eq : T.map (Int.castRingHom ℂ) = c • 1 := hP.mul_right_cancel (by
      rw [h, split, mul_smul_comm, mul_one, smul_mul_assoc, one_mul])
    let i : H g := Sum.inl ⟨0,by omega⟩
    refine ⟨T i i, Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective ?_⟩
    dsimp only
    rw [eq, mapScalar, show (T i i : ℂ) = c by simpa using congrArg (· i i) eq]
  · rintro ⟨m,rfl⟩
    refine ⟨1,(m:ℂ) • 1,(m:ℂ) • 1,isUnit_one,?_,fun D => ?_⟩
    · rw [mul_one,one_mul,mapScalar,split]
    · rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

end
end OMA.S_mo_452446

theorem OMA.solution : type_of% @OMA.S_mo_452446.main := by
  intro g hg
  obtain ⟨a,ha⟩ := OMA.S_mo_452446.existFree (2*g+1)
  exact ⟨a,ha,ha.1.injective,isCompact_univ,OMA.S_mo_452446.rigid ha (by omega),
    OMA.S_mo_452446.tangent ha.1.injective (by omega),
    fun _ ht => OMA.S_mo_452446.classification hg ha ht⟩
